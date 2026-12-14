# Lifted explanations: setup and debugging guide

This guide sets up Huub with editable copies of pindakaas and CaDiCaL, runs the tests and the benchmarks, and records a CaDiCaL API trace when a run fails.

## Setup

You need a Rust toolchain ([rustup](https://rustup.rs)), a C++ compiler, and [MiniZinc](https://www.minizinc.org/downloads/) (tested with 2.11.0).

Clone Huub and pindakaas next to each other.
Huub's `Cargo.toml` refers to pindakaas as `../pindakaas/crates/pindakaas`, so the two directory names must not change.

```sh
mkdir lifting && cd lifting
git clone -b feat/generalized-lifting https://github.com/Dekker1/huub.git
git clone -b feat/ipasirup-lifting --recurse-submodules https://github.com/Dekker1/pindakaas.git
cd huub
cargo build            # Debug build: CaDiCaL assertions are on.
cargo build --release  # Release build: CaDiCaL is compiled with `NDEBUG`.
```

| What | Where |
|---|---|
| Huub | `lifting/huub` |
| pindakaas (Rust interface to CaDiCaL) | `lifting/pindakaas` |
| CaDiCaL (git submodule) | `lifting/pindakaas/crates/pindakaas-cadical/vendor/cadical` |

Cargo rebuilds CaDiCaL when a file in the submodule changes, so you can edit the CaDiCaL sources in place.

### The CaDiCaL copy

The submodule is the pindakaas patch set on CaDiCaL 3.1.0, plus the changes of `ipasirup-lifting` up to `e27379d7`.
To move to a newer revision of `ipasirup-lifting`, apply the difference in the submodule:

```sh
cd ../pindakaas/crates/pindakaas-cadical/vendor/cadical
git remote add upstream https://github.com/arminbiere/cadical.git
git fetch upstream ipasirup-lifting
git diff e27379d7 FETCH_HEAD | git apply --3way
```

Three things need attention after an update:

- `crates/pindakaas-cadical/build.rs` checks that `VERSION` contains `3.1.1-ll`.
- `crates/pindakaas-cadical/build.rs` lists the source files, so add each new `.cpp` file there.
- pindakaas connects its propagator through `external->propagator.data`, so `src/internal.cpp` tests that field where upstream tests `external->propagator`.

## Tests

```sh
cargo install cargo-nextest  # Once.
cargo nextest run            # Unit tests and the corpus in `crates/huub-cli/corpus`.
cargo nextest run rcpsp      # Only the tests with `rcpsp` in the name.
```

`cargo test` also works when cargo-nextest is not installed.

## MiniZinc

`cargo xtask stage` writes two MiniZinc solver configurations: `huub` runs the release build, and `huub-dev` runs the debug build.

```sh
cargo xtask stage
export MZN_SOLVER_PATH=$PWD/target/staging/share/minizinc/solvers
minizinc --solver huub-dev model.mzn data.dzn
```

## Benchmarks

Two public repositories contain the instances:

```sh
cd ..  # Back to `lifting`.
git clone https://github.com/MiniZinc/minizinc-benchmarks.git
git clone https://github.com/MiniZinc/mzn-challenge.git
cd huub
```

[`instances.csv`](instances.csv) lists the 150 MiniZinc Challenge instances that we used to compare the solver with and without lifted explanations.
Each instance uses the `cumulative` constraint, and each path is relative to `mzn-challenge`.
This loop runs all instances with a time limit of 20 minutes and writes one log for each instance:

```sh
mkdir -p results
tail -n +2 docs/lifting/instances.csv | tr -d '"' | while IFS=, read -r problem model data; do
	name=$(echo "${data:-$model}" | tr '/' '_')
	minizinc --solver huub --time-limit 1200000 --statistics \
		"../mzn-challenge/$model" ${data:+"../mzn-challenge/$data"} \
		> "results/$name.log" 2>&1
done
grep -lE "panicked|Assertion|fatal error" results/*.log
```

The loop runs one instance at a time, so it needs up to 50 hours.
The release build is fast, but it has no CaDiCaL assertions.
Use `--solver huub-dev` to find assertion failures.

Two known failures are not caused by lifted explanations:

- Three `2020/code-generator` instances panic in `int_value_precede.rs`: `mips_gcc.real.eiremain`, `hexagon_gcc.reload1.gen_reload`, and `mips_pgp.crypto.encryptfile`.
- `rcpsp-wet-diverse` with `j90_48_4` needs more than 7 GB of memory.

## Run one instance

Compile the instance to FlatZinc once, and then run Huub directly on the result:

```sh
B=../minizinc-benchmarks/rcpsp
minizinc --solver huub-dev --compile $B/rcpsp.mzn $B/data_psplib/j120/J120_1_1.dzn \
	--fzn J120_1_1.fzn.json --ozn J120_1_1.ozn
./target/debug/huub J120_1_1.fzn.json | minizinc --ozn-file J120_1_1.ozn
```

Useful options (see `./target/debug/huub --help` for all of them):

| Option | Effect |
|---|---|
| `-s` | Print the statistics. |
| `-t 60s` | Stop after 60 seconds. |
| `--int-eager-limit 0` | Create no order literals up front, so all order literals are created during search. |
| `-v`, `-vv` | Log more of what Huub does. |

### Use literals that were assigned later

When Huub explains an earlier propagation, it does not use an existing literal that CaDiCaL assigned after that propagation.
To make Huub use such literals, change `rewound_lit` in `crates/huub/src/solver/solving_context.rs`:

```diff
 		match self.state.int_vars[iv.idx()].try_lit(meaning) {
-			Some((bv, _)) if holds(self.state, bv) => return bv,
-			// An existing literal that follows from the bounds can still be
-			// unassigned at the point of the propagation that is explained,
-			// when the SAT solver only assigned it afterwards.
-			Some(_) => {}
+			Some((bv, _)) => return bv,
```

## Record a CaDiCaL API trace

Build Huub with the pindakaas feature `cadical-api-trace`, in a separate target directory.
Then name the trace file in the `CADICAL_API_TRACE` environment variable:

```sh
cargo build -p huub -p huub-cli --features pindakaas/cadical-api-trace --target-dir target/trace
CADICAL_API_TRACE=fail.trace ./target/trace/debug/huub J120_1_1.fzn.json
```

CaDiCaL writes each API call and each propagator callback to `fail.trace` until the process stops.
CaDiCaL writes the keyword `observe-propagate` (`src/solver.cpp`), but `mobical` reads `observepropagate`, so rename it before a replay:

```sh
sed -i.bak 's/^observe-propagate/observepropagate/' fail.trace
```

To replay the trace without Huub, build `mobical` from a CaDiCaL checkout with the same lifting changes, with assertions on:

```sh
cd ..  # Back to `lifting`.
git clone -b ipasirup-lifting https://github.com/arminbiere/cadical.git && cd cadical
./configure -g && make -j
./build/mobical --do-not-mock-propagator ../huub/fail.trace
```

The replay stops with the same message as the Huub run.
