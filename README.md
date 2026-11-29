# Goldbach20

**An explicit 20-state, 2-symbol Turing machine whose blank-tape halting problem is equivalent to a counterexample to the strong Goldbach conjecture, with a complete Lean 4 proof.**

The main theorem is:

```lean
theorem halts_iff_not_goldbach :
    Halts machine ↔ ¬ GoldbachConjecture
```

Here, `machine` is a concrete constant of type `Machine 20 2`, and `Halts` means halting from state `0` on an all-zero tape. Equivalently, the machine runs forever exactly when every even integer greater than `2` is a sum of two primes.

The complete certificate has been checked from source using the pinned Lean toolchain. The final theorem has no unproved operational-interface parameter. It also proves halting equivalence with the pinned upstream 21-state Goldbach machine and a strict reduction in the number of states.

**This construction gives an explicit 20-state upper bound. It neither establishes minimality nor decides the Goldbach conjecture.**

## Start here

- [Complete Lean certificate](Goldbach20Complete.lean): all 2,085 lines of the new proof, with only two pinned upstream imports.
- [Proof guide](docs/PROOF_GUIDE.md): machine semantics, invariants, boundary cases, and the global argument.
- [Reproduction notes](README_REPRODUCE.txt): exact versions, dependency revisions, and verification commands.
- [Machine table](machine_20.txt) and [numeric table](machine_numeric.txt).
- [Recorded source-check log](evidence/Goldbach20Complete.root-validation.log) and [assembly manifest](evidence/assembly_manifest.json).

## Verify the proof

Prerequisites are a Unix-like shell or WSL, Git, Python 3, and Lean's [elan toolchain manager](https://github.com/leanprover/elan). From the repository root, run:

```bash
bash verify.sh
```

The script selects the pinned toolchain, checks the upstream dependency manifest, obtains the mathlib cache, builds the two required Cryptids modules, and checks the entire new certificate from source. It then audits the printed axioms of the final theorems. A fresh environment requires network access to obtain the toolchain and dependency sources.

To skip downloading mathlib's compiled cache:

```bash
GB20_USE_CACHE=0 bash verify.sh
```

Existing dependency build artifacts may still be reused; this option does not force a clean rebuild. Building missing dependencies from source can take substantially longer and still requires the pinned dependency sources.

| Component | Pinned version |
|---|---|
| Lean | `leanprover/lean4:v4.35.0-rc4` |
| Lean build commit | `c29b6dda4f7c20e3eeaa717c4e565663c5cfa364` |
| Cryptids | [`745c4e27153c4f748f3304625e65228bec127145`](https://github.com/google-deepmind/cryptids/tree/745c4e27153c4f748f3304625e65228bec127145) |

Keep the supplied lockfile; do not run `lake update` for this reproduction. The script builds from `upstream/cryptids/` because its table loader reads resources relative to that directory.

## Exact machine model

The machine has one two-way infinite tape, the alphabet `{0, 1}`, and 20 working states. Every defined transition writes one symbol, moves one cell left or right, and selects the next state. The initial tape is entirely `0`, and the initial state is `A`.

A missing transition halts the machine. There is no additional counted halt state. The only missing transition is `O` reading `0`.

State names retain the labels used during the reduction:

```text
A B C D E F G H I J K L M N O P Q R S U
```

There are exactly 20 labels: `T` has been removed, and `U` is row/index `19`. An action such as `1LJ` means “write `1`, move left, enter `J`.”

| State | Read `0` | Read `1` |
|---|---|---|
| A | `1LJ` | `0RF` |
| B | `0RJ` | `1LU` |
| C | `1RP` | `1LC` |
| D | `0LE` | `1RG` |
| E | `1LQ` | `1LE` |
| F | `1LQ` | `1RF` |
| G | `0RH` | `0LB` |
| H | `0LM` | `1RO` |
| I | `1RB` | `0LI` |
| J | `1RJ` | `0RK` |
| K | `1RL` | `1RK` |
| L | `0LM` | `0LS` |
| M | `1LN` | `1LM` |
| N | `1LE` | `0LC` |
| O | `---` | `1RD` |
| P | `1RO` | `1RP` |
| Q | `0RA` | `0LR` |
| R | `0RH` | `1LR` |
| S | `1LI` | `1LS` |
| U | `0RB` | `0LU` |

All 20 states are formally proved reachable from the blank initial configuration within the first 64 primitive steps. This reachability theorem does not rule out a different construction with fewer states.

## The reduction from 21 states

Relative to the [pinned upstream 21-state table](upstream/cryptids/artifacts/goldbach_21/machine.txt), first rename old `D → O`, old `E → D`, and old `O → E`. Delete old state `T`, whose row is `0LU / 0LI`. Only five retained transition cells then change:

| Cell | Renamed 21-state action | 20-state action |
|---|---|---|
| `B1` | `1RO` | `1LU` |
| `G1` | `0LH` | `0LB` |
| `H1` | `1LU` | `1RO` |
| `R0` | `0RB` | `0RH` |
| `S0` | `1LT` | `1LI` |

Every other retained cell agrees exactly. Run the independent table comparison with:

```bash
python3 check_reduction.py
```

The syntactic comparison is recorded in [five_cell_diff.json](evidence/five_cell_diff.json). The complete Lean proof establishes semantic correctness of the resulting machine.

## How the machine works

A candidate partition `(p, q)` is encoded by two unary blocks:

$$1^{p+1}\;0\;1^{q+1}.$$

For an even stage `n = p + q`, the machine tests `p` first and tests `q` only after `p` is accepted. The primality calculation restores the selected block and preserves the other block.

- A failed partition changes `(p, q)` to `(p − 1, q + 1)`, preserving the sum.
- A successful pair resets to `(p + q + 2, 0)`. The two initially impossible partitions then fail, reaching `(p + q, 2)`, the standard starting partition for the next even stage.
- Exhaustion reaches `p = 0` and halts through `O0`.

The blank-tape bootstrap reaches `(4, 0)` after 49 steps and the standard `(2, 2)` entry after 123 steps. Each stage therefore examines all potentially successful partitions, beginning with even integer `4`.

The proof handles `0` and `1` explicitly. In particular, a reset does not incorrectly test the right-hand `0`: the left number is then an even integer greater than `2`, so the machine first takes the left failure branch.

## What is formally proved

The final namespace is `Goldbach20Round3.Final20`.

| Theorem | Statement |
|---|---|
| `halts_iff_not_goldbach` | The explicit machine halts exactly when strong Goldbach is false. |
| `not_halts_iff_goldbach` | It does not halt exactly when strong Goldbach holds. |
| `equivalent_to_goldbach21` | It has the same blank-tape halting behavior as the pinned 21-state machine. |
| `exactly_twenty_states` | The concrete machine's state count is `20`. |
| `fewer_states_than_goldbach21` | Its state count is strictly smaller than the 21-state baseline. |
| `all_twenty_states_reachable_within_64` | Each working state is reached from blank tape in at most 64 steps. |

The certificate proves unbounded unary primality testing, every outer-loop branch, complete success reset, candidate exhaustion, blank-tape initialization, and both directions of the global halting equivalence.

Some intermediate lemmas use a 25-state numbered presentation to reuse upstream proof infrastructure. The transition and execution correspondence is proved explicitly; the final `Halts` theorem refers to the concrete `Machine 20 2`.

The recorded main theorem has exactly the usual foundational axiom dependencies:

```text
propext, Classical.choice, Quot.sound
```

The new certificate contains no `sorry`, `admit`, `native_decide`, or additional conjectural axiom. The final theorem's axiom report contains no `sorryAx`. The machine itself is a fixed literal table, not a choice based on the unknown truth value of Goldbach's conjecture.

SHA-256 of the complete checked source:

```text
754633cf8a935a3363be871423162f82e2a5bb7709bad4dd471e42ed990d0c67
```

## Proof and diagnostic files

| Path | Purpose |
|---|---|
| `Goldbach20Complete.lean` | Complete new certificate, combining nine modules. |
| `modules/` | Separate source modules for review. |
| `docs/PROOF_GUIDE.md` | Explanation of the formal argument and theorem interfaces. |
| `verify.sh` | Source compilation and final-axiom audit. |
| `check_reduction.py` | Exact comparison with the pinned 21-state table. |
| `machine_20.txt`, `machine_numeric.txt` | Symbolic and numeric forms of the same machine. |
| `evidence/` | Source hashes, proof logs, provenance checks, and discovery diagnostics. |
| `diagnostics/` | Exact-step simulators used during construction. |
| `upstream/cryptids/` | Pinned upstream source and original resource tables. |

One discovery run executed 163,962,719 primitive transitions, visited 754 canonical entries, and reached the initial configuration of even stage `200`. Thus stages `4, 6, …, 198` had completed successfully; stage `200` had not yet completed in that record. A separate grid checked 1,831 valid left/right entries with `p, q ≤ 30`.

These finite records are debugging evidence. The universal result comes from the Lean certificate. Arithmetic is used to check observed simulator outputs, not to replace primitive transition execution.

## Provenance and license

This project uses and adapts the Apache-2.0 [Cryptids](https://github.com/google-deepmind/cryptids) project at the pinned commit above. In particular:

- Division invariants are adapted from [`Cryptids/Goldbach21.lean`](upstream/cryptids/Cryptids/Goldbach21.lean) and [`Cryptids/Legendre21.lean`](upstream/cryptids/Cryptids/Legendre21.lean).
- The arithmetic search and halting argument follows `Cryptids/Goldbach21.lean`.
- [`Cryptids/Semantics/Goldbach.lean`](upstream/cryptids/Cryptids/Semantics/Goldbach.lean) connects the machine semantics to the standard strong Goldbach proposition.

The upstream source credits the anonymous early Goldbach machine, Yijun Leng's 2024 optimization and Lean formalization, Maxence Faldor and Moritz Firsching's 2026 21-state construction, and Daniel Veljjanoski's related Legendre21 proof. The preserved upstream headers contain the detailed attribution.

The 20-state table, modified core, controller, and concrete certificate are additions in this repository. This repository is not an upstream Cryptids release or endorsement. See [LICENSE](LICENSE) and [NOTICE.txt](NOTICE.txt).
