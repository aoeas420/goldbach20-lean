TWENTY-STATE BINARY GOLDBACH TURING MACHINE — REPRODUCTION NOTES

This package contains an explicit Machine 20 2 and a Lean proof of

  Halts machine <-> not GoldbachConjecture.

Equivalently, its blank-tape computation runs forever exactly when the strong
Goldbach conjecture holds. The construction improves the state-count upper
bound from 21 to 20. It does not establish that 20 is the minimum possible
state count, and it does not decide the Goldbach conjecture itself.

1. MACHINE AND MODEL

The concrete table is machine_20.txt, with states in row order

  A B C D E F G H I J K L M N O P Q R S U.

These are exactly 20 states; U is row/index 19. Columns are the scanned symbols
0 and 1. An entry such as 1LJ writes 1, moves one cell left, and enters J.
The entry --- is an immediate undefined-transition halt. O reading 0 is the
only halting cell. The tape is binary, two-way infinite, and initially all 0;
the initial state is A. No extra halt state, input word, oracle, stay-put move,
or auxiliary runtime tape is used.

Some proof lemmas use a 25-state renamed presentation. The explicit finite
embedding and its transition/step correspondence are proved, and the final
theorems refer to the concrete Machine 20 2. The five extra labels in that
proof presentation are not runtime states of the delivered machine.

2. PACKAGE LAYOUT

  Goldbach20Complete.lean       Self-contained new certificate; two imports.
  machine_20.txt               Concrete 20-row, two-column machine.
  verify.sh                   Reproduction script (from verify_package.sh).
  README_REPRODUCE.txt         This file.
  LICENSE                     Apache License, Version 2.0.
  NOTICE.txt                  Source and modification attribution.
  upstream/cryptids/           Pinned upstream source; no bundled .lake cache.
  modules/                    The nine separate new source modules, if included.
  evidence/                   Original verification logs and metadata, if included.

The verification script creates verification_build/ and verification_logs/.
It does not depend on any pre-existing compiled copy of the new certificate.

3. EXACT VERSIONS

Lean toolchain:
  leanprover/lean4:v4.35.0-rc4
Lean executable build:
  4.35.0-rc4, commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364
Observed Linux executable:
  x86_64-unknown-linux-gnu, Release
Lake:
  5.0.0-src+c29b6dd (Lean 4.35.0-rc4)

Upstream repository:
  https://github.com/google-deepmind/cryptids
Pinned revision:
  745c4e27153c4f748f3304625e65228bec127145
Upstream lake-manifest.json SHA-256:
  4bb9288d47457931549bbeff4d0e68d9a8dbd47b063e6b72a3210b0d09311284

The original lockfile fixes the complete dependency graph. In particular,
mathlib is 1f414401f69059aa7eead47b53ee40bd38455eeb and verso is
01a09f320122475119588526857a07d218aef600. Do not replace the pinned revision
with the moving main branch, and do not run lake update for this reproduction.

4. REPRODUCE

Prerequisites: a Unix-like shell (or WSL), git, Python 3, and Lean's elan
toolchain manager. A fresh setup also needs access to the pinned upstream
dependencies and, by default, the mathlib cache. Elan selects the exact Lean
release from upstream/cryptids/lean-toolchain.

From the extracted Goldbach20_Lean directory, run:

  bash verify.sh

The script checks the toolchain and lockfile, obtains the pinned mathlib cache,
builds only the two needed Cryptids targets, and recompiles the entire new
certificate from its source. It then audits the printed axioms of all final
theorems and scans the new source for sorry, admit, native_decide, additional
axiom/constant declarations, and unsafe/external declarations.

To compile dependency sources without downloading mathlib's build cache:

  GB20_USE_CACHE=0 bash verify.sh

That option can take substantially longer. It does not remove the need to
obtain the pinned dependency source repositories.

The essential commands, without the wrapper audit, are:

  cd upstream/cryptids
  lake exe cache get
  lake build Cryptids.Legendre21 Cryptids.Semantics.Goldbach
  lake env lean --root=../.. ../../Goldbach20Complete.lean

The working directory matters. The pinned Cryptids table loader reads its
baselines/ and artifacts/ resources relative to the repository root. The
script deliberately builds there and does not modify that loader.

If upstream source was omitted from a smaller download, recreate it with:

  git clone https://github.com/google-deepmind/cryptids.git upstream/cryptids
  git -C upstream/cryptids checkout --detach 745c4e27153c4f748f3304625e65228bec127145

Then run bash verify.sh from the package directory as above.

5. MAIN THEOREMS

The namespace is Goldbach20Round3.Final20. The final source contains:

  verified_interface
  halts_iff_not_goldbach
  not_halts_iff_goldbach
  equivalent_to_goldbach21
  exactly_twenty_states
  fewer_states_than_goldbach21
  exists_twenty_state_machine
  all_twenty_states_reachable_within_64

The halting equivalence theorems have no unproved SearchInterface argument.
verified_interface instantiates each operational obligation using the actual
transition table. The intermediate theorem ending in _of_interface is only
the reusable arithmetic wrapper; the main theorem removes its hypothesis.

The permitted foundational axioms in the final audit are exactly the usual
Lean/mathlib set {propext, Classical.choice, Quot.sound}. A theorem may use
only a subset. In particular, sorryAx or a new arithmetic/operational axiom
is not permitted. The script requires the final printed reports to be
present, rather than treating an absent report as success.

All twenty working states are also proved reachable from blank tape in at
most 64 primitive steps. This is not a minimal-state lower bound.

6. PROOF STRUCTURE

Goldbach20Complete.lean combines these nine modules, in dependency order:

  Core13Prime.lean
  Raw14SingleZero.lean
  OuterSingleZero20.lean
  Goldbach20Defs.lean
  Goldbach20Outer.lean
  Goldbach20Core.lean
  Goldbach20Search.lean
  Goldbach20.lean
  Goldbach20Reachability.lean

The raw14 component implements unary trial division. A prime leaves the
selected block unchanged. A composite leaves one internal zero at a proper
divisor-dependent position; the controller restores this cell and moves to
the left guard. The outer lemmas prove left-prime crossing, both failure
updates, complete success reset, and the 0/1 boundary cases for arbitrary
admissible tape lengths, not merely for a finite set of inputs.

At a normal left entry, the tape encodes p+q by blocks 1^(p+1), 0, 1^(q+1).
A failed candidate changes (p,q) to (p-1,q+1). A successful pair resets to
(p+q+2,0), then the two initially impossible partitions are skipped to begin
the next even stage. Exhaustion reaches p=0 and halts. The formal search
argument proves both directions of the blank-tape equivalence.

7. FINITE DIAGNOSTICS

Separate exact-step programs were used while discovering the machine. One
blank-tape run took 163,962,719 primitive steps, visiting 754 canonical entries,
and reached the initial configuration for even stage 200. This means stages
4,6,...,198 completed successfully; it does not mean stage 200 had already
completed. A separate grid checked 1,831 valid left/right entries with p,q<=30.

Those are debugging records. They neither prove the universal statement nor
substitute for the Lean certificate. No arithmetic oracle accelerates the
primitive transition execution in those programs; arithmetic is used only
to check the observed results.

8. ATTRIBUTION

The proof uses and adapts material from Google DeepMind's Apache-2.0 Cryptids
repository at the pinned revision. Retain its original LICENSE and notices.
Core13Prime and Raw14SingleZero adapt division invariants from
Cryptids/Goldbach21.lean and Cryptids/Legendre21.lean. The arithmetic halting
argument follows Cryptids/Goldbach21.lean, and the definition of the strong
Goldbach statement is connected by Cryptids/Semantics/Goldbach.lean.

The upstream source credits the anonymous 2016 Goldbach machine; Yijun Leng's
2024 25-state optimization and Lean formalization; Maxence Faldor and Moritz
Firsching's 2026 21-state construction; and Daniel Veljjanoski's Legendre21
proof, which supplies related division lemmas. Consult the preserved source
provenance sections for their full historical attribution. The new table,
single-zero controller, modified core, and certificate modules in this
package are changes made in the present construction, not an upstream release.

9. EXACT CHANGE FROM THE PINNED 21-STATE TABLE

For comparison, rename the old states D -> O, E -> D, and O -> E, keeping
the other letter names. Delete old state T, whose row is 0LU / 0LI. After
this renaming, only five retained transition cells change:

  Cell    Renamed 21-state action    New 20-state action
  B1      1RO                       1LU
  G1      0LH                       0LB
  H1      1LU                       1RO
  R0      0RB                       0RH
  S0      1LT                       1LI

Every other retained cell agrees exactly. The B1/H1 roles are exchanged,
the G/R entry routes are adjusted, and S enters I directly in place of the
removed T state. This is a syntactic description of the optimization;
the semantic justification is the complete Lean proof above. The optional
five_cell_diff.json records the exact row-index mapping and comparison.
