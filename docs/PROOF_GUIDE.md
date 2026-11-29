# Proof guide

This guide explains the checked theorem in [`Goldbach20Complete.lean`](../Goldbach20Complete.lean). It separates the concrete machine, its local execution lemmas, and the arithmetic argument establishing the blank-tape halting equivalence.

## 1. The exact claim

The target proposition is the standard strong Goldbach conjecture from the pinned upstream definitions:

```lean
def GoldbachConjecture : Prop :=
  ∀ n : ℕ, 2 < n → Even n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q
```

The main result has no additional premises:

```lean
theorem halts_iff_not_goldbach :
    Halts machine ↔ ¬ GoldbachConjecture
```

The constant `machine` is explicitly defined as `Machine 20 2`. Its input configuration is state `0` on an entirely blank binary tape. The statement provides an explicit upper bound of 20 states for this construction problem. It does not prove Goldbach, refute Goldbach, or prove that 19 states are impossible.

The proof uses a 25-state numbered presentation in some intermediate modules. `transition_embed20`, `step_embed20`, and `machine_iff_edited20` prove the correspondence with the actual 20-state machine. The final theorem's machine is the 20-state constant; extra labels in the auxiliary presentation do not become runtime states.

## 2. Source organization

The complete file combines these modules in dependency order. They are also available separately under [`modules/`](../modules/).

| Module | Responsibility |
|---|---|
| `Core13Prime.lean` | Shared unary division configurations and execution lemmas used by the modified core. |
| `Raw14SingleZero.lean` | Unbounded primality classification with a single internal zero in the raw composite exit. |
| `OuterSingleZero20.lean` | Generic exact execution lemmas for the outer controller. |
| `Goldbach20Defs.lean` | Concrete tables, finite state embedding, canonical configurations, and blank bootstrap. |
| `Goldbach20Outer.lean` | Instantiation of the outer lemmas with the concrete transition table. |
| `Goldbach20Core.lean` | Instantiation of the primality interface, including the special input `1`. |
| `Goldbach20Search.lean` | Exhaustive partition search and the global halting argument. |
| `Goldbach20.lean` | Construction of the verified interface and unconditional final theorems. |
| `Goldbach20Reachability.lean` | Concrete witnesses showing all 20 states are reached within 64 steps. |

The combined certificate imports only `Cryptids.Legendre21` and `Cryptids.Semantics.Goldbach`. Compiling it rechecks every new declaration in these nine modules from source.

## 3. Unary encoding and canonical entries

A candidate partition `(p, q)` is represented as

$$1^{p+1}\;0\;1^{q+1}.$$

The extra `1` in each block makes the boundary values `0` and `1` representable by nonempty blocks. At a canonical entry, state `H` reads the first cell of the selected block. The other block and the blank regions outside the pair remain part of the execution specification.

In the final Lean namespace, `cfg is_right q p` puts the head at the selected block for `p`. The Boolean determines whether that block is the left or the right member of the pair; `q` denotes the other number. This argument order is used consistently in the interface and the global proof.

For an even number `n`, the standard stage entry is the left entry for `(n − 2, 2)`. The proof indexes stages by `w`:

$$n_w=2w+4,\qquad C_w=\operatorname{leftEntry}(2w+2,2).$$

Thus stage `0` tests the even integer `4`.

## 4. The modified primality component

The component performs unary trial division. Its proof follows configurations containing the trial divisor, the division counter, and the unprocessed part of the selected unary block. The arithmetic induction connects each machine-level division pass to divisibility and ultimately to primality.

The generic theorem `Raw14SingleZero.test_eval` holds for every `p ≥ 2`, with arbitrary protected background beyond the required guards. It proves that a finite positive number of primitive transitions reaches one of two specified outputs:

- If `p` is prime, state `G` reads the first zero to the right of the restored block.
- If `p` is composite, state `E` reads the zero immediately to the left of the restored block.

The raw composite branch is stronger than an abstract Boolean rejection. It supplies a divisor `d` satisfying

$$2\le d<p,\qquad d\mid p,$$

and describes the exact tape with one internal zero. Within the selected block, the raw pattern is

$$1^{d-1}\;0\;1^{p-d+1}.$$

The controller fills that zero and scans back to the left guard. `raw_restore_left` proves this restoration, including preservation of the surrounding tape.

The final concrete theorem is:

```lean
theorem cfg_eval (is_right : Bool) (q p : ℕ) (hp : 1 ≤ p) :
    ∃ s, 1 ≤ s ∧
      nSteps edited20 s (cfg is_right q p) =
        some (exitCfg is_right (decide (IsPrime p)) q p)
```

For `p ≥ 2`, this is an instantiation of the generic core theorem. For `p = 1`, it uses the separately proved five-step path from the block entry to the composite exit. The bridge to mathlib's `Nat.Prime` is also supplied as `cfg_eval_nat`.

## 5. Exact outer-controller behavior

The outer proof tracks tape contents and head position, rather than just the numerical interpretation of a configuration. Its generic lemmas quantify over all admissible block lengths and protected backgrounds.

For a pair `(p, q)`, the principal behaviors are:

| Starting condition | Result | Primitive outer steps |
|---|---|---:|
| Left prime exit | Enter the right block, leaving the pair unchanged | `1` |
| Left composite exit, `p ≥ 1` | Left entry for `(p − 1, q + 1)` | `2p + 7` |
| Right composite exit, `p ≥ 1` | Left entry for `(p − 1, q + 1)` | `p + 3` |
| Right prime exit after a successful pair | Left entry for `(p + q + 2, 0)` | `3p + 5q + 25` |

These counts begin at the corresponding primality exit and exclude the preceding trial-division work.

The success reset is proved by two operations. First, the controller merges the two blocks into a single block of `p + q + 4` ones. It then splits that block to obtain the next pair `(p + q + 2, 0)`. The resulting configuration preserves the left boundary and contains no extra working marks.

The concrete wrappers are:

```text
outer_prime_cross
outer_right_composite
outer_left_composite
outer_reset
outer_halt_zero
outer_one_to_composite
```

Each wrapper verifies the needed transition cells against the explicit table and applies the corresponding generic execution theorem.

## 6. Boundary cases and initialization

### The selected value `1`

The value `1` is encoded by two ones. Its entry reaches the standard composite exit in exactly five primitive steps. Consequently, it participates in the ordinary failure update and cannot be accepted as a prime.

### The left value `0`

The value `0` is encoded by a single one. From the left block's `H` entry, one transition reaches `O` on the separating zero. `O0` is the unique missing transition, so the machine halts there.

### The temporary right value `0` after reset

A successful even stage `n` resets to `(n + 2, 0)`. At that point `n + 2` is an even integer at least `6`, hence composite. The left test therefore fails before the right block is tested, giving `(n + 1, 1)`.

The next candidate also fails. If its left number is composite, it fails immediately; if its left number is prime, the right test rejects `1`. In either case the next pair is `(n, 2)`, the standard entry for even stage `n + 2`.

This argument is included in the formal stage-advance proof. The temporary zero does not trigger an unintended halt during a successful computation.

### All-zero startup

The machine requires no initial data word. Direct reduction in Lean proves:

```lean
theorem boot49 :
    nSteps edited20 49 ⟨2, default⟩ = some (cfg false 0 4)

theorem boot_stage :
    nSteps edited20 123 ⟨2, default⟩ = some (stage 0)
```

State `2` here is the auxiliary presentation of the physical initial state `A`. `machine_iff_edited20` connects this presentation to the actual blank-start 20-state machine. Both bootstrap equalities are proved by `rfl`.

## 7. Exhaustive search at one even stage

At a standard stage entry, `p + q = n`, `q = 2`, and `p = n − 2`. Every failed candidate decreases `p` by one and increases `q` by one, preserving `n`.

The visited potentially successful partitions are therefore

$$(n-2,2),(n-3,3),\ldots,(2,n-2).$$

Any Goldbach pair must have both entries at least `2`, so this list covers every possible ordered pair. Reaching a pair of primes leads to the next stage through the complete reset. Otherwise the left number eventually reaches `1`, fails, then reaches `0` and halts.

The source proves the corresponding facts by induction on the remaining left value:

- `search_advance`: an available prime pair among the remaining candidates leads to the next stage.
- `search_halt`: if no remaining candidate is a prime pair, the machine halts.

These specialize to the stage theorems:

- `stage_advance`: if `2*w + 4` has a Goldbach pair, `C_w` reaches `C_(w+1)` in a positive finite number of steps.
- `stage_halt`: if it has no Goldbach pair, `C_w` reaches a halting configuration.

## 8. The global equivalence

### A counterexample implies halting

Suppose some even integer greater than `2` has no Goldbach pair. The machine either halts in an earlier failing stage or reaches the specified failing stage. In the latter case, `stage_halt` gives a finite halting execution. The blank bootstrap connects this execution to the all-zero initial configuration.

The formal proof uses `stage_reach_or_halt`; it does not assume that all earlier stages succeed without justification.

### Goldbach implies nonhalting

Suppose every even integer greater than `2` has a Goldbach pair. Repeated applications of `stage_advance` reach every subsequent stage. Each advance takes at least one primitive step.

`stage_iter_bounded` consequently proves that for every `N` there is a successful execution of at least `N` steps from stage `0` to stage `N`. If the machine had halted after some finite number `k` of steps, choosing `N = k + 1` would produce a defined configuration beyond that halting time, a contradiction.

Together these arguments prove halting exactly when a counterexample exists. The semantic bridge in pinned `Cryptids.Semantics.Goldbach` identifies that statement with the negation of the standard strong Goldbach proposition.

## 9. Closing every operational premise

`Goldbach20Search.lean` organizes the operational specifications into a proposition called `SearchInterface`. This allows the arithmetic part of the proof to be checked separately from tape manipulation.

The final module supplies every field with a theorem about the actual table:

```lean
theorem verified_interface : SearchInterface where
  eval := cfg_eval
  prime_cross := outer_prime_cross
  right_composite := outer_right_composite
  left_composite := outer_left_composite
  reset := outer_reset
  halt_zero := outer_halt_zero

theorem halts_iff_not_goldbach :
    Halts machine ↔ ¬ GoldbachConjecture :=
  halts_iff_not_goldbach_of_interface verified_interface
```

Thus the final theorem does not take an unproved `SearchInterface` as an argument. Its dependencies are the concrete transition table, the proved local execution lemmas, and the arithmetic argument.

## 10. State reduction and reachability

The exact change from the pinned 21-state table is documented in the [README](../README.md#the-reduction-from-21-states) and checked by [`check_reduction.py`](../check_reduction.py). After renaming old `D → O`, `E → D`, and `O → E`, it deletes old `T` and changes five retained transition cells.

A local observation explains part of the reuse. Old `T1 = 0LI` already agrees with `I1`. At the old `T0` entry, the right neighbor is `1`, just written by `S0`. In the new machine, `I0`, `B1`, and `U1` temporarily write a one, return to it, and restore it to zero. Their net effect is the old `T0 = 0LU` action. The accompanying entry changes are justified together with this reuse by the full execution proof.

The state-count theorem records the literal `Machine 20 2` type. A separate finite certificate proves that every one of those states is actually reached from blank tape within 64 primitive steps. Its witnesses in state order `A, B, …, S, U` are:

```text
[0, 53, 8, 11, 26, 35, 12, 13, 64, 1,
 3, 4, 5, 7, 10, 9, 33, 43, 62, 54]
```

`reaches_each_state_at_recorded_step` checks the witnesses by concrete reduction of the actual machine. The simulator is not a trusted premise of this theorem. Reachability excludes unused states in this table; it is not a lower bound on the state counts of all equivalent machines.

## 11. Verification boundary

The recorded main theorem uses only these foundational axioms:

```text
propext, Classical.choice, Quot.sound
```

The verification script checks the actual reports for the final theorems and rejects unexpected axioms. It also scans the new source for `sorry`, `admit`, `native_decide`, new axiom or constant declarations, and unsafe or external declarations. The final theorem is not based on a finite range of tested even numbers.

Finite diagnostics are retained to document discovery and catch implementation mistakes: one primitive run reached stage `200` after completing stages `4` through `198`, and a separate grid covered 1,831 valid entries. These observations are separate from the universal Lean proof.

The complete source checked in the recorded run has SHA-256:

```text
754633cf8a935a3363be871423162f82e2a5bb7709bad4dd471e42ed990d0c67
```

## 12. Sources and attribution

The proof builds on the pinned Apache-2.0 [Cryptids source](https://github.com/google-deepmind/cryptids/tree/745c4e27153c4f748f3304625e65228bec127145). The division framework adapts its Goldbach21 and Legendre21 lemmas, and the global arithmetic argument follows its Goldbach21 formalization. The standard proposition and semantic bridge are preserved in the vendored upstream source.

See [`NOTICE.txt`](../NOTICE.txt), [`LICENSE`](../LICENSE), and the original upstream source headers for attribution. The construction and new certificate in this repository do not represent an upstream release or endorsement.
