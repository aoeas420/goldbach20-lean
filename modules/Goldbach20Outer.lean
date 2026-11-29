/-
Concrete instantiations of the exact outer-controller macros.
All five outer fields of SearchInterface, plus the p=1 boundary, are
proved here for Final20.edited20.
-/
import Goldbach20Defs
import OuterSingleZero20

namespace Goldbach20Round3.Final20

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21

theorem outer_cells : SingleZeroOuter.Cells edited20 := by
  constructor <;> rfl

theorem outer_prime_cross (q p : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg false true q p) =
      some (cfg true p q) := by
  refine ⟨1, by omega, ?_⟩
  simpa only [SingleZeroOuter.primeExit, SingleZeroOuter.rightCfg,
    SingleZeroOuter.inputCfg, exitCfg, cfg, LBaseE, REndE,
    ↓reduceIte, B0_cons_zero] using
    SingleZeroOuter.left_prime outer_cells B0 B0 p q

theorem outer_right_composite (p0 q : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg true false (p0 + 1) q) =
      some (cfg false (q + 1) p0) := by
  refine ⟨p0 + 4, by omega, ?_⟩
  simpa only [SingleZeroOuter.compositeExit, SingleZeroOuter.pairCfg,
    SingleZeroOuter.inputCfg, exitCfg, cfg, LBaseE, REndE,
    Bool.false_eq_true, ↓reduceIte, B0_cons_zero] using
    SingleZeroOuter.right_composite outer_cells B0 B0 p0 q

theorem outer_left_composite (q p0 : ℕ) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg false false q (p0 + 1)) =
      some (cfg false (q + 1) p0) := by
  refine ⟨2 * p0 + 9, by omega, ?_⟩
  simpa only [SingleZeroOuter.compositeExit, SingleZeroOuter.pairCfg,
    SingleZeroOuter.inputCfg, exitCfg, cfg, LBaseE, REndE,
    Bool.false_eq_true, ↓reduceIte, B0_cons_zero] using
    SingleZeroOuter.left_composite outer_cells B0 B0 p0 q

theorem outer_reset (w p q0 : ℕ) (hsum : p + (q0 + 1) = 2 * w + 4) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg true true p (q0 + 1)) =
      some (cfg false 0 (2 * w + 6)) := by
  refine ⟨3 * p + 5 * (q0 + 1) + 25, by omega, ?_⟩
  have htarget : p + (q0 + 1) + 2 = 2 * w + 6 := by omega
  simpa only [SingleZeroOuter.primeExit, SingleZeroOuter.pairCfg,
    SingleZeroOuter.inputCfg, exitCfg, cfg, LBaseE, REndE,
    ↓reduceIte, B0_cons_zero, htarget] using
    SingleZeroOuter.right_prime_reset outer_cells B0 B0 p (q0 + 1)

theorem outer_halt_zero (q : ℕ) :
    ∃ s c, nSteps edited20 s (cfg false q 0) = some c ∧ step edited20 c = none := by
  refine ⟨1, ⟨16, Tape.mk' ((B0.cons 0).cons 1) ((REndE false q).cons 0)⟩, ?_, ?_⟩
  · exact step_one (step_mk'_right outer_cells.hH1 _ _)
  · simp only [Tape.mk'_cons, step, outer_cells.hO0, Option.map_none]

theorem outer_one_to_composite (is_right : Bool) (q : ℕ) :
    nSteps edited20 5 (cfg is_right q 1) = some (exitCfg is_right false q 1) :=
  SingleZeroOuter.one_to_composite outer_cells (LBaseE is_right q) (REndE is_right q)

#print axioms outer_prime_cross
#print axioms outer_right_composite
#print axioms outer_left_composite
#print axioms outer_reset
#print axioms outer_halt_zero
#print axioms outer_one_to_composite

end Goldbach20Round3.Final20
