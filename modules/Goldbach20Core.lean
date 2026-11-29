/-
Copyright (c) 2026. Released under the Apache-2.0 license.
The concrete twenty-state machine's complete selected-block primality interface.
The generic raw14 certificate handles every p >= 2; the p = 1 branch is
the explicit five-step H/O/D/E path proved in the outer certificate.
-/
import Goldbach20Defs
import Goldbach20Outer
import Raw14SingleZero

namespace Goldbach20Round3.Final20

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21

theorem all_test_cells : Raw14SingleZero.TestCells edited20 := by
  constructor <;> rfl

/-- Every positive selected number is classified in a positive, finite
number of primitive steps, with the entire encoded pair preserved. -/
theorem cfg_eval (is_right : Bool) (q p : ℕ) (hp : 1 ≤ p) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (cfg is_right q p) =
      some (exitCfg is_right (decide (IsPrime p)) q p) := by
  rcases Nat.eq_or_lt_of_le hp with rfl | hp2
  · refine ⟨5, by omega, ?_⟩
    rw [decide_eq_false not_isPrime_one]
    exact outer_one_to_composite is_right q
  · obtain ⟨s, hs, hrun⟩ := Raw14SingleZero.test_eval all_test_cells rfl rfl rfl
      (LBaseE is_right q) (REndE is_right q) p (by omega)
    exact ⟨s, by omega, hrun⟩

/-- Standard-mathlib formulation of the same physical execution theorem. -/
theorem cfg_eval_nat (is_right : Bool) (q p : ℕ) (hp : 1 ≤ p) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (cfg is_right q p) =
      some (exitCfg is_right (decide (Nat.Prime p)) q p) := by
  simpa only [Core13.isPrime_iff_prime] using cfg_eval is_right q p hp

#print axioms all_test_cells
#print axioms cfg_eval
#print axioms cfg_eval_nat

end Goldbach20Round3.Final20
