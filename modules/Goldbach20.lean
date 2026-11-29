/-
An explicit 20-state binary Turing machine for the strong Goldbach conjecture.
All components below are instantiated with the concrete transition table.
No conjectural operational interface remains as a theorem parameter.

Arithmetic and tape machinery are adapted from the Apache-2.0 Cryptids
project at commit 745c4e27153c4f748f3304625e65228bec127145.
-/
import Goldbach20Core
import Goldbach20Outer
import Goldbach20Search

namespace Goldbach20Round3.Final20

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21

theorem verified_interface : SearchInterface where
  eval := cfg_eval
  prime_cross := outer_prime_cross
  right_composite := outer_right_composite
  left_composite := outer_left_composite
  reset := outer_reset
  halt_zero := outer_halt_zero

/-- Main theorem: blank-tape halting is equivalent to a counterexample to
the standard strong Goldbach conjecture. The machine is explicitly defined
as `Machine 20 2` in Goldbach20Defs.lean. -/
theorem halts_iff_not_goldbach :
    Halts machine ↔ ¬ GoldbachConjecture :=
  halts_iff_not_goldbach_of_interface verified_interface

/-- Equivalently, the explicit machine runs forever exactly when Goldbach
holds. This does not decide which side is true. -/
theorem not_halts_iff_goldbach :
    ¬ Halts machine ↔ GoldbachConjecture := by
  rw [halts_iff_not_goldbach]
  exact not_not

theorem equivalent_to_goldbach21 :
    Halts machine ↔ Halts Machines.goldbach21 :=
  halts_iff_not_goldbach.trans
    ConjectureMachines.Goldbach21.Semantics.halts_candidate_iff_not_goldbach.symm

theorem exactly_twenty_states : machine.bundle.states = 20 := rfl

theorem fewer_states_than_goldbach21 :
    machine.bundle.states < Machines.goldbach21.bundle.states := by decide

theorem exists_twenty_state_machine :
    ∃ M : Machine 20 2, Halts M ↔ ¬ GoldbachConjecture :=
  ⟨machine, halts_iff_not_goldbach⟩

#check (machine : Machine 20 2)
#print axioms verified_interface
#print axioms halts_iff_not_goldbach
#print axioms not_halts_iff_goldbach
#print axioms equivalent_to_goldbach21
#print axioms exactly_twenty_states
#print axioms fewer_states_than_goldbach21
#print axioms exists_twenty_state_machine

end Goldbach20Round3.Final20
