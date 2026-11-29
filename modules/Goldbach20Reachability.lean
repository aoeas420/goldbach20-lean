/-
Optional finite audit of the explicit twenty-state Goldbach machine.
All twenty working states are reached in the first 64 primitive steps
from the blank initial configuration. No state is merely unused padding.
This establishes reachability, not a lower bound on all equivalent machines.
-/
import Goldbach20

namespace Goldbach20Round3.Final20

open ConjectureMachines

/-- Visit times in physical state order A, B, ..., S, U. -/
def reachStep (q : Fin 20) : ℕ :=
  ([0, 53, 8, 11, 26, 35, 12, 13, 64, 1, 3, 4, 5, 7, 10, 9, 33, 43, 62, 54] :
    List ℕ).getD q.val 0

theorem reachStep_le_64 (q : Fin 20) : reachStep q ≤ 64 := by
  fin_cases q <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem reaches_each_state_at_recorded_step (q : Fin 20) :
    ∃ c, Core13.run20 machine (reachStep q) init = some c ∧ c.state = q := by
  fin_cases q <;> exact ⟨_, rfl, rfl⟩

theorem all_twenty_states_reachable (q : Fin 20) :
    ∃ k c, Core13.run20 machine k init = some c ∧ c.state = q :=
  ⟨reachStep q, reaches_each_state_at_recorded_step q⟩

theorem all_twenty_states_reachable_within_64 (q : Fin 20) :
    ∃ k ≤ 64, ∃ c, Core13.run20 machine k init = some c ∧ c.state = q :=
  ⟨reachStep q, reachStep_le_64 q, reaches_each_state_at_recorded_step q⟩

#print axioms reaches_each_state_at_recorded_step
#print axioms all_twenty_states_reachable
#print axioms all_twenty_states_reachable_within_64

end Goldbach20Round3.Final20
