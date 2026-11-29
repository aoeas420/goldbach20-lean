/-
Copyright (c) 2026. Released under the Apache-2.0 license.
Concrete twenty-state, two-symbol, single-tape machine; A is the blank start.
The auxiliary 25-state presentation is only a proof renaming.
-/
import Cryptids.Goldbach21
import Cryptids.Semantics.Goldbach

namespace Goldbach20Round3.Final20

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21
open Turing (Dir)

def machine : Machine 20 2 := Machine.ofRows [
  [some (1, .left, 9), some (0, .right, 5)], -- A
  [some (0, .right, 9), some (1, .left, 19)], -- B
  [some (1, .right, 15), some (1, .left, 2)], -- C
  [some (0, .left, 4), some (1, .right, 6)], -- D
  [some (1, .left, 16), some (1, .left, 4)], -- E
  [some (1, .left, 16), some (1, .right, 5)], -- F
  [some (0, .right, 7), some (0, .left, 1)], -- G
  [some (0, .left, 12), some (1, .right, 14)], -- H
  [some (1, .right, 1), some (0, .left, 8)], -- I
  [some (1, .right, 9), some (0, .right, 10)], -- J
  [some (1, .right, 11), some (1, .right, 10)], -- K
  [some (0, .left, 12), some (0, .left, 18)], -- L
  [some (1, .left, 13), some (1, .left, 12)], -- M
  [some (1, .left, 4), some (0, .left, 2)], -- N
  [none, some (1, .right, 3)], -- O
  [some (1, .right, 14), some (1, .right, 15)], -- P
  [some (0, .right, 0), some (0, .left, 17)], -- Q
  [some (0, .right, 7), some (1, .left, 17)], -- R
  [some (1, .left, 8), some (1, .left, 18)], -- S
  [some (0, .right, 1), some (0, .left, 19)] -- U
]

def edited20 : Machine 25 2 := Machine.ofRows [
  [some (0, .right, 11), some (1, .left, 22)],
  [some (1, .left, 18), some (1, .right, 1)],
  [some (1, .left, 11), some (0, .right, 1)],
  [some (0, .left, 4), some (1, .right, 6)],
  [some (1, .left, 18), some (1, .left, 4)],
  [none, none],
  [some (0, .right, 7), some (0, .left, 0)],
  [some (0, .left, 14), some (1, .right, 16)],
  [none, none],
  [some (1, .right, 0), some (0, .left, 9)],
  [none, none],
  [some (1, .right, 11), some (0, .right, 12)],
  [some (1, .right, 13), some (1, .right, 12)],
  [some (0, .left, 14), some (0, .left, 20)],
  [some (1, .left, 15), some (1, .left, 14)],
  [some (1, .left, 4), some (0, .left, 23)],
  [none, some (1, .right, 3)],
  [none, none],
  [some (0, .right, 2), some (0, .left, 19)],
  [some (0, .right, 7), some (1, .left, 19)],
  [some (1, .left, 9), some (1, .left, 20)],
  [none, none],
  [some (0, .right, 0), some (0, .left, 22)],
  [some (1, .right, 24), some (1, .left, 23)],
  [some (1, .right, 16), some (1, .right, 24)]
]

def embed20 (q : Fin 20) : Fin 25 :=
  ([2, 0, 23, 3, 4, 1, 6, 7, 9, 11, 12, 13, 14, 15, 16, 24, 18, 19, 20, 22] :
    List (Fin 25)).getD q.val 0

theorem transition_embed20 (q : Fin 20) (a : Fin 2) :
    edited20.transition (embed20 q) a =
      (machine.transition q a).map fun t => (t.1, t.2.1, embed20 t.2.2) := by
  revert q a; decide

theorem step_embed20 (q : Fin 20) (T : Tape (Fin 2)) :
    step edited20 ⟨embed20 q, T⟩ =
      (step machine ⟨q, T⟩).map fun c => ⟨embed20 c.state, c.tape⟩ := by
  simp only [step, transition_embed20, Option.map_map]
  rcases machine.transition q T.head with _ | ⟨a, d, q'⟩ <;> rfl

theorem respects_embed20 :
    Respects (step machine) (step edited20)
      fun c₁ c₂ => c₂ = ⟨embed20 c₁.state, c₁.tape⟩ := by
  intro c₁ c₂ h
  subst h
  obtain ⟨q, T⟩ := c₁
  rcases e : step machine ⟨q, T⟩ with _ | c
  · simpa [step_embed20] using e
  · exact ⟨⟨embed20 c.state, c.tape⟩, rfl,
      Relation.TransGen.single (by simp [step_embed20, e])⟩

theorem machine_iff_edited20 :
    Halts machine ↔ (eval (step edited20) ⟨2, default⟩).Dom :=
  (tr_eval_dom' respects_embed20 rfl).symm

/-- H at the first cell of the selected unary block. The other block is
on the right for `false`, on the left for `true`. -/
def cfg (is_right : Bool) (q p : ℕ) : Cfg 25 2 :=
  ⟨7, Tape.mk' ((LBaseE is_right q).cons 0)
    (ListBlank.append (List.replicate (p + 1) 1) ((REndE is_right q).cons 0))⟩

def exitCfg (is_right is_prime : Bool) (q p : ℕ) : Cfg 25 2 :=
  if is_prime then
    ⟨6, Tape.mk'
      (ListBlank.append (List.replicate (p + 1) 1) ((LBaseE is_right q).cons 0))
      ((REndE is_right q).cons 0)⟩
  else
    ⟨4, Tape.mkL ((LBaseE is_right q).cons 0)
      (ListBlank.append (List.replicate (p + 1) 1) ((REndE is_right q).cons 0))⟩

def stage (w : ℕ) : Cfg 25 2 := cfg false 2 (2 * w + 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem boot49 : nSteps edited20 49 ⟨2, default⟩ = some (cfg false 0 4) := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem boot_stage : nSteps edited20 123 ⟨2, default⟩ = some (stage 0) := by
  rfl

#print axioms transition_embed20
#print axioms machine_iff_edited20
#print axioms boot49
#print axioms boot_stage

end Goldbach20Round3.Final20
