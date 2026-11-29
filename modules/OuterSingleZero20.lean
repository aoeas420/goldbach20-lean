/-
Exact generic outer macros for the raw14 single-zero Goldbach20 candidate.
The primality calculation and global halting equivalence are separate.
No finite simulation is used in any theorem below.
-/
import Cryptids.Legendre21

namespace Goldbach20Round3.SingleZeroOuter

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21
open Turing (Dir)

structure Cells (M : Machine 25 2) : Prop where
  hA1 : M.transition 2 1 = some (0, .right, 1)
  hD0 : M.transition 3 0 = some (0, .left, 4)
  hE0 : M.transition 4 0 = some (1, .left, 18)
  hE1 : M.transition 4 1 = some (1, .left, 4)
  hF0 : M.transition 1 0 = some (1, .left, 18)
  hF1 : M.transition 1 1 = some (1, .right, 1)
  hG0 : M.transition 6 0 = some (0, .right, 7)
  hH0 : M.transition 7 0 = some (0, .left, 14)
  hH1 : M.transition 7 1 = some (1, .right, 16)
  hM0 : M.transition 14 0 = some (1, .left, 15)
  hN1 : M.transition 15 1 = some (0, .left, 23)
  hC0 : M.transition 23 0 = some (1, .right, 24)
  hC1 : M.transition 23 1 = some (1, .left, 23)
  hP0 : M.transition 24 0 = some (1, .right, 16)
  hP1 : M.transition 24 1 = some (1, .right, 24)
  hO0 : M.transition 16 0 = none
  hO1 : M.transition 16 1 = some (1, .right, 3)
  hQ0 : M.transition 18 0 = some (0, .right, 2)
  hQ1 : M.transition 18 1 = some (0, .left, 19)
  hR0 : M.transition 19 0 = some (0, .right, 7)
  hR1 : M.transition 19 1 = some (1, .left, 19)

def inputCfg (L R : ListBlank (Fin 2)) (p : ℕ) : Cfg 25 2 :=
  ⟨7, Tape.mk' (L.cons 0)
    (ListBlank.append (List.replicate (p + 1) 1) (R.cons 0))⟩

def primeExit (L R : ListBlank (Fin 2)) (p : ℕ) : Cfg 25 2 :=
  ⟨6, Tape.mk' (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0))
    (R.cons 0)⟩

def compositeExit (L R : ListBlank (Fin 2)) (p : ℕ) : Cfg 25 2 :=
  ⟨4, Tape.mkL (L.cons 0)
    (ListBlank.append (List.replicate (p + 1) 1) (R.cons 0))⟩

def pairCfg (L R : ListBlank (Fin 2)) (p q : ℕ) : Cfg 25 2 :=
  inputCfg L (ListBlank.append (List.replicate (q + 1) 1) (R.cons 0)) p

def rightCfg (L R : ListBlank (Fin 2)) (p q : ℕ) : Cfg 25 2 :=
  inputCfg (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)) R q

theorem left_prime {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) (p q : ℕ) :
    nSteps M 1
      (primeExit L (ListBlank.append (List.replicate (q + 1) 1) (R.cons 0)) p) =
      some (rightCfg L R p q) :=
  step_one (step_mk'_right hM.hG0 _ _)

theorem e_to_f {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) :
    nSteps M 3 ⟨4, Tape.mkL ((L.cons 0).cons 0) R⟩ =
      some ⟨1, Tape.mk' ((L.cons 0).cons 0) R⟩ :=
  step_nSteps (step_mkL_left hM.hE0 _ _)
    (step_nSteps (step_mkL_right hM.hQ0 _ _)
      (step_one (step_mk'_right hM.hA1 _ _)))

theorem f_to_h {M : Machine 25 2} (hM : Cells M)
    (p : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M ((p + 2) + (2 + (p + 1 + 1)))
      ⟨1, Tape.mk' (L.cons 0)
        (ListBlank.append (List.replicate (p + 2) 1) (R.cons 0))⟩ =
      some ⟨7, Tape.mk' (L.cons 0)
        (ListBlank.append (List.replicate (p + 1) 1) ((R.cons 1).cons 0))⟩ := by
  refine nSteps_bind_eq (nSteps_mk'_right_scan hM.hF1 (p + 2) _ _) ?_
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_left hM.hF0 _ _)
      (step_one (step_mkL_left hM.hQ1 _ _))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.hR1 (p + 1) _ _) ?_
  exact step_one (step_mkL_right hM.hR0 _ _)

theorem e_to_h {M : Machine 25 2} (hM : Cells M)
    (p : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M (2 * p + 9)
      ⟨4, Tape.mkL ((L.cons 0).cons 0)
        (ListBlank.append (List.replicate (p + 2) 1) (R.cons 0))⟩ =
      some ⟨7, Tape.mk' ((L.cons 0).cons 0)
        (ListBlank.append (List.replicate (p + 1) 1) ((R.cons 1).cons 0))⟩ := by
  have heq : 2 * p + 9 = 3 + ((p + 2) + (2 + (p + 1 + 1))) := by omega
  rw [heq]
  exact nSteps_bind_eq (e_to_f hM _ _) (f_to_h hM p (L.cons 0) R)

/-- The first argument p+1 decreases to p; the right number increases by one. -/
theorem left_composite {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) (p q : ℕ) :
    nSteps M (2 * p + 9)
      (compositeExit (L.cons 0)
        (ListBlank.append (List.replicate (q + 1) 1) (R.cons 0)) (p + 1)) =
      some (pairCfg (L.cons 0) R p (q + 1)) :=
  e_to_h hM p L (ListBlank.append (List.replicate (q + 1) 1) (R.cons 0))

theorem e_across_pair {M : Machine 25 2} (hM : Cells M)
    (p : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M (2 + (p + 1 + 1))
      ⟨4, Tape.mkL
        ((ListBlank.append (List.replicate (p + 2) 1) (L.cons 0)).cons 0) R⟩ =
      some ⟨7, Tape.mk' (L.cons 0)
        (ListBlank.append (List.replicate (p + 1) 1) ((R.cons 1).cons 0))⟩ := by
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_left hM.hE0 _ _)
      (step_one (step_mkL_left hM.hQ1 _ _))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.hR1 (p + 1) _ _) ?_
  exact step_one (step_mkL_right hM.hR0 _ _)

theorem right_composite {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) (p q : ℕ) :
    nSteps M (p + 4)
      (compositeExit (ListBlank.append (List.replicate (p + 2) 1) (L.cons 0)) R q) =
      some (pairCfg L R p (q + 1)) := by
  have heq : p + 4 = 2 + (p + 1 + 1) := by omega
  rw [heq]
  exact e_across_pair hM p L (ListBlank.append (List.replicate (q + 1) 1) (R.cons 0))

theorem one_to_composite {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) :
    nSteps M 5 (inputCfg L R 1) = some (compositeExit L R 1) :=
  step_nSteps (step_mk'_right hM.hH1 _ _)
    (step_nSteps (step_mk'_right hM.hO1 _ _)
      (step_nSteps (step_mk'_left hM.hD0 _ _)
        (step_nSteps (step_mkL_left hM.hE1 _ _)
          (step_one (step_mkL_left hM.hE1 _ _)))))

theorem zero_halts {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) :
    nSteps M 2 (inputCfg L R 0) = none := by
  rw [nSteps_succ, show step M (inputCfg L R 0) =
    some ⟨16, Tape.mk' ((L.cons 0).cons 1) (R.cons 0)⟩ from
      step_mk'_right hM.hH1 _ _]
  simp only [Option.bind_some, nSteps_succ, nSteps_zero, Tape.mk'_cons, step,
    hM.hO0, Option.map_none, Option.bind_none]

/-- A single block is split into (p,0), without changing the tape outside
the two adjacent zero guards and the explicitly displayed right zero. -/
theorem merged_split {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) (p : ℕ) :
    nSteps M (2 * p + 9) (compositeExit (L.cons 0) (R.cons 0) (p + 1)) =
      some (pairCfg (L.cons 0) R p 0) :=
  e_to_h hM p L (R.cons 0)

/-- After a successful right test, the old separator is filled and two
right guards supply the new tail. The result is a single block of p+q+4
ones, with E on its left zero. -/
theorem right_prime_merge_raw {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) (p q : ℕ) :
    nSteps M (4 + (q + (1 + (q + (3 + (p + q + 4))))))
      (primeExit (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0))
        (R.cons 0) q) =
      some (compositeExit L R (p + q + 3)) := by
  refine nSteps_bind_eq (m := 4)
    (c₁ := ⟨23, Tape.mkL
      (ListBlank.append (List.replicate q 1)
        ((ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)).cons 0))
      (((R.cons 0).cons 1).cons 0)⟩) ?_ ?_
  · exact step_nSteps (step_mk'_right hM.hG0 _ _)
      (step_nSteps (step_mk'_left hM.hH0 _ _)
        (step_nSteps (step_mkL_left hM.hM0 _ _)
          (step_one (step_mkL_left hM.hN1 _ _))))
  · refine nSteps_bind_eq (nSteps_mkL_left_scan hM.hC1 q _ _) ?_
    refine nSteps_bind_eq (step_one (step_mkL_right hM.hC0 _ _)) ?_
    refine nSteps_bind_eq (nSteps_mk'_right_scan hM.hP1 q _ _) ?_
    refine nSteps_bind_eq
      (step_nSteps (step_mk'_right hM.hP0 _ _)
        (step_nSteps (step_mk'_right hM.hO1 _ _)
          (step_one (step_mk'_left hM.hD0 _ _)))) ?_
    have hmerge :
        ((ListBlank.append (List.replicate q 1)
          ((ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)).cons 1)).cons 1).cons 1 =
        ListBlank.append (List.replicate (p + q + 4) 1) (L.cons 0) := by
      rw [append_replicate_cons, append_replicate_add]
      have hcnt : p + q + 4 = (q + 1 + (p + 1)) + 2 := by omega
      rw [hcnt]
      rfl
    rw [hmerge]
    exact nSteps_mkL_left_scan hM.hE1 (p + q + 4) _ _

theorem right_prime_merge {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) (p q : ℕ) :
    nSteps M (p + 3 * q + 12)
      (primeExit (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0))
        (R.cons 0) q) =
      some (compositeExit L R (p + q + 3)) := by
  have heq : p + 3 * q + 12 = 4 + (q + (1 + (q + (3 + (p + q + 4))))) := by omega
  rw [heq]
  exact right_prime_merge_raw hM L R p q

/-- A successful pair restarts at (p+q+2,0). Three right zeros and two
left zeros isolate the arbitrary unchanged background. -/
theorem right_prime_reset {M : Machine 25 2} (hM : Cells M)
    (L R : ListBlank (Fin 2)) (p q : ℕ) :
    nSteps M (3 * p + 5 * q + 25)
      (primeExit
        (ListBlank.append (List.replicate (p + 1) 1) ((L.cons 0).cons 0))
        ((R.cons 0).cons 0) q) =
      some (pairCfg (L.cons 0) R (p + q + 2) 0) := by
  have heq : 3 * p + 5 * q + 25 = (p + 3 * q + 12) + (2 * (p + q + 2) + 9) := by omega
  rw [heq]
  exact nSteps_bind_eq (right_prime_merge hM (L.cons 0) (R.cons 0) p q)
    (merged_split hM L R (p + q + 2))

#print axioms left_composite
#print axioms right_composite
#print axioms right_prime_reset
#print axioms zero_halts

end Goldbach20Round3.SingleZeroOuter
