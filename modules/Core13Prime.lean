/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.

The generic division invariants and arithmetic induction below are adapted
from Cryptids/Legendre21.lean and Cryptids/Goldbach21.lean at commit
745c4e27153c4f748f3304625e65228bec127145. The reset and exit macros are modified
for a 13-state primality component. F is merged into P, and H is eliminated
by sending G1 through B1 and N0 through C0. The composite exit writes one
additional 1 before returning to D.
-/
import Cryptids.Legendre21

/-!
A 13-state primality component with a double-zero right guard.
Input: D on the third 1 of a block of p+1 ones, p >= 2.
Output: G on the first right zero if p is prime; D on the second right zero
if p is composite, after changing the first right zero to 1.
Arbitrary backgrounds beyond the guards are preserved.
This theorem does not construct a blank-tape Goldbach machine.
-/
namespace Goldbach20Round3.Core13

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21
open Turing (Dir)

structure TestCells (M : Machine 25 2) : Prop where
  h0_0 : M.transition 0 0 = some (0, .right, 11)
  h0_1 : M.transition 0 1 = some (1, .left, 22)
  h3_1 : M.transition 3 1 = some (1, .right, 6)
  h6_1 : M.transition 6 1 = some (0, .left, 0)
  h9_0 : M.transition 9 0 = some (1, .right, 0)
  h9_1 : M.transition 9 1 = some (0, .left, 9)
  h11_0 : M.transition 11 0 = some (1, .right, 11)
  h11_1 : M.transition 11 1 = some (0, .right, 12)
  h12_0 : M.transition 12 0 = some (1, .right, 13)
  h12_1 : M.transition 12 1 = some (1, .right, 12)
  h13_0 : M.transition 13 0 = some (0, .left, 14)
  h13_1 : M.transition 13 1 = some (0, .left, 20)
  h14_0 : M.transition 14 0 = some (0, .left, 15)
  h14_1 : M.transition 14 1 = some (1, .left, 14)
  h15_0 : M.transition 15 0 = some (1, .right, 23)
  h15_1 : M.transition 15 1 = some (1, .left, 23)
  h20_0 : M.transition 20 0 = some (1, .left, 9)
  h20_1 : M.transition 20 1 = some (1, .left, 20)
  h22_0 : M.transition 22 0 = some (0, .right, 0)
  h22_1 : M.transition 22 1 = some (0, .left, 22)
  h23_0 : M.transition 23 0 = some (1, .right, 24)
  h23_1 : M.transition 23 1 = some (1, .left, 23)
  h24_0 : M.transition 24 0 = some (1, .right, 3)
  h24_1 : M.transition 24 1 = some (1, .right, 24)

theorem pass_13_one_to_9 {M : Machine 25 2} (hM : TestCells M)
    (m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M (1 + ((m + 1) + 1))
      ⟨13, Tape.mk' (ListBlank.append (List.replicate (m + 1) 1) (L.cons 0)) (R.cons 1)⟩ =
      some ⟨9, Tape.mkL L ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ := by
  refine nSteps_bind_eq (step_one (step_mk'_left hM.h13_1 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h20_1 (m + 1) _ _) ?_
  exact step_one (step_mkL_left hM.h20_0 _ _)

theorem pass_9_b0_to_11 {M : Machine 25 2} (hM : TestCells M)
    (A : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M (3 + (A + (2 + A)))
      ⟨9, Tape.mkL (counterTape A 0 L_base) (R.cons 1)⟩ =
      some ⟨11, Tape.mk' (counterTape 0 A L_base) (R.cons 1)⟩ := by
  unfold counterTape
  simp only [List.replicate_zero, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right hM.h9_0 _ _)
      (step_nSteps (step_mk'_left hM.h0_1 _ _)
        (step_one (step_mkL_left hM.h22_1 _ _)))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h22_1 A _ _) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right hM.h22_0 _ _)
      (step_one (by
        rw [List.replicate_succ, ListBlank.append]
        exact step_mk'_right hM.h0_0 _ _))) ?_
  exact nSteps_mk'_right_scan hM.h11_0 A _ _

theorem pass_9_bsucc_to_11 {M : Machine 25 2} (hM : TestCells M)
    (A b : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M (1 + (b + (2 + b)))
      ⟨9, Tape.mkL (counterTape A (b + 1) L_base) R⟩ =
      some ⟨11, Tape.mk' (counterTape (A + 1) b L_base) R⟩ := by
  unfold counterTape
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (step_mkL_left hM.h9_1 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h9_1 b _ _) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right hM.h9_0 _ _)
      (step_one (by
        rw [List.replicate_succ, ListBlank.append]
        exact step_mk'_right hM.h0_0 _ _))) ?_
  exact nSteps_mk'_right_scan hM.h11_0 b _ _

theorem pass_11_b0 {M : Machine 25 2} (hM : TestCells M)
    (A m : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (3 + (A + (2 + A)))))
      ⟨11, Tape.mk' (counterTape A 0 L_base)
        ((ListBlank.append (List.replicate m 1) ((R.cons 1).cons 0)).cons 1)⟩ =
      some ⟨11, Tape.mk' (counterTape 0 A L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 hM.h11_1 hM.h12_1 hM.h12_0 m _ _)
    (nSteps_bind_eq (pass_13_one_to_9 hM m _ _)
      (pass_9_b0_to_11 hM A _ _))

theorem pass_11_bsucc {M : Machine 25 2} (hM : TestCells M)
    (A b m : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (1 + (b + (2 + b)))))
      ⟨11, Tape.mk' (counterTape A (b + 1) L_base)
        ((ListBlank.append (List.replicate m 1) ((R.cons 1).cons 0)).cons 1)⟩ =
      some ⟨11, Tape.mk' (counterTape (A + 1) b L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 hM.h11_1 hM.h12_1 hM.h12_0 m _ _)
    (nSteps_bind_eq (pass_13_one_to_9 hM m _ _)
      (pass_9_bsucc_to_11 hM A b _ _))

theorem pass_15_bsucc_to_6 {M : Machine 25 2} (hM : TestCells M)
    (A b : ℕ) (L_base R : ListBlank (Fin 2)) :
    nSteps M (1 + (b + (1 + ((b + 1) + 2))))
      ⟨15, Tape.mkL (counterTape A (b + 1) L_base) ((R.cons 1).cons 0)⟩ =
      some ⟨6, Tape.mk'
        ((ListBlank.append (List.replicate (A + b + 3) 1) (L_base.cons 0)).cons 1) R⟩ := by
  unfold counterTape
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (step_mkL_left hM.h15_1 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h23_1 b _ _) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq (step_one (step_mkL_right hM.h23_0 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan hM.h24_1 (b + 1) _ _) ?_
  have h_cnt : ListBlank.append (List.replicate (b + 1) 1)
      ((ListBlank.append (List.replicate A 1) (L_base.cons 0)).cons 1) =
      ListBlank.append (List.replicate (A + b + 2) 1) (L_base.cons 0) := by
    rw [append_replicate_cons, append_replicate_add]
    have : b + 1 + 1 + A = A + b + 2 := by omega
    rw [this]
  rw [h_cnt]
  refine step_nSteps (step_mk'_right hM.h24_0 _ _) ?_
  exact step_one (step_mk'_right hM.h3_1 _ _)

theorem pass_11_to_6 {M : Machine 25 2} (hM : TestCells M)
    (A b m : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    nSteps M ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (1 + (b + (1 + (b + 3))))))
      ⟨11, Tape.mk' (counterTape A (b + 1) L_base)
        ((ListBlank.append (List.replicate m 1) ((R_end.cons 0).cons 0)).cons 1)⟩ =
      some ⟨6, Tape.mk' ((ListBlank.append (List.replicate (A + b + 3) 1) (L_base.cons 0)).cons 1)
        (ListBlank.append (List.replicate m 1) (R_end.cons 0))⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 hM.h11_1 hM.h12_1 hM.h12_0 m _ _)
    (nSteps_bind_eq (nSteps_pass_13_zero_to_15 hM.h13_0 hM.h14_1 hM.h14_0 m _ _)
      (pass_15_bsucc_to_6 hM A b _ _))

/-- Composite exit: N and C fill the two zero cells, then P scans right.
This bypasses H and avoids scanning the two just-written 1 cells. -/
theorem pass_15_b0_to_exit {M : Machine 25 2} (hM : TestCells M)
    (A m : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    nSteps M (2 + (m + 1))
      ⟨15, Tape.mkL (counterTape (A + 1) 0 L_base)
        ((ListBlank.append (List.replicate (m + 1) 1) (R_end.cons 0)).cons 0)⟩ =
      some ⟨24, Tape.mk'
        (ListBlank.append (List.replicate (A + m + 4) 1) (L_base.cons 0)) (R_end.cons 0)⟩ := by
  unfold counterTape
  simp only [List.replicate_zero, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right hM.h15_0 _ _)
      (step_one (step_mk'_right hM.h23_0 _ _))) ?_
  have h3 : ListBlank.append (List.replicate (m + 1) 1)
      (((ListBlank.append (List.replicate (A + 1) 1) (L_base.cons 0)).cons 1).cons 1) =
      ListBlank.append (List.replicate (A + m + 4) 1) (L_base.cons 0) := by
    rw [append_replicate_cons, append_replicate_cons, append_replicate_add]
    have : m + 1 + 1 + 1 + (A + 1) = A + m + 4 := by omega
    rw [this]
  simpa only [h3] using
    nSteps_mk'_right_scan hM.h24_1 (m + 1)
      (((ListBlank.append (List.replicate (A + 1) 1) (L_base.cons 0)).cons 1).cons 1)
      (R_end.cons 0)

theorem pass_11_to_exit {M : Machine 25 2} (hM : TestCells M)
    (A m : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    nSteps M ((1 + (m + 1)) + ((1 + ((m + 1) + 1)) + (2 + (m + 1))))
      ⟨11, Tape.mk' (counterTape (A + 1) 0 L_base)
        ((ListBlank.append (List.replicate m 1) ((R_end.cons 0).cons 0)).cons 1)⟩ =
      some ⟨24, Tape.mk'
        (ListBlank.append (List.replicate (A + m + 4) 1) (L_base.cons 0)) (R_end.cons 0)⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 hM.h11_1 hM.h12_1 hM.h12_0 m _ _)
    (nSteps_bind_eq (nSteps_pass_13_zero_to_15 hM.h13_0 hM.h14_1 hM.h14_0 m _ _)
      (pass_15_b0_to_exit hM A m _ _))

theorem sim6_d {M : Machine 25 2} (hM : TestCells M)
    (k : ℕ) (L_base R_rest : ListBlank (Fin 2)) :
    let L_cnt := ListBlank.append (List.replicate (k + 2) 1) (L_base.cons 0)
    let R_mid := R_rest.cons 0
    nSteps M (2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + 1))))))
      ⟨6, Tape.mk' (L_cnt.cons 1) ((R_rest.cons 1).cons 1)⟩ =
      some ⟨0, Tape.mk' ((L_base.cons 0).cons 1)
        (ListBlank.append (0 :: (List.replicate k 0 ++ [1])) (R_mid.cons 1))⟩ := by
  dsimp only
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_left hM.h6_1 _ _)
      (step_one (step_mkL_left hM.h0_1 _ _))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h22_1 (k + 2) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right hM.h22_0 _ _)
      (step_one (step_mk'_right hM.h0_0 _ _))) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan hM.h11_0 (k + 1) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_right hM.h11_1 _ _)
      (step_nSteps (step_mk'_right hM.h12_0 _ _)
        (step_nSteps (step_mk'_left hM.h13_1 _ _)
          (step_nSteps (step_mkL_left hM.h20_1 _ _)
            (step_nSteps (step_mkL_left hM.h20_0 _ _)
              (step_one (step_mkL_left hM.h9_1 _ _))))))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h9_1 k _ _) ?_
  rw [append_replicate_cons, List.replicate_succ, ListBlank.append]
  apply step_one
  simpa [ListBlank.append_assoc] using
    step_mkL_right hM.h9_0
      (L_base.cons 0) (ListBlank.append (0 :: List.replicate k 0) (((R_rest.cons 0).cons 1).cons 1))

theorem sim6_accept {M : Machine 25 2} (hM : TestCells M)
    (k : ℕ) (L_base R_end : ListBlank (Fin 2)) :
    let L_cnt := ListBlank.append (List.replicate (k + 2) 1) (L_base.cons 0)
    nSteps M (2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + (1 + (k + 3))))))))
      ⟨6, Tape.mk' (L_cnt.cons 1) ((R_end.cons 0).cons 1)⟩ =
      some ⟨6, Tape.mk' ((L_cnt.cons 1).cons 1) (R_end.cons 0)⟩ := by
  dsimp only
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_left hM.h6_1 _ _)
      (step_one (step_mkL_left hM.h0_1 _ _))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h22_1 (k + 2) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mkL_right hM.h22_0 _ _)
      (step_one (step_mk'_right hM.h0_0 _ _))) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan hM.h11_0 (k + 1) _ _) ?_
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq
    (step_nSteps (step_mk'_right hM.h11_1 _ _)
      (step_nSteps (step_mk'_right hM.h12_0 _ _)
        (step_nSteps (step_mk'_left hM.h13_0 _ _)
          (step_nSteps (step_mkL_left hM.h14_1 _ _)
            (step_nSteps (step_mkL_left hM.h14_0 _ _)
              (step_one (step_mkL_left hM.h15_1 _ _))))))) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h23_1 k _ _) ?_
  refine nSteps_bind_eq (step_one (step_mkL_right hM.h23_0 _ _)) ?_
  rw [append_replicate_cons]
  refine nSteps_bind_eq (m := k + 1) (n := 2) (nSteps_mk'_right_scan hM.h24_1 (k + 1) _ _) ?_
  rw [append_replicate_cons]
  refine step_nSteps (step_mk'_right hM.h24_0 _ _) ?_
  exact step_one (step_mk'_right hM.h3_1 _ _)

/-- Inside the test of `k + 3 + r`: `q6` on the block, `k + 2` is the next divisor to try,
`r + 1` cells of the block are right of the head.  `L.cons 0` is the tape left of the block,
`R.cons 0` the tape right of it. -/
def tcfg6 (L R : ListBlank (Fin 2)) (k r : ℕ) : Cfg 25 2 :=
  ⟨6, Tape.mk' ((ListBlank.append (List.replicate (k + 2) 1) (L.cons 0)).cons 1)
    (ListBlank.append (List.replicate (r + 1) 1) (R.cons 0))⟩

def tcfg11 (L R : ListBlank (Fin 2)) (A B m r : ℕ) : Cfg 25 2 :=
  ⟨11, Tape.mk' (counterTape A B L)
    ((ListBlank.append (List.replicate (m + 1) 1)
      ((ListBlank.append (List.replicate r 1) (R.cons 0)).cons 0)).cons 1)⟩

/-- The block of p+1 ones is restored. Both outputs read its right separator:
prime exits in q6 (G), composite in state 24 (P). -/
def testExit (L R : ListBlank (Fin 2)) (is_prime : Bool) (p : ℕ) : Cfg 25 2 :=
  if is_prime then
    ⟨6, Tape.mk' (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)) (R.cons 0)⟩
  else
    ⟨24, Tape.mk' (ListBlank.append (List.replicate (p + 1) 1) (L.cons 0)) (R.cons 0)⟩

theorem tcfg11_step_b0 {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (A m r' : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps M s (tcfg11 L R A 0 m (r' + 1)) = some (tcfg11 L R 0 A (m + 1) r') := by
  have h_rep : ListBlank.append (List.replicate (r' + 1) 1) (R.cons 0) =
      (ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1 := rfl
  unfold tcfg11
  rw [h_rep]
  have h := pass_11_b0 hM A (m + 1) L (ListBlank.append (List.replicate r' 1) (R.cons 0))
  exact ⟨_, by omega, h⟩

theorem tcfg11_step_bsucc {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (A b m r' : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps M s (tcfg11 L R A (b + 1) m (r' + 1)) =
        some (tcfg11 L R (A + 1) b (m + 1) r') := by
  have h_rep : ListBlank.append (List.replicate (r' + 1) 1) (R.cons 0) =
      (ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1 := rfl
  unfold tcfg11
  rw [h_rep]
  have h := pass_11_bsucc hM A b (m + 1) L (ListBlank.append (List.replicate r' 1) (R.cons 0))
  exact ⟨_, by omega, h⟩

theorem tcfg11_drain {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (k r A B m : ℕ)
    (hAB : A + B = k + 1) (hdvd : (k + 2) ∣ B + m + 2) :
    ∃ A' B', A' + B' = k + 1 ∧ (k + 2) ∣ B' + (m + r) + 2 ∧
      ∃ s, nSteps M s (tcfg11 L R A B m r) = some (tcfg11 L R A' B' (m + r) 0) := by
  induction r generalizing A B m with
  | zero =>
    exact ⟨A, B, hAB, by simpa using hdvd, 0, rfl⟩
  | succ r' ih =>
    cases B with
    | zero =>
      obtain ⟨s₁, _, hs₁⟩ := tcfg11_step_b0 hM L R A m r'
      have hdvd' : (k + 2) ∣ A + (m + 1) + 2 := by
        have h_eq : A + (m + 1) + 2 = (0 + m + 2) + (k + 2) := by omega
        rw [h_eq]
        exact Nat.dvd_add_self_right.mpr hdvd
      obtain ⟨A', B', hAB', hdvd'', s₂, hs₂⟩ := ih 0 A (m + 1) (by omega) hdvd'
      have h_mr : m + 1 + r' = m + (r' + 1) := by omega
      rw [h_mr] at hdvd'' hs₂
      exact ⟨A', B', hAB', hdvd'', s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
    | succ b =>
      obtain ⟨s₁, _, hs₁⟩ := tcfg11_step_bsucc hM L R A b m r'
      have hdvd' : (k + 2) ∣ b + (m + 1) + 2 := by
        have h_eq : b + (m + 1) + 2 = b + 1 + m + 2 := by omega
        rwa [h_eq]
      obtain ⟨A', B', hAB', hdvd'', s₂, hs₂⟩ := ih (A + 1) b (m + 1) (by omega) hdvd'
      have h_mr : m + 1 + r' = m + (r' + 1) := by omega
      rw [h_mr] at hdvd'' hs₂
      exact ⟨A', B', hAB', hdvd'', s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

theorem tcfg6_step_enter {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (k r' : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps M s (tcfg6 L R k (r' + 1)) = some (tcfg11 L R 1 k 0 r') := by
  have h_rep : ListBlank.append (List.replicate (r' + 1 + 1) 1) (R.cons 0) =
      ((ListBlank.append (List.replicate r' 1) (R.cons 0)).cons 1).cons 1 := rfl
  unfold tcfg6 tcfg11
  rw [h_rep]
  have h1 := sim6_d hM k L (ListBlank.append (List.replicate r' 1) (R.cons 0))
  have h0_to_11 (L_b R_m : ListBlank (Fin 2)) :
      nSteps M (1 + k)
        ⟨0, Tape.mk' ((L_b.cons 0).cons 1)
          (ListBlank.append (0 :: (List.replicate k 0 ++ [1])) R_m)⟩ =
        some ⟨11, Tape.mk' (counterTape 1 k L_b) (R_m.cons 1)⟩ := by
    rw [ListBlank.append, ListBlank.append_assoc, ListBlank.append, ListBlank.append]
    refine nSteps_bind_eq (step_one
      (step_mk'_right hM.h0_0 _ _)) ?_
    exact nSteps_mk'_right_scan hM.h11_0 k _ _
  have h := nSteps_bind_eq h1 (h0_to_11 L _)
  exact ⟨_, by omega, h⟩

theorem tcfg6_pass_succ_dvd {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (k r' : ℕ)
    (hdvd : (k + 2) ∣ (k + 4 + r')) :
    ∃ s, 1 ≤ s ∧
      nSteps M s (tcfg6 L R k (r' + 1)) = some (testExit L R false (k + 4 + r')) := by
  obtain ⟨s₀, _, hs₀⟩ := tcfg6_step_enter hM L R k r'
  obtain ⟨A', B', hAB', hdvd', s₁, hs₁⟩ :=
    tcfg11_drain hM L R k r' 1 k 0 (by omega) (by simp)
  simp only [Nat.zero_add] at hdvd' hs₁
  have hB0 : B' = 0 := by
    have h_eq1 : k + 4 + r' = (r' + 2) + (k + 2) := by omega
    have h_eq2 : B' + r' + 2 = B' + (r' + 2) := by omega
    rw [h_eq1, Nat.dvd_add_self_right] at hdvd
    rw [h_eq2] at hdvd'
    exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_left hdvd).mpr hdvd') (by omega)
  subst hB0
  have hA : A' = k + 1 := by omega
  subst hA
  have h_fin := pass_11_to_exit hM k (r' + 1) L R
  have h_p : k + (r' + 1) + 4 = (k + 4 + r') + 1 := by omega
  have h_fin' :
      nSteps M ((1 + (r' + 1 + 1)) + ((1 + ((r' + 1 + 1) + 1)) + (2 + (r' + 1 + 1))))
        (tcfg11 L R (k + 1) 0 r' 0) = some (testExit L R false (k + 4 + r')) := by
    unfold tcfg11 testExit
    simpa [List.replicate_zero, ListBlank.append, h_p] using h_fin
  exact ⟨_, by omega, nSteps_bind_eq hs₀ (nSteps_bind_eq hs₁ h_fin')⟩

theorem tcfg6_pass_succ_not_dvd {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (k r' : ℕ)
    (hdvd : ¬ (k + 2) ∣ (k + 4 + r')) :
    ∃ s, 1 ≤ s ∧
      nSteps M s (tcfg6 L R k (r' + 1)) = some (tcfg6 L R (k + 1) r') := by
  obtain ⟨s₀, _, hs₀⟩ := tcfg6_step_enter hM L R k r'
  obtain ⟨A', B', hAB', hdvd', s₁, hs₁⟩ :=
    tcfg11_drain hM L R k r' 1 k 0 (by omega) (by simp)
  simp only [Nat.zero_add] at hdvd' hs₁
  cases B' with
  | zero =>
    exfalso
    apply hdvd
    have h_eq1 : k + 4 + r' = (r' + 2) + (k + 2) := by omega
    rw [h_eq1, Nat.dvd_add_self_right]
    simpa using hdvd'
  | succ b =>
    have h_fin := pass_11_to_6 hM A' b (r' + 1) L R
    have h_k : A' + b + 3 = (k + 1) + 2 := by omega
    have h_fin' :
        nSteps M ((1 + (r' + 1 + 1)) + ((1 + ((r' + 1 + 1) + 1)) + (1 + (b + (1 + (b + 3))))))
          (tcfg11 L R A' (b + 1) r' 0) = some (tcfg6 L R (k + 1) r') := by
      unfold tcfg11 tcfg6
      simpa [List.replicate_zero, ListBlank.append, h_k] using h_fin
    exact ⟨_, by omega, nSteps_bind_eq hs₀ (nSteps_bind_eq hs₁ h_fin')⟩

theorem tcfg6_eval {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (k r : ℕ) :
    ∃ s, 1 ≤ s ∧
      nSteps M s (tcfg6 L R k r) =
        some (testExit L R (decide (NoFactorFrom k (k + 3 + r))) (k + 3 + r)) := by
  induction r generalizing k with
  | zero =>
    have h_nf : NoFactorFrom k (k + 3 + 0) := by
      intro d hd1 hd2 hdvd
      have hd_eq : d = k + 2 := by omega
      subst hd_eq
      have h1 : (k + 2) ∣ 1 := by
        have h_add : (k + 2) ∣ (k + 2) + 1 := hdvd
        exact (Nat.dvd_add_right (Nat.dvd_refl (k + 2))).mp h_add
      have := Nat.le_of_dvd (by omega) h1
      omega
    rw [decide_eq_true h_nf]
    have h1 := sim6_accept hM k L R
    have h_cnt :
        ((ListBlank.append (List.replicate (k + 2) 1) (L.cons 0)).cons 1).cons 1 =
        ListBlank.append (List.replicate (k + 3 + 1) 1) (L.cons 0) := rfl
    refine ⟨2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + (1 + (k + 3))))))), by omega, ?_⟩
    unfold tcfg6 testExit
    simpa [Nat.add_zero, List.replicate_zero, ListBlank.append, h_cnt] using h1
  | succ r' ih =>
    have h_arith : k + 3 + (r' + 1) = k + 4 + r' := by omega
    rw [h_arith]
    by_cases hdvd : (k + 2) ∣ (k + 4 + r')
    · have h_nf : ¬ NoFactorFrom k (k + 4 + r') := fun h => h (k + 2) (by omega) (by omega) hdvd
      rw [decide_eq_false h_nf]
      exact tcfg6_pass_succ_dvd hM L R k r' hdvd
    · obtain ⟨s₁, _, hs₁⟩ := tcfg6_pass_succ_not_dvd hM L R k r' hdvd
      obtain ⟨s₂, _, hs₂⟩ := ih (k + 1)
      have h_arith2 : k + 1 + 3 + r' = k + 4 + r' := by omega
      rw [h_arith2] at hs₂
      have h_iff : NoFactorFrom k (k + 4 + r') ↔ NoFactorFrom (k + 1) (k + 4 + r') := by
        constructor
        · intro h d hd1 hd2
          exact h d (by omega) hd2
        · intro h d hd1 hd2
          rcases Nat.eq_or_lt_of_le hd1 with rfl | hd_gt
          · exact hdvd
          · exact h d (by omega) hd2
      have h_dec : decide (NoFactorFrom k (k + 4 + r')) =
          decide (NoFactorFrom (k + 1) (k + 4 + r')) := by
        simp [h_iff]
      rw [h_dec]
      exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-! ## The double-guard interface -/

/-- D on the third 1 of a block of `t+1` ones, with one left zero and
two right zeros protecting arbitrary backgrounds. -/
def inputCfg (L R : ListBlank (Fin 2)) (t : ℕ) : Cfg 25 2 :=
  ⟨3, Tape.mk' (((L.cons 0).cons 1).cons 1)
    (ListBlank.append (List.replicate (t - 1) 1) ((R.cons 0).cons 0))⟩

/-- Prime leaves both guards untouched and exits in G on the first right
zero. Composite changes that zero to 1 and exits in D on the second zero. -/
def outputCfg (L R : ListBlank (Fin 2)) (prime : Bool) (t : ℕ) : Cfg 25 2 :=
  if prime then
    ⟨6, Tape.mk' (ListBlank.append (List.replicate (t + 1) 1) (L.cons 0))
      ((R.cons 0).cons 0)⟩
  else
    ⟨3, Tape.mk' (ListBlank.append (List.replicate (t + 2) 1) (L.cons 0))
      (R.cons 0)⟩

theorem pre_eval {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, 1 ≤ s ∧ nSteps M s (inputCfg L R t) =
      some (testExit L (R.cons 0) (decide (IsPrime t)) t) := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht3
  · rw [decide_eq_true isPrime_two]
    exact ⟨1, by omega, step_one (step_mk'_right hM.h3_1 _ _)⟩
  · obtain ⟨r0, rfl⟩ : ∃ r0, t = r0 + 3 := ⟨t - 3, by omega⟩
    have h_enter : nSteps M 1 (inputCfg L R (r0 + 3)) =
        some (tcfg6 L (R.cons 0) 0 r0) := by
      have h_sub : r0 + 3 - 1 = r0 + 2 := by omega
      unfold inputCfg
      rw [h_sub]
      exact step_one (step_mk'_right hM.h3_1 _ _)
    obtain ⟨s₂, _, hs₂⟩ := tcfg6_eval hM L (R.cons 0) 0 r0
    have h_prime_iff : IsPrime (r0 + 3) ↔ NoFactorFrom 0 (0 + 3 + r0) := by
      unfold IsPrime
      have h_eq : 0 + 3 + r0 = r0 + 3 := by omega
      rw [h_eq]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have h_dec : decide (IsPrime (r0 + 3)) =
        decide (NoFactorFrom 0 (0 + 3 + r0)) := by
      simp [h_prime_iff]
    have h_eq : 0 + 3 + r0 = r0 + 3 := by omega
    rw [h_dec]
    rw [h_eq] at hs₂ ⊢
    exact ⟨1 + s₂, by omega, nSteps_bind_eq h_enter hs₂⟩

/-- A universal primality specification; no bounded input check is used. -/
theorem test_eval {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, 1 ≤ s ∧ nSteps M s (inputCfg L R t) =
      some (outputCfg L R (decide (IsPrime t)) t) := by
  obtain ⟨s, hs, h⟩ := pre_eval hM L R t ht
  by_cases hp : IsPrime t
  · rw [decide_eq_true hp] at h ⊢
    exact ⟨s, hs, h⟩
  · rw [decide_eq_false hp] at h ⊢
    refine ⟨s + 1, by omega, nSteps_bind_eq h ?_⟩
    exact step_one (step_mk'_right hM.h24_0 _ _)

/-! ## A real 20-state family

Indices 0..18 are the old letters A..S, and index 19 is U. The outer
controller has all fourteen cells of A,E,F,H,O,Q,R, together with D0 and G0.
The other 24 cells are fixed, so this family leaves seven whole states free.
-/

abbrev Action20 := Option (Fin 2 × Dir × Fin 20)

structure Controller where
  a0 : Action20
  a1 : Action20
  e0 : Action20
  e1 : Action20
  d0 : Action20
  f0 : Action20
  f1 : Action20
  g0 : Action20
  h0 : Action20
  h1 : Action20
  o0 : Action20
  o1 : Action20
  q0 : Action20
  q1 : Action20
  r0 : Action20
  r1 : Action20

def machine20 (c : Controller) : Machine 20 2 := Machine.ofRows [
  [c.a0, c.a1],
  [some (0, .right, 9), some (1, .left, 19)],
  [some (1, .right, 15), some (1, .left, 2)],
  [c.d0, some (1, .right, 6)],
  [c.e0, c.e1],
  [c.f0, c.f1],
  [c.g0, some (0, .left, 1)],
  [c.h0, c.h1],
  [some (1, .right, 1), some (0, .left, 8)],
  [some (1, .right, 9), some (0, .right, 10)],
  [some (1, .right, 11), some (1, .right, 10)],
  [some (0, .left, 12), some (0, .left, 18)],
  [some (0, .left, 13), some (1, .left, 12)],
  [some (1, .right, 2), some (1, .left, 2)],
  [c.o0, c.o1],
  [some (1, .right, 3), some (1, .right, 15)],
  [c.q0, c.q1],
  [c.r0, c.r1],
  [some (1, .left, 8), some (1, .left, 18)],
  [some (0, .right, 1), some (0, .left, 19)]
]

def embed (q : Fin 20) : Fin 25 :=
  ([2, 0, 23, 3, 4, 1, 6, 7, 9, 11, 12, 13, 14, 15, 16, 24, 18, 19, 20, 22] :
    List (Fin 25)).getD q.val 0

def liftAction (a : Action20) : Option (Fin 2 × Dir × Fin 25) :=
  a.map fun t => (t.1, t.2.1, embed t.2.2)

def machine25 (c : Controller) : Machine 25 2 := Machine.ofRows [
  [some (0, .right, 11), some (1, .left, 22)],
  [liftAction c.f0, liftAction c.f1],
  [liftAction c.a0, liftAction c.a1],
  [liftAction c.d0, some (1, .right, 6)],
  [liftAction c.e0, liftAction c.e1],
  [none, none],
  [liftAction c.g0, some (0, .left, 0)],
  [liftAction c.h0, liftAction c.h1],
  [none, none],
  [some (1, .right, 0), some (0, .left, 9)],
  [none, none],
  [some (1, .right, 11), some (0, .right, 12)],
  [some (1, .right, 13), some (1, .right, 12)],
  [some (0, .left, 14), some (0, .left, 20)],
  [some (0, .left, 15), some (1, .left, 14)],
  [some (1, .right, 23), some (1, .left, 23)],
  [liftAction c.o0, liftAction c.o1],
  [none, none],
  [liftAction c.q0, liftAction c.q1],
  [liftAction c.r0, liftAction c.r1],
  [some (1, .left, 9), some (1, .left, 20)],
  [none, none],
  [some (0, .right, 0), some (0, .left, 22)],
  [some (1, .right, 24), some (1, .left, 23)],
  [some (1, .right, 3), some (1, .right, 24)]
]

theorem all_controllers_have_test_cells (c : Controller) : TestCells (machine25 c) := by
  constructor <;> rfl

theorem embed_injective : Function.Injective embed := by decide

theorem transition_embed (c : Controller) (q : Fin 20) (a : Fin 2) :
    (machine25 c).transition (embed q) a =
      liftAction ((machine20 c).transition q a) := by
  fin_cases q <;> fin_cases a <;> rfl

def liftCfg (c : Cfg 20 2) : Cfg 25 2 := ⟨embed c.state, c.tape⟩

theorem liftCfg_injective : Function.Injective liftCfg := by
  intro c d h
  have hs := embed_injective (congrArg Cfg.state h)
  have ht := congrArg Cfg.tape h
  cases c
  cases d
  simp_all [liftCfg]

theorem step_embed (c : Controller) (x : Cfg 20 2) :
    step (machine25 c) (liftCfg x) =
      (step (machine20 c) x).map liftCfg := by
  rcases x with ⟨q, T⟩
  simp only [liftCfg, step, transition_embed, liftAction, Option.map_map]
  rcases (machine20 c).transition q T.head with _ | ⟨a, d, q'⟩ <;> rfl

def run20 (M : Machine 20 2) : ℕ → Cfg 20 2 → Option (Cfg 20 2)
  | 0, x => some x
  | n + 1, x => (step M x).bind (run20 M n)

theorem run20_embed (c : Controller) (n : ℕ) (x : Cfg 20 2) :
    nSteps (machine25 c) n (liftCfg x) =
      (run20 (machine20 c) n x).map liftCfg := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [nSteps_succ, run20, step_embed]
    cases e : step (machine20 c) x with
    | none => rfl
    | some y => simpa using ih y

theorem run20_of_renamed {c : Controller} {s : ℕ} {x y : Cfg 20 2}
    (h : nSteps (machine25 c) s (liftCfg x) = some (liftCfg y)) :
    run20 (machine20 c) s x = some y := by
  rw [run20_embed] at h
  cases e : run20 (machine20 c) s x with
  | none => simp [e] at h
  | some z =>
    simp only [e, Option.map_some, Option.some.injEq] at h
    exact congrArg some (liftCfg_injective h)

def input20 (L R : ListBlank (Fin 2)) (t : ℕ) : Cfg 20 2 :=
  ⟨3, (inputCfg L R t).tape⟩

def output20 (L R : ListBlank (Fin 2)) (prime : Bool) (t : ℕ) : Cfg 20 2 :=
  ⟨if prime then 6 else 3, (outputCfg L R prime t).tape⟩

theorem input20_embed (L R : ListBlank (Fin 2)) (t : ℕ) :
    liftCfg (input20 L R t) = inputCfg L R t := rfl

theorem output20_embed (L R : ListBlank (Fin 2)) (p : Bool) (t : ℕ) :
    liftCfg (output20 L R p t) = outputCfg L R p t := by
  cases p <;> rfl

/-- A proved primality interface for a real 20-state family, with sixteen free
controller cells and arbitrary protected left/right background tapes. -/
theorem prime_interface20 (c : Controller) (L R : ListBlank (Fin 2))
    (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, 1 ≤ s ∧ run20 (machine20 c) s (input20 L R t) =
      some (output20 L R (decide (IsPrime t)) t) := by
  obtain ⟨s, hs, h⟩ := test_eval (all_controllers_have_test_cells c) L R t ht
  refine ⟨s, hs, run20_of_renamed ?_⟩
  simpa only [input20_embed, output20_embed] using h

/-! ## A standalone 13-state primality component

Only D0 and G0 halt. The machine requires the explicit guarded unary input;
its blank-tape execution is not a Goldbach search.
-/

def closedController : Controller := {
  a0 := none, a1 := none, e0 := none, e1 := none,
  d0 := none, f0 := none, f1 := none, g0 := none, h0 := none, h1 := none, o0 := none, o1 := none,
  q0 := none, q1 := none, r0 := none, r1 := none
}

/-- Indices 0..12 are B C D G I J K L M N P S U. -/
def core13 : Machine 13 2 := Machine.ofRows [
  [some (0, .right, 5), some (1, .left, 12)],
  [some (1, .right, 10), some (1, .left, 1)],
  [none, some (1, .right, 3)],
  [none, some (0, .left, 0)],
  [some (1, .right, 0), some (0, .left, 4)],
  [some (1, .right, 5), some (0, .right, 6)],
  [some (1, .right, 7), some (1, .right, 6)],
  [some (0, .left, 8), some (0, .left, 11)],
  [some (0, .left, 9), some (1, .left, 8)],
  [some (1, .right, 1), some (1, .left, 1)],
  [some (1, .right, 2), some (1, .right, 10)],
  [some (1, .left, 4), some (1, .left, 11)],
  [some (0, .right, 0), some (0, .left, 12)]
]

def embed13 (q : Fin 13) : Fin 25 :=
  ([0, 23, 3, 6, 9, 11, 12, 13, 14, 15, 24, 20, 22] :
    List (Fin 25)).getD q.val 0

theorem embed13_injective : Function.Injective embed13 := by decide

theorem transition13_embed (q : Fin 13) (a : Fin 2) :
    (machine25 closedController).transition (embed13 q) a =
      (core13.transition q a).map fun t => (t.1, t.2.1, embed13 t.2.2) := by
  revert q a
  decide

def liftCfg13 (c : Cfg 13 2) : Cfg 25 2 := ⟨embed13 c.state, c.tape⟩

theorem liftCfg13_injective : Function.Injective liftCfg13 := by
  intro c d h
  have hs := embed13_injective (congrArg Cfg.state h)
  have ht := congrArg Cfg.tape h
  cases c
  cases d
  simp_all [liftCfg13]

theorem step13_embed (x : Cfg 13 2) :
    step (machine25 closedController) (liftCfg13 x) =
      (step core13 x).map liftCfg13 := by
  rcases x with ⟨q, T⟩
  simp only [liftCfg13, step, transition13_embed, Option.map_map]
  rcases core13.transition q T.head with _ | ⟨a, d, q'⟩ <;> rfl

def run13 : ℕ → Cfg 13 2 → Option (Cfg 13 2)
  | 0, x => some x
  | n + 1, x => (step core13 x).bind (run13 n)

theorem run13_embed (n : ℕ) (x : Cfg 13 2) :
    nSteps (machine25 closedController) n (liftCfg13 x) =
      (run13 n x).map liftCfg13 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [nSteps_succ, run13, step13_embed]
    cases e : step core13 x with
    | none => rfl
    | some y => simpa using ih y

def input13 (L R : ListBlank (Fin 2)) (t : ℕ) : Cfg 13 2 :=
  ⟨2, (inputCfg L R t).tape⟩

def output13 (L R : ListBlank (Fin 2)) (prime : Bool) (t : ℕ) : Cfg 13 2 :=
  ⟨if prime then 3 else 2, (outputCfg L R prime t).tape⟩

theorem input13_embed (L R : ListBlank (Fin 2)) (t : ℕ) :
    liftCfg13 (input13 L R t) = inputCfg L R t := rfl

theorem output13_embed (L R : ListBlank (Fin 2)) (p : Bool) (t : ℕ) :
    liftCfg13 (output13 L R p t) = outputCfg L R p t := by
  cases p <;> rfl

/-- The 13-state machine itself performs the complete promised primality test. -/
theorem prime_interface13 (L R : ListBlank (Fin 2)) (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, 1 ≤ s ∧ run13 s (input13 L R t) =
      some (output13 L R (decide (IsPrime t)) t) := by
  obtain ⟨s, hs, h⟩ := test_eval (all_controllers_have_test_cells closedController) L R t ht
  refine ⟨s, hs, ?_⟩
  rw [← input13_embed, run13_embed, ← output13_embed] at h
  cases e : run13 s (input13 L R t) with
  | none => simp [e] at h
  | some y =>
    simp only [e, Option.map_some, Option.some.injEq] at h
    exact congrArg some (liftCfg13_injective h)

theorem output13_halts (L R : ListBlank (Fin 2)) (p : Bool) (t : ℕ) :
    step core13 (output13 L R p t) = none := by
  cases p <;> simp [output13, outputCfg, step, core13, Machine.ofRows, listGetD, Tape.mk']

/-- The arithmetic predicate used by the imported division invariant is exactly
Mathlib's standard primality predicate. -/
theorem isPrime_iff_prime (t : ℕ) : IsPrime t ↔ Nat.Prime t :=
  Nat.prime_def_lt'.symm

theorem prime_interface13_nat (L R : ListBlank (Fin 2)) (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, 1 ≤ s ∧ run13 s (input13 L R t) =
      some (output13 L R (decide (Nat.Prime t)) t) := by
  simpa only [isPrime_iff_prime] using prime_interface13 L R t ht

theorem prime_interface20_nat (c : Controller) (L R : ListBlank (Fin 2))
    (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, 1 ≤ s ∧ run20 (machine20 c) s (input20 L R t) =
      some (output20 L R (decide (Nat.Prime t)) t) := by
  simpa only [isPrime_iff_prime] using prime_interface20 c L R t ht

#print axioms test_eval
#print axioms prime_interface20
#print axioms prime_interface13
#print axioms output13_halts
#print axioms prime_interface13_nat
#print axioms prime_interface20_nat

end Goldbach20Round3.Core13
