/-
Goldbach20: complete proof source, assembled from the individually checked modules.

This file contains the explicit Machine 20 2 transition table, the unbounded
primality and outer-loop proofs, the all-zero blank-tape bootstrap, and the
unconditional final theorem
  Goldbach20Round3.Final20.halts_iff_not_goldbach.

Only pinned upstream Cryptids/Mathlib modules are imported. No local proof
object is imported; checking this source rechecks every new proof below.

Upstream: https://github.com/google-deepmind/cryptids
Commit: 745c4e27153c4f748f3304625e65228bec127145
Lean: leanprover/lean4:v4.35.0-rc4
All upstream-derived portions retain their Apache-2.0 notices.
-/
import Cryptids.Legendre21
import Cryptids.Semantics.Goldbach



/-! ## Source module: Core13Prime.lean -/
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

/-! ## Source module: Raw14SingleZero.lean -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.

The generic division macros are adapted from Core13Prime.lean and its
upstream Cryptids sources pinned at 745c4e27153c4f748f3304625e65228bec127145.
The single-zero N0 transition is deliberately unconstrained. A composite test
returns with one internal zero and an explicit proper divisor.
No blank-tape Goldbach-machine construction is claimed here.
-/

namespace Goldbach20Round3.Raw14SingleZero

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21
open Turing (Dir)
open Core13 (tcfg6 tcfg11)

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
  h14_0 : M.transition 14 0 = some (1, .left, 15)
  h14_1 : M.transition 14 1 = some (1, .left, 14)
  h15_1 : M.transition 15 1 = some (0, .left, 23)
  h16_1 : M.transition 16 1 = some (1, .right, 3)
  h20_0 : M.transition 20 0 = some (1, .left, 9)
  h20_1 : M.transition 20 1 = some (1, .left, 20)
  h22_0 : M.transition 22 0 = some (0, .right, 0)
  h22_1 : M.transition 22 1 = some (0, .left, 22)
  h23_0 : M.transition 23 0 = some (1, .right, 24)
  h23_1 : M.transition 23 1 = some (1, .left, 23)
  h24_0 : M.transition 24 0 = some (1, .right, 16)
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
    nSteps M (1 + (b + (1 + (b + 3))))
      ⟨15, Tape.mkL (counterTape A (b + 1) L_base) ((R.cons 1).cons 1)⟩ =
      some ⟨6, Tape.mk'
        ((ListBlank.append (List.replicate (A + b + 3) 1) (L_base.cons 0)).cons 1) R⟩ := by
  unfold counterTape
  rw [List.replicate_succ, ListBlank.append]
  refine nSteps_bind_eq (step_one (step_mkL_left hM.h15_1 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mkL_left_scan hM.h23_1 b _ _) ?_
  refine nSteps_bind_eq (step_one (step_mkL_right hM.h23_0 _ _)) ?_
  refine nSteps_bind_eq (nSteps_mk'_right_scan hM.h24_1 b _ _) ?_
  have h_cnt : ListBlank.append (List.replicate b 1)
      ((ListBlank.append (List.replicate A 1) (L_base.cons 0)).cons 1) =
      ListBlank.append (List.replicate (A + b + 1) 1) (L_base.cons 0) := by
    rw [append_replicate_cons, append_replicate_add]
    have : b + 1 + A = A + b + 1 := by omega
    rw [this]
  rw [h_cnt]
  refine step_nSteps (step_mk'_right hM.h24_0 _ _) ?_
  refine step_nSteps (step_mk'_right hM.h16_1 _ _) ?_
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

/-- N reads the unique internal zero; no N0 instruction is executed. -/
def rawExit (L R : ListBlank (Fin 2)) (p d : ℕ) : Cfg 25 2 :=
  ⟨15, Tape.mkL (counterTape (d - 1) 0 L)
    ((ListBlank.append (List.replicate (p - d) 1) (R.cons 0)).cons 1)⟩

/-- The accepted output restores all p+1 ones and reads the right guard. -/
def primeExit (L R : ListBlank (Fin 2)) (p : ℕ) : Cfg 25 2 :=
  Core13.testExit L R true p

theorem pass_11_to_raw {M : Machine 25 2} (hM : TestCells M)
    (A m : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M ((1 + (m + 1)) + (1 + ((m + 1) + 1)))
      ⟨11, Tape.mk' (counterTape (A + 1) 0 L)
        ((ListBlank.append (List.replicate m 1) ((R.cons 0).cons 0)).cons 1)⟩ =
      some ⟨15, Tape.mkL (counterTape (A + 1) 0 L)
        ((ListBlank.append (List.replicate (m + 1) 1) (R.cons 0)).cons 1)⟩ :=
  nSteps_bind_eq (nSteps_pass_11_to_13 hM.h11_1 hM.h12_1 hM.h12_0 m _ _)
    (nSteps_pass_13_zero_to_15 hM.h13_0 hM.h14_1 hM.h14_0 m _ _)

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
  refine nSteps_bind_eq (nSteps_mk'_right_scan hM.h24_1 k _ _) ?_
  rw [append_replicate_cons]
  refine step_nSteps (step_mk'_right hM.h24_0 _ _) ?_
  refine step_nSteps (step_mk'_right hM.h16_1 _ _) ?_
  exact step_one (step_mk'_right hM.h3_1 _ _)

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
      nSteps M s (tcfg6 L R k (r' + 1)) = some (rawExit L R (k + 4 + r') (k + 2)) := by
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
  have h_fin := pass_11_to_raw hM k (r' + 1) L R
  have h_d : k + 2 - 1 = k + 1 := by omega
  have h_pd : k + 4 + r' - (k + 2) = r' + 1 + 1 := by omega
  have h_fin' :
      nSteps M ((1 + (r' + 1 + 1)) + (1 + ((r' + 1 + 1) + 1)))
        (tcfg11 L R (k + 1) 0 r' 0) =
          some (rawExit L R (k + 4 + r') (k + 2)) := by
    unfold tcfg11 rawExit
    simpa [List.replicate_zero, ListBlank.append, h_d, h_pd] using h_fin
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

/-- A test either certifies all remaining divisors absent or exposes one.
The raw composite result stops on N0 before any outer-controller action. -/
def PassResult (L R : ListBlank (Fin 2)) (k p : ℕ) (out : Cfg 25 2) : Prop :=
  (NoFactorFrom k p ∧ out = primeExit L R p) ∨
    ∃ d, k + 2 ≤ d ∧ d < p ∧ d ∣ p ∧ out = rawExit L R p d

theorem tcfg6_eval {M : Machine 25 2} (hM : TestCells M)
    (L R : ListBlank (Fin 2)) (k r : ℕ) :
    ∃ s out, 1 ≤ s ∧ nSteps M s (tcfg6 L R k r) = some out ∧
      PassResult L R k (k + 3 + r) out := by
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
    have h1 := sim6_accept hM k L R
    have h_cnt :
        ((ListBlank.append (List.replicate (k + 2) 1) (L.cons 0)).cons 1).cons 1 =
        ListBlank.append (List.replicate (k + 3 + 1) 1) (L.cons 0) := rfl
    refine ⟨2 + ((k + 2) + (2 + ((k + 1) + (6 + (k + (1 + (k + 3))))))),
      primeExit L R (k + 3 + 0), by omega, ?_, Or.inl ⟨h_nf, rfl⟩⟩
    unfold tcfg6 primeExit Core13.testExit
    simpa [Nat.add_zero, List.replicate_zero, ListBlank.append, h_cnt] using h1
  | succ r' ih =>
    have h_arith : k + 3 + (r' + 1) = k + 4 + r' := by omega
    rw [h_arith]
    by_cases hdvd : (k + 2) ∣ (k + 4 + r')
    · obtain ⟨s, hs, h⟩ := tcfg6_pass_succ_dvd hM L R k r' hdvd
      exact ⟨s, _, hs, h, Or.inr ⟨k + 2, by omega, by omega, hdvd, rfl⟩⟩
    · obtain ⟨s₁, hs₁, h₁⟩ := tcfg6_pass_succ_not_dvd hM L R k r' hdvd
      obtain ⟨s₂, out, hs₂, h₂, hout⟩ := ih (k + 1)
      have h_arith2 : k + 1 + 3 + r' = k + 4 + r' := by omega
      rw [h_arith2] at hout
      refine ⟨s₁ + s₂, out, by omega, nSteps_bind_eq h₁ h₂, ?_⟩
      rcases hout with ⟨hnf, heq⟩ | ⟨d, hd, hdp, hdvd', heq⟩
      · refine Or.inl ⟨?_, heq⟩
        intro d hd hdp
        rcases Nat.eq_or_lt_of_le hd with rfl | hlt
        · exact hdvd
        · exact hnf d (by omega) hdp
      · exact Or.inr ⟨d, by omega, hdp, hdvd', heq⟩

/-! ## First-one entry and restored exits -/

/-- H reads the first of p+1 ones. A single zero on each side protects
arbitrary backgrounds. H1, O1, D1 form the three-step entry. -/
def inputCfg (L R : ListBlank (Fin 2)) (p : ℕ) : Cfg 25 2 :=
  ⟨7, Tape.mk' (L.cons 0)
    (ListBlank.append (List.replicate (p + 1) 1) (R.cons 0))⟩

/-- The whole p+1-one block is restored; E reads its left zero guard. -/
def compositeExit (L R : ListBlank (Fin 2)) (p : ℕ) : Cfg 25 2 :=
  ⟨4, Tape.mkL (L.cons 0)
    (ListBlank.append (List.replicate (p + 1) 1) (R.cons 0))⟩

def outputCfg (L R : ListBlank (Fin 2)) (prime : Bool) (p : ℕ) : Cfg 25 2 :=
  if prime then primeExit L R p else compositeExit L R p

def InputResult (L R : ListBlank (Fin 2)) (p : ℕ) (out : Cfg 25 2) : Prop :=
  (IsPrime p ∧ out = primeExit L R p) ∨
    ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ p ∧ out = rawExit L R p d

theorem raw_input_eval {M : Machine 25 2} (hM : TestCells M)
    (hEntry : M.transition 7 1 = some (1, .right, 16))
    (L R : ListBlank (Fin 2)) (p : ℕ) (hp : 2 ≤ p) :
    ∃ s out, 3 ≤ s ∧ nSteps M s (inputCfg L R p) = some out ∧
      InputResult L R p out := by
  rcases Nat.eq_or_lt_of_le hp with rfl | hp3
  · refine ⟨3, primeExit L R 2, by omega, ?_, Or.inl ⟨isPrime_two, rfl⟩⟩
    exact step_nSteps (step_mk'_right hEntry _ _)
      (step_nSteps (step_mk'_right hM.h16_1 _ _)
        (step_one (step_mk'_right hM.h3_1 _ _)))
  · obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
    have henter : nSteps M 3 (inputCfg L R (r + 3)) = some (tcfg6 L R 0 r) := by
      exact step_nSteps (step_mk'_right hEntry _ _)
        (step_nSteps (step_mk'_right hM.h16_1 _ _)
          (step_one (step_mk'_right hM.h3_1 _ _)))
    obtain ⟨s, out, hs, h, hout⟩ := tcfg6_eval hM L R 0 r
    have heq : 0 + 3 + r = r + 3 := by omega
    rw [heq] at hout
    refine ⟨3 + s, out, by omega, nSteps_bind_eq henter h, ?_⟩
    rcases hout with ⟨hnf, hout⟩ | ⟨d, hd, hdp, hdvd, hout⟩
    · exact Or.inl ⟨⟨by omega, hnf⟩, hout⟩
    · exact Or.inr ⟨d, hd, hdp, hdvd, hout⟩

/-- With N0=1LE and E1=1LE, restoring the one hole and scanning its left
prefix takes exactly d steps, independently of the right-hand suffix. -/
theorem raw_restore_left {M : Machine 25 2}
    (hN : M.transition 15 0 = some (1, .left, 4))
    (hE : M.transition 4 1 = some (1, .left, 4))
    (L R : ListBlank (Fin 2)) (p d : ℕ) (hd1 : 1 ≤ d) (hdp : d ≤ p) :
    nSteps M d (rawExit L R p d) = some (compositeExit L R p) := by
  have hsteps : d = 1 + (d - 1) := by omega
  nth_rw 1 [hsteps]
  unfold rawExit counterTape
  simp only [List.replicate_zero, ListBlank.append]
  refine nSteps_bind_eq (step_one (step_mkL_left hN _ _)) ?_
  have hscan := nSteps_mkL_left_scan hE (d - 1) (L.cons 0)
    (((ListBlank.append (List.replicate (p - d) 1) (R.cons 0)).cons 1).cons 1)
  have hcount : ListBlank.append (List.replicate (d - 1) 1)
      (((ListBlank.append (List.replicate (p - d) 1) (R.cons 0)).cons 1).cons 1) =
      ListBlank.append (List.replicate (p + 1) 1) (R.cons 0) := by
    rw [append_replicate_cons, append_replicate_cons, append_replicate_add]
    congr 2
    omega
  simpa only [compositeExit, hcount] using hscan

/-- Universal single-zero prime/composite interface used by the complete
candidate. No bound on p, run time, or the protected backgrounds occurs. -/
theorem test_eval {M : Machine 25 2} (hM : TestCells M)
    (hEntry : M.transition 7 1 = some (1, .right, 16))
    (hN : M.transition 15 0 = some (1, .left, 4))
    (hE : M.transition 4 1 = some (1, .left, 4))
    (L R : ListBlank (Fin 2)) (p : ℕ) (hp : 2 ≤ p) :
    ∃ s, 3 ≤ s ∧ nSteps M s (inputCfg L R p) =
      some (outputCfg L R (decide (IsPrime p)) p) := by
  obtain ⟨s, out, hs, h, hout⟩ := raw_input_eval hM hEntry L R p hp
  by_cases hprime : IsPrime p
  · rw [decide_eq_true hprime]
    rcases hout with ⟨_, rfl⟩ | ⟨d, hd, hdp, hdvd, _⟩
    · exact ⟨s, hs, h⟩
    · exact False.elim (hprime.2 d hd hdp hdvd)
  · rw [decide_eq_false hprime]
    rcases hout with ⟨hp', _⟩ | ⟨d, hd, hdp, hdvd, rfl⟩
    · exact False.elim (hprime hp')
    · exact ⟨s + d, by omega,
        nSteps_bind_eq h (raw_restore_left hN hE L R p d (by omega) (by omega))⟩

#print axioms tcfg6_eval
#print axioms raw_input_eval
#print axioms raw_restore_left
#print axioms test_eval

end Goldbach20Round3.Raw14SingleZero

/-! ## Source module: OuterSingleZero20.lean -/
/-
Exact generic outer macros for the raw14 single-zero Goldbach20 candidate.
The primality calculation and global halting equivalence are separate.
No finite simulation is used in any theorem below.
-/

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

/-! ## Source module: Goldbach20Defs.lean -/
/-
Copyright (c) 2026. Released under the Apache-2.0 license.
Concrete twenty-state, two-symbol, single-tape machine; A is the blank start.
The auxiliary 25-state presentation is only a proof renaming.
-/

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

/-! ## Source module: Goldbach20Outer.lean -/
/-
Concrete instantiations of the exact outer-controller macros.
All five outer fields of SearchInterface, plus the p=1 boundary, are
proved here for Final20.edited20.
-/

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

/-! ## Source module: Goldbach20Core.lean -/
/-
Copyright (c) 2026. Released under the Apache-2.0 license.
The concrete twenty-state machine's complete selected-block primality interface.
The generic raw14 certificate handles every p >= 2; the p = 1 branch is
the explicit five-step H/O/D/E path proved in the outer certificate.
-/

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

/-! ## Source module: Goldbach20Search.lean -/
/-
Copyright (c) 2026. Released under the Apache-2.0 license.
Arithmetic search and halting argument adapted from Google DeepMind's
Cryptids/Goldbach21.lean at 745c4e27153c4f748f3304625e65228bec127145.
Every operational premise in SearchInterface will be instantiated with
kernel-checked lemmas for the concrete machine in Goldbach20.lean.
-/

namespace Goldbach20Round3.Final20

open ConjectureMachines StateTransition
open ConjectureMachines.Goldbach21
open Turing (Dir)

structure SearchInterface : Prop where
  eval : ∀ (is_right : Bool) (q p : ℕ), 1 ≤ p →
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (cfg is_right q p) =
      some (exitCfg is_right (decide (IsPrime p)) q p)
  prime_cross : ∀ (q p : ℕ),
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg false true q p) =
      some (cfg true p q)
  right_composite : ∀ (p0 q : ℕ),
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg true false (p0 + 1) q) =
      some (cfg false (q + 1) p0)
  left_composite : ∀ (q p0 : ℕ),
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg false false q (p0 + 1)) =
      some (cfg false (q + 1) p0)
  reset : ∀ (w p q0 : ℕ), p + (q0 + 1) = 2 * w + 4 →
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (exitCfg true true p (q0 + 1)) =
      some (cfg false 0 (2 * w + 6))
  halt_zero : ∀ (q : ℕ),
    ∃ s c, nSteps edited20 s (cfg false q 0) = some c ∧ step edited20 c = none

theorem partner_fail_succ (iface : SearchInterface) (q p0 : ℕ) (hq : 1 ≤ q)
    (hfail : ¬ (IsPrime (p0 + 2) ∧ IsPrime q)) :
    ∃ s, 1 ≤ s ∧
      nSteps edited20 s (cfg false q (p0 + 2)) = some (cfg false (q + 1) (p0 + 1)) := by
  obtain ⟨s₁, _, hs₁⟩ := iface.eval false q (p0 + 2) (by omega)
  by_cases hp_prime : IsPrime (p0 + 2)
  · have hq_not_prime : ¬ IsPrime q := fun hq_pr => hfail ⟨hp_prime, hq_pr⟩
    rw [decide_eq_true hp_prime] at hs₁
    obtain ⟨s₂, _, hs₂⟩ := iface.prime_cross q (p0 + 2)
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨s₃, _, hs₃⟩ := iface.eval true (p0 + 2) (q' + 1) (by omega)
    rw [decide_eq_false hq_not_prime] at hs₃
    obtain ⟨s₄, _, hs₄⟩ := iface.right_composite (p0 + 1) (q' + 1)
    exact ⟨_, by omega, nSteps_bind_eq hs₁ (nSteps_bind_eq hs₂ (nSteps_bind_eq hs₃ hs₄))⟩
  · rw [decide_eq_false hp_prime] at hs₁
    obtain ⟨s₂, _, hs₂⟩ := iface.left_composite q (p0 + 1)
    exact ⟨_, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem partner_pass (iface : SearchInterface) (w q0 p : ℕ) (hp : 1 ≤ p) (hsum : p + (q0 + 1) = 2 * w + 4)
    (hp_prime : IsPrime p) (hq_prime : IsPrime (q0 + 1)) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (cfg false (q0 + 1) p) = some (stage (w + 1)) := by
  obtain ⟨s₁, _, hs₁⟩ := iface.eval false (q0 + 1) p hp
  rw [decide_eq_true hp_prime] at hs₁
  obtain ⟨s₂, _, hs₂⟩ := iface.prime_cross (q0 + 1) p
  obtain ⟨s₃, _, hs₃⟩ := iface.eval true p (q0 + 1) (by omega)
  rw [decide_eq_true hq_prime] at hs₃
  obtain ⟨s₄, _, hs₄⟩ := iface.reset w p q0 hsum
  obtain ⟨s₅, _, hs₅⟩ := iface.eval false 0 (2 * w + 6) (by omega)
  have h_not_prime : ¬ IsPrime (2 * w + 6) := by
    intro ⟨_, hnf⟩
    exact hnf 2 (by omega) (by omega) ⟨w + 3, by omega⟩
  rw [decide_eq_false h_not_prime] at hs₅
  obtain ⟨s₆, _, hs₆⟩ := iface.left_composite 0 (2 * w + 5)
  obtain ⟨s₇, _, hs₇⟩ := partner_fail_succ iface 1 (2 * w + 3) (by omega)
    (fun ⟨_, h1⟩ => not_isPrime_one h1)
  have h_target : cfg false (1 + 1) (2 * w + 3 + 1) = stage (w + 1) := by
    unfold stage
    congr 1
  rw [h_target] at hs₇
  exact ⟨_, by omega,
    nSteps_bind_eq hs₁ (nSteps_bind_eq hs₂ (nSteps_bind_eq hs₃
      (nSteps_bind_eq hs₄ (nSteps_bind_eq hs₅ (nSteps_bind_eq hs₆ hs₇)))))⟩

theorem partner_fail_one (iface : SearchInterface) (q : ℕ) :
    ∃ s c, nSteps edited20 s (cfg false q 1) = some c ∧ step edited20 c = none := by
  obtain ⟨s₁, _, hs₁⟩ := iface.eval false q 1 (by omega)
  rw [decide_eq_false not_isPrime_one] at hs₁
  obtain ⟨s₂, _, hs₂⟩ := iface.left_composite q 0
  obtain ⟨s₃, c, hs₃, hnone⟩ := iface.halt_zero (q + 1)
  exact ⟨_, c, nSteps_bind_eq hs₁ (nSteps_bind_eq hs₂ hs₃), hnone⟩

theorem search_advance (iface : SearchInterface) (w q p0 : ℕ) (hq : 1 ≤ q) (hsum : q + (p0 + 1) = 2 * w + 4)
    {p' : ℕ} (hp' : p' ≤ p0) (hp1 : IsPrime (p' + 1)) (hq1 : IsPrime (2 * w + 4 - (p' + 1))) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (cfg false q (p0 + 1)) = some (stage (w + 1)) := by
  induction p0 generalizing q with
  | zero =>
    have hp'0 : p' = 0 := by omega
    subst hp'0
    exact absurd hp1 not_isPrime_one
  | succ p1 ih =>
    by_cases hcurr : IsPrime (p1 + 2) ∧ IsPrime q
    · obtain ⟨q0, rfl⟩ : ∃ q0, q = q0 + 1 := ⟨q - 1, by omega⟩
      exact partner_pass iface w q0 (p1 + 2) (by omega) (by omega) hcurr.1 hcurr.2
    · have hp'_le : p' ≤ p1 := by
        rcases Nat.eq_or_lt_of_le hp' with rfl | hlt
        · exfalso
          apply hcurr
          have hq_eq : q = 2 * w + 4 - (p1 + 2) := by omega
          rw [hq_eq]
          exact ⟨hp1, hq1⟩
        · omega
      obtain ⟨s₁, _, hs₁⟩ := partner_fail_succ iface q p1 hq hcurr
      obtain ⟨s₂, _, hs₂⟩ := ih (q + 1) (by omega) (by omega) hp'_le
      exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem search_halt (iface : SearchInterface) (w q p0 : ℕ) (hq : 1 ≤ q) (hsum : q + (p0 + 1) = 2 * w + 4)
    (hno : ∀ p' ≤ p0, ¬ (IsPrime (p' + 1) ∧ IsPrime (2 * w + 4 - (p' + 1)))) :
    ∃ s c, nSteps edited20 s (cfg false q (p0 + 1)) = some c ∧ step edited20 c = none := by
  induction p0 generalizing q with
  | zero =>
    exact partner_fail_one iface q
  | succ p1 ih =>
    have hcurr : ¬ (IsPrime (p1 + 2) ∧ IsPrime q) := by
      intro ⟨hp_pr, hq_pr⟩
      have hq_eq : q = 2 * w + 4 - (p1 + 2) := by omega
      rw [hq_eq] at hq_pr
      exact hno (p1 + 1) (by omega) ⟨hp_pr, hq_pr⟩
    obtain ⟨s₁, _, hs₁⟩ := partner_fail_succ iface q p1 hq hcurr
    obtain ⟨s₂, c, hs₂, hnone⟩ := ih (q + 1) (by omega) (by omega)
      (fun p' hp' => hno p' (by omega))
    exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩

theorem stage_advance (iface : SearchInterface) (w : ℕ) (h : HasGoldbachPair (2 * w + 4)) :
    ∃ s, 1 ≤ s ∧ nSteps edited20 s (stage w) = some (stage (w + 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have ha2 : 2 ≤ a := ha.1
  have hb2 : 2 ≤ b := hb.1
  have hp' : b - 1 ≤ 2 * w + 1 := by omega
  have hb_eq : b - 1 + 1 = b := by omega
  have ha_eq : 2 * w + 4 - (b - 1 + 1) = a := by omega
  refine search_advance iface w 2 (2 * w + 1) (by omega) (by omega) hp' ?_ ?_
  · rwa [hb_eq]
  · rwa [ha_eq]

theorem stage_halt (iface : SearchInterface) (w : ℕ) (h : ¬ HasGoldbachPair (2 * w + 4)) :
    ∃ s c, nSteps edited20 s (stage w) = some c ∧ step edited20 c = none := by
  refine search_halt iface w 2 (2 * w + 1) (by omega) (by omega) ?_
  intro p' hp' ⟨hp1, hq1⟩
  exact h ⟨2 * w + 4 - (p' + 1), p' + 1, hq1, hp1, by omega⟩

theorem stage_iter_bounded (iface : SearchInterface) (N : ℕ) (hall : ∀ w < N, HasGoldbachPair (2 * w + 4)) :
    ∃ s, N ≤ s ∧ nSteps edited20 s (stage 0) = some (stage N) := by
  induction N with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, _, hs₁⟩ := ih (fun w hw => hall w (Nat.lt_succ_of_lt hw))
    obtain ⟨s₂, _, hs₂⟩ := stage_advance iface N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem stage_reach_or_halt (iface : SearchInterface) (w : ℕ) :
    (∃ s, nSteps edited20 s (stage 0) = some (stage w)) ∨
    (∃ s c, nSteps edited20 s (stage 0) = some c ∧ step edited20 c = none) := by
  induction w with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ w ih =>
    rcases ih with ⟨s₁, hs₁⟩ | hhalt
    · by_cases hw : HasGoldbachPair (2 * w + 4)
      · obtain ⟨s₂, _, hs₂⟩ := stage_advance iface w hw
        exact Or.inl ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt iface w hw
        exact Or.inr ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
    · exact Or.inr hhalt

theorem halts_edited20_iff_exists_counterexample (iface : SearchInterface) :
    (eval (step edited20) ⟨2, default⟩).Dom ↔ ∃ w : ℕ, ¬ HasGoldbachPair (2 * w + 4) := by
  rw [nSteps_eval_dom boot_stage]
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases counterexample_or_all_stages (k + 1) with hce | hall
    · exact hce
    · obtain ⟨s, hks, hs⟩ := stage_iter_bounded iface (k + 1) hall
      have h_eq_none := nSteps_eq_none_of_step_none s hk hnone (by omega)
      rw [h_eq_none] at hs
      cases hs
  · rintro ⟨w, hw⟩
    have h_halt : ∃ s c, nSteps edited20 s (stage 0) = some c ∧ step edited20 c = none := by
      rcases stage_reach_or_halt iface w with ⟨s₁, hs₁⟩ | hhalt
      · obtain ⟨s₂, c, hs₂, hnone⟩ := stage_halt iface w hw
        exact ⟨s₁ + s₂, c, nSteps_bind_eq hs₁ hs₂, hnone⟩
      · exact hhalt
    obtain ⟨s, c, hs, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches hs, hnone⟩⟩


theorem halts_iff_not_goldbach_of_interface (iface : SearchInterface) :
    Halts machine ↔ ¬ GoldbachConjecture := by
  rw [machine_iff_edited20, halts_edited20_iff_exists_counterexample iface]
  rw [ConjectureMachines.Goldbach21.Semantics.goldbachConjecture_iff_all_stages]
  push Not
  rfl

#print axioms halts_iff_not_goldbach_of_interface

end Goldbach20Round3.Final20

/-! ## Source module: Goldbach20.lean -/
/-
An explicit 20-state binary Turing machine for the strong Goldbach conjecture.
All components below are instantiated with the concrete transition table.
No conjectural operational interface remains as a theorem parameter.

Arithmetic and tape machinery are adapted from the Apache-2.0 Cryptids
project at commit 745c4e27153c4f748f3304625e65228bec127145.
-/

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

/-! ## Source module: Goldbach20Reachability.lean -/
/-
Optional finite audit of the explicit twenty-state Goldbach machine.
All twenty working states are reached in the first 64 primitive steps
from the blank initial configuration. No state is merely unused padding.
This establishes reachability, not a lower bound on all equivalent machines.
-/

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
