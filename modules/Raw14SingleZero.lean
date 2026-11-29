/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.

The generic division macros are adapted from Core13Prime.lean and its
upstream Cryptids sources pinned at 745c4e27153c4f748f3304625e65228bec127145.
The single-zero N0 transition is deliberately unconstrained. A composite test
returns with one internal zero and an explicit proper divisor.
No blank-tape Goldbach-machine construction is claimed here.
-/
import Core13Prime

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
