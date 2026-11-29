/-
Copyright (c) 2026. Released under the Apache-2.0 license.
Arithmetic search and halting argument adapted from Google DeepMind's
Cryptids/Goldbach21.lean at 745c4e27153c4f748f3304625e65228bec127145.
Every operational premise in SearchInterface will be instantiated with
kernel-checked lemmas for the concrete machine in Goldbach20.lean.
-/
import Goldbach20Defs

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
