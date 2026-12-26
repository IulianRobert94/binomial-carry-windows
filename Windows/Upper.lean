/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Sum
import Windows.MassLimit
import Windows.Scales

/-! A worst-case upper bound on the same minimum. -/
namespace Windows
open Finset Filter Real

private theorem cost_le {n N : ℕ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 10*N ≤ testSize a N)
    (hl : ∀ i ∈ Icc 1 (10*N), log (↑(n+i) : ℝ) ≤ (N:ℝ)+2) (r : ℕ) :
    contribution a r N ≤ (∑ p ∈ layer (testSize a N) (10*N) r,
      (min (10*N) (deficit n p) : ℕ) * log (p : ℝ)) / (N:ℝ)^3 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (capacity layer_prime hl (charge_le ha ha1 r N))
  exact sub_le_sub (mul_le_mul_of_nonneg_left (lowerMass_le hs r) (Nat.cast_nonneg _)) le_rfl

theorem upper_from_layers {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {J : ℕ}
    (hJ : 4 < a * ∑ r ∈ range J, width r ^ 2) :
    ∀ᶠ n : ℕ in atTop, ∃ k ≤ n, (k:ℝ) < 4*a*(log n)^2 ∧
      n^2 < Erdos684.smallPrimePart n k := by
  have hn := tendsto_log_atTop.comp cast_top
  have hN := tendsto_nat_floor_atTop.comp hn
  have hs : ∀ᶠ N in atTop, 10*N ≤ testSize a N := size_guard ha
  filter_upwards [hN.eventually (overflow ha hJ), hN.eventually hs, scales one_pos,
    eventually_gt_atTop 0] with n ho hB hscale hn0
  let N := ⌊log n⌋₊
  let T := testSize a N
  change 10*N ≤ T at hB
  have hfloor : (N:ℝ) ≤ log n := Nat.floor_le (Real.log_natCast_nonneg n)
  have hlo : log n ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have ht : (4*T:ℝ) ≤ 4*a*(log n)^2 := by
    rw [mul_assoc]
    have h' : (T:ℝ) ≤ a * (N:ℝ)^2 := Nat.floor_le (by positivity)
    exact mul_le_mul_of_nonneg_left (h'.trans (by gcongr)) (by norm_num)
  have ht' : 4*T ≤ n := by
    have hh : (4*T:ℝ) ≤ n := by
      refine ht.trans (le_trans ?_ hscale.pow6)
      rw [show (log n)^6 = (log n)^4 * (log n)^2 by ring]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hscale.Lbig 4
      linarith
    exact_mod_cast hh
  have hl (i : ℕ) (hi : i ∈ Icc 1 (10*N)) : log (↑(n+i) : ℝ) ≤ (N:ℝ)+2 := by
    have hi' := (mem_Icc.mp hi).2
    have hsum : (↑(n+i) : ℝ) ≤ 2 * n := by exact_mod_cast (show n+i ≤ 2*n by omega)
    apply (Real.log_le_log (by positivity) hsum).trans
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  by_contra! hbad
  have hh (k : ℕ) (hk : k ∈ Ico (3*T) (4*T)) : Erdos684.smallPrimePart n k ≤ n^2 := by
    have hku := (mem_Ico.mp hk).2
    exact hbad k (by omega) ((show (k:ℝ) < 4*T by exact_mod_cast hku).trans_le ht)
  apply not_le.mpr ho
  change (∑ r ∈ range J, contribution a r N) ≤ _
  refine (sum_le_sum (s := range J) fun r _ ↦ cost_le ha ha1 hB hl r).trans ?_
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (quarter_budget ht' hh J).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo (by norm_num)) (Nat.cast_nonneg T))

theorem upper_witness :
    ∀ᶠ n : ℕ in atTop, ∃ k ≤ n, (k:ℝ) < 739/200*(log n)^2 ∧
      n^2 < Erdos684.smallPrimePart n k := by
  rw [show (739:ℝ)/200 = 4*(739/800) by norm_num]
  obtain ⟨j,h⟩ : ∃ j : ℕ, 1000000 ≤ j := ⟨_,le_rfl⟩
  exact upper_from_layers (J := j) (by norm_num) (by norm_num) (width_certificate h)

theorem upper_bound :
    ∀ᶠ n : ℕ in atTop, (Erdos684.f n : ℝ) < 739/200 * (log n)^2 := by
  filter_upwards [upper_witness] with n h
  obtain ⟨k,hkn,hk,hu⟩ := h
  have hf : Erdos684.f n ≤ k := Nat.sInf_le (s := {j : ℕ | j ≤ n ∧
    n^2 < Erdos684.smallPrimePart n j}) (show k ∈ _ from ⟨hkn,hu⟩)
  exact (Nat.cast_le.mpr hf).trans_lt hk

end Windows
