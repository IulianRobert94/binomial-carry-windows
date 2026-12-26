/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Minimum
import Windows.Joint

/-! A coefficient of one on the shifted-carry scale for Erdős problem 684. -/
namespace Windows
open Filter Real

private theorem compare {K n : ℕ} {δ : ℝ} (s : Scales K δ) (hd : 0 < δ)
    (hd1 : δ < 1) (hlo : (K : ℝ) / log K ≤ log n)
    (hhi : log n ≤ (1+4*δ)*((K : ℝ)/log K)*log (log K)) :
    0 < log n ∧ 0 < log (log n) ∧ (1-δ)*log (log K) ≤ log (log (log n)) ∧
    log n * log (log n) ≤ (1+4*δ)*(K : ℝ)*log (log K) ∧
    log (log (log n)) ≤ log (log K) := by
  have hK : 0 < (K : ℝ) := by linarith [s.large]
  have hL : 0 < log K := Real.log_pos s.large
  have ht : 0 < log (log K) := by linarith [s.tBig]
  have hn := (div_pos hK hL).trans_le hlo
  have hll : log K / 2 ≤ log (log n) := by
    have := Real.log_le_log (div_pos hK hL) hlo
    rw [log_div hK.ne' hL.ne'] at this
    linarith [s.ratio]
  have hn' := (half_pos hL).trans_le hll
  have htop : log n ≤ K := by
    refine hhi.trans ?_
    rw [show (1+4*δ)*((K : ℝ)/log K)*log (log K) =
      (K : ℝ) * ((1+4*δ)*log (log K)) / log K by ring, div_le_iff₀ hL]
    apply mul_le_mul_of_nonneg_left _ hK.le
    nlinarith [s.ratio]
  refine ⟨hn, hn', ?_, ?_, Real.log_le_log hn' (Real.log_le_log hn htop)⟩
  · have := Real.log_le_log (half_pos hL) hll
    rw [log_div hL.ne' (by norm_num : (2:ℝ) ≠ 0)] at this
    linarith [s.slack, Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num)]
  · calc
      _ ≤ ((1+4*δ)*((K : ℝ)/log K)*log (log K))*log K :=
        mul_le_mul hhi (Real.log_le_log hn htop) hn'.le (by positivity)
      _ = _ := by field_simp

theorem beyond {K n : ℕ} {δ : ℝ} (hK : 20000 ≤ K) (hkn : K ≤ n) (hd : δ ≤ 1)
    (hu : ∀ k ≤ K, log (part K n k : ℝ) ≤ δ * log n) : K < Erdos684.f n := by
  by_contra! hbad
  have hs := (Erdos684.f_spec (hK.trans hkn)).2
  have hn : 1 ≤ n := by omega
  have hp := part_pos K n (Erdos684.f n)
  have hc : log (part K n (Erdos684.f n) : ℝ) ≤ log n :=
    (hu _ hbad).trans (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hd)
  have hb : part K n (Erdos684.f n) ≤ n := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hp) hpos).mp hc
  have hl := (smaller hbad n).trans hb
  exact not_lt.mpr (hl.trans (by nlinarith : n ≤ n^2)) hs

/-- For every positive c < 1 the Bae-normalized ratio exceeds c infinitely often.
All logarithms in this statement are natural. -/
theorem joint_coefficient_one {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ᶠ n : ℕ in atTop, 20000 ≤ n ∧ 0 < log n ∧ 0 < log (log n) ∧
    0 < log (log (log n)) ∧ ∃ K : ℕ, K < Erdos684.f n ∧
      K < Erdos457.q n (4 * log n / log (log (log n)) ^ 2) ∧
      c < ((K : ℝ) / log n) * (log (log (log n)) / log (log n)) := by
  let δ := (1-c) / 10
  have hd : 0 < δ := by unfold δ; linarith
  have hd1 : δ < 1 := by unfold δ; linarith
  have hratio : c*(1+4*δ) < 1-δ := by unfold δ; nlinarith
  rw [frequently_atTop]
  intro N
  obtain ⟨K0,hK0⟩ := eventually_atTop.mp (scales hd)
  let K := max K0 (max N 20000)
  have hK : 20000 ≤ K := by unfold K; omega
  have s : Scales K δ := hK0 K (le_max_left _ _)
  obtain ⟨n,hkn,hlo,hhi,hu,h,_hh,hsize,hcover⟩ := selected_row s hd hd1.le
  have hb := beyond hK hkn hd1.le hu
  obtain ⟨ha, ha', hl, hh, htop⟩ := compare s hd hd1 hlo hhi
  have ht : 0 < log (log K) := by linarith [s.tBig]
  have hp : (0:ℝ) < K := by linarith [s.large]
  have h3 := (mul_pos (sub_pos.mpr hd1) ht).trans_le hl
  have hq : K < Erdos457.q n (4 * log n / log (log (log n)) ^ 2) := by
    apply hcover.q_gt
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2*(h:ℝ)*log (log K)^2 := by gcongr
      _ ≤ _ := by linarith
  refine ⟨n, by unfold K at *; omega, hK.trans hkn, ha, ha', h3, K, hb, hq, ?_⟩
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos ha ha')]
  calc
    _ ≤ c * ((1+4*δ)*(K : ℝ)*log (log K)) := mul_le_mul_of_nonneg_left hh hc.le
    _ = c * (1+4*δ) * ((K : ℝ) * log (log K)) := by ring
    _ < (1-δ) * ((K : ℝ) * log (log K)) := mul_lt_mul_of_pos_right hratio (mul_pos hp ht)
    _ = (K : ℝ) * ((1-δ) * log (log K)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hp.le

theorem coefficient_one {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ᶠ n : ℕ in atTop, 20000 ≤ n ∧
    c < ((Erdos684.f n : ℝ) / log n) * (log (log (log n)) / log (log n)) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨n,hn,hn',ha,ha',h3,K,hf,_,hl⟩ :=
    frequently_atTop.mp (joint_coefficient_one hc hc1) N
  refine ⟨n,hn,hn',hl.trans_le ?_⟩
  have hf' : (K : ℝ) ≤ Erdos684.f n := by exact_mod_cast hf.le
  gcongr

end Windows
