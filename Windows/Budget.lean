/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Parameters

/-! Simultaneous bounds for the row and all its initial coefficients. -/
namespace Windows
open Filter Real

private theorem budget {D t δ a b h y : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hD : 2 ≤ D)
    (ht : 2 ≤ t) (hs : 200 ≤ δ*t) (ha0 : 0 ≤ a) (ha : a ≤ (1+δ)*D)
    (hb : b ≤ (1+δ)*t) (hh0 : 0 ≤ h) (hh : h*t^2 ≤ 2*D) (hy : y ≤ 2*D) :
    a * b + 2 + y + 64*h ≤ (1+4*δ)*D*t ∧ h * (18 + 2*b) ≤ δ*D := by
  have ht0 : 0 < t := by linarith
  have hD0 : 0 < D := by linarith
  have hh' : h ≤ D := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ t^2 by nlinarith) hh0]
  have hb' : b ≤ 2*t := by nlinarith
  constructor
  · have hc : a*b ≤ (1+3*δ)*D*t := by
      calc
        a*b ≤ ((1+δ)*D)*((1+δ)*t) :=
          (mul_le_mul_of_nonneg_left hb ha0).trans (mul_le_mul_of_nonneg_right ha (by positivity))
        _ = (1+δ)^2*(D*t) := by ring
        _ ≤ (1+3*δ)*(D*t) := by gcongr; nlinarith
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_right hs hD0.le
    linarith
  · apply le_of_mul_le_mul_right _ ht0
    calc
      _ ≤ h * (13*t) * t := by gcongr; linarith
      _ = 13*(h*t^2) := by ring
      _ ≤ 26*D := by linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hs hD0.le]

theorem selected_row {K : ℕ} {δ : ℝ} (s : Scales K δ) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ n : ℕ, K ≤ n ∧
    (K : ℝ) / log K ≤ log n ∧ log n ≤ (1+4*δ)*((K : ℝ)/log K)*log (log K) ∧
    (∀ k ≤ K, log (part K n k : ℝ) ≤ δ * log n) ∧
    ∃ h : ℕ, 0 < h ∧ (h : ℝ) * log (log K)^2 ≤ 2 * log n ∧ Covered K h n := by
  obtain ⟨h,hh,hhK,hKh,hsize,hcol⟩ := s.height
  obtain ⟨E,hKE,hlo,hhi⟩ := s.start
  have hE := hh.trans_le (hhK.trans hKE)
  obtain ⟨n,hen,hcap,hcover⟩ := covered_row hh hKh (hhK.trans hKE)
  have hn := hE.trans_le hen
  have hlog := Real.log_le_log (by exact_mod_cast hE : 0 < (E : ℝ))
    (by exact_mod_cast hen : (E : ℝ) ≤ n)
  have hlo' := hlo.trans hlog
  obtain ⟨hc, hu⟩ := budget hd hd1 (s.Lbig.trans s.base) s.tBig s.slack
    (Nat.cast_nonneg _) s.primes hcol (Nat.cast_nonneg _) hsize hhi
  refine ⟨n, hKE.trans hen, hlo', ?_, (fun k hk ↦ ?_),
    h, hh, hsize.trans (mul_le_mul_of_nonneg_left hlo' (by norm_num)), hcover⟩
  · exact (Real.log_le_log (by exact_mod_cast hn : 0 < (n : ℝ))
      (by exact_mod_cast hcap : (n : ℝ) ≤ rowCap K h E)).trans
        ((log_cap hE).trans hc)
  · exact (log_part hh hk (part_dvd hcover (hk.trans (hKE.trans hen)) hk)).trans
      (hu.trans (mul_le_mul_of_nonneg_left hlo' hd.le))

/-- The window statement with arbitrary relative error, at every large window size K.
The prime cutoff is K in *every* column. -/
theorem every_size {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ n : ℕ, K ≤ n ∧
      (K : ℝ) / log K ≤ log n ∧ log n ≤ (1+ε)*((K : ℝ)/log K)*log (log K) ∧
      ∀ k ≤ K, (part K n k : ℝ) ≤ (n : ℝ)^ε := by
  let δ := min (ε/4) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_right _ _
  have hs : 4*δ ≤ ε := by linarith [show δ ≤ ε/4 from min_le_left _ _]
  filter_upwards [scales hd] with K s
  obtain ⟨n,hk,hlo,hhi,hu,_⟩ := selected_row s hd hd1
  have hL : 0 < log K := Real.log_pos s.large
  have ht : 0 < log (log K) := by linarith [s.tBig]
  have hn : (0 : ℝ) < n := by
    have hkn : (K : ℝ) ≤ n := mod_cast hk
    linarith [s.large]
  refine ⟨n,hk,hlo,hhi.trans ?_,fun k h ↦ ?_⟩
  · gcongr
  · rw [Real.rpow_def_of_pos hn, ← log_le_iff_le_exp (by exact_mod_cast part_pos K n k)]
    refine (hu k h).trans ?_
    rw [mul_comm (log n)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg n)

end Windows
