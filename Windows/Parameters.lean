/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Scales

/-! Rounding the two parameters of the finite construction. -/
namespace Windows
open Real

variable {K : ℕ} {δ : ℝ}

theorem Scales.base (s : Scales K δ) : log K ≤ (K : ℝ) / log K := by
  have hL : 0 < log K := Real.log_pos s.large
  rw [le_div_iff₀ hL, ← sq]
  exact (pow_le_pow_right₀ (show 1 ≤ log K by linarith [s.Lbig])
    (show 2 ≤ 6 by decide)).trans s.pow6

theorem Scales.height (s : Scales K δ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ K ∧ K ≤ h^2 ∧
    (h : ℝ) * log (log K)^2 ≤ 2 * ((K : ℝ) / log K) ∧
    log (colourCount K h : ℝ) ≤ (1+δ) * log (log K) := by
  let L := log K
  let t := log L
  let R := L * t^2
  have hL : 2 ≤ L := s.Lbig
  have ht : 2 ≤ t := s.tBig
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  have htL : t ≤ L := Real.log_le_self hL0.le
  have hK : 1 < (K : ℝ) := s.large
  have hR : 2 ≤ R := by
    have := one_le_pow₀ (show 1 ≤ t by linarith) (n := 2)
    unfold R
    nlinarith
  have hR0 : 0 < R := by linarith
  have hR2 : R^2 ≤ (K : ℝ) := by
    calc
      _ ≤ (L * L^2)^2 := by unfold R; gcongr
      _ = L^6 := by ring
      _ ≤ _ := s.pow6
  have hlo : R ≤ (K : ℝ) / R := (le_div_iff₀ hR0).mpr (by nlinarith)
  let h := ⌈(K : ℝ) / R⌉₊
  have hceil : (K : ℝ) / R ≤ h := Nat.le_ceil _
  have hceil' : (h : ℝ) ≤ 2 * (K / R : ℝ) := by
    have hb : (h : ℝ) < (K : ℝ)/R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hpos : 0 < (h : ℝ) := by linarith
  refine ⟨h, by exact_mod_cast hpos, ?_, ?_, ?_, ?_⟩
  · have hh : (h : ℝ) ≤ K := by
      refine hceil'.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hR0]
      nlinarith
    exact_mod_cast hh
  · have hh : (K : ℝ) ≤ (h : ℝ)^2 :=
      calc
        _ ≤ h * R := (div_le_iff₀ hR0).mp hceil
        _ ≤ (h : ℝ)^2 := by nlinarith [hlo.trans hceil]
    exact_mod_cast hh
  · change (h : ℝ) * t^2 ≤ 2 * ((K : ℝ) / L)
    rw [← mul_div_assoc, le_div_iff₀ hL0]
    rw [← mul_div_assoc, le_div_iff₀ hR0] at hceil'
    unfold R at hceil'
    nlinarith only [hceil']
  · have hdiv : ((K/h : ℕ) : ℝ) ≤ R := by
      apply le_of_mul_le_mul_left _ hpos
      refine le_trans ?_ ((div_le_iff₀ hR0).mp hceil)
      exact_mod_cast Nat.mul_div_le K h
    have hc : (colourCount K h : ℝ) ≤ 40 * R := by
      unfold colourCount
      push_cast
      linarith
    have hc0 : 0 < (colourCount K h : ℝ) := by unfold colourCount; positivity
    refine (Real.log_le_log hc0 hc).trans ?_
    unfold R
    rw [log_mul (by norm_num) (by positivity), log_mul hL0.ne' (by positivity), log_pow]
    change log 40 + (t + (↑(2:ℕ) : ℝ)*log t) ≤ (1+δ)*t
    have hs : log 40 + 2 * log t ≤ δ * t := s.second
    push_cast
    linarith

theorem Scales.start (s : Scales K δ) :
    ∃ E : ℕ, K ≤ E ∧ (K : ℝ) / log K ≤ log E ∧ log E ≤ 2 * ((K : ℝ) / log K) := by
  let D := (K : ℝ) / log K
  have hd : 2 ≤ D := s.Lbig.trans s.base
  let E := ⌈exp D⌉₊
  have hceil : exp D ≤ E := Nat.le_ceil _
  have hceil' : (E : ℝ) < exp D + 1 := Nat.ceil_lt_add_one (exp_pos D).le
  have he : 0 < (E : ℝ) := (exp_pos D).trans_le hceil
  have hk : 0 < (K : ℝ) := by linarith [s.large]
  have hkE : (K : ℝ) ≤ E := ((log_le_iff_le_exp hk).mp s.base).trans hceil
  refine ⟨E, by exact_mod_cast hkE, (le_log_iff_exp_le he).mpr hceil, ?_⟩
  have h1 : 1 ≤ exp D := Real.one_le_exp_iff.mpr (by linarith)
  refine (Real.log_le_log he (show (E : ℝ) ≤ 2 * exp D by linarith)).trans ?_
  rw [log_mul (by norm_num) (exp_pos D).ne', log_exp]
  change log 2 + D ≤ 2 * D
  linarith [Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num)]

end Windows
