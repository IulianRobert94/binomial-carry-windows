/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Size
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
Choose h near K / (log K (log log K)^2). The number of colours per prime
is at most 40 log K (log log K)^2. We use the prime number theorem only
to retain the leading constant in the size of the whole code.
-/
namespace Windows
open Filter Real

private theorem pnt_upper {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, (K.primeCounting : ℝ) ≤ (1+δ) * ((K : ℝ) / log K) := by
  have hn : Tendsto (fun K : ℕ ↦ (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (Nat.isEquivalent_primeCounting.isLittleO.bound hd),
      hn.eventually (eventually_gt_atTop 1)] with K h hk
  simp only [Pi.sub_apply, Nat.floor_natCast] at h
  have hL : 0 < log K := Real.log_pos hk
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (K : ℝ) / log K)] at h
  linarith [(abs_le.mp h).2]

private theorem large_pow :
    ∀ᶠ K : ℕ in atTop, (log K)^6 ≤ (K : ℝ) := by
  have hn : Tendsto (fun K : ℕ ↦ (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_log_atTop.comp hn).eventually
      ((tendsto_exp_div_pow_atTop 6).eventually (eventually_ge_atTop 1)),
      hn.eventually (eventually_gt_atTop 1)] with K h hk
  have hL := Real.log_pos hk
  change 1 ≤ exp (log K) / (log K)^6 at h
  rw [Real.exp_log (by linarith : 0 < (K : ℝ)), one_le_div (by positivity)] at h
  exact h

private theorem log_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, log 40 + 2 * log t ≤ δ * t := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < δ/4 by positivity),
      eventually_ge_atTop (80/δ), eventually_gt_atTop 1] with t h he ht
  simp only [id_eq, Real.norm_of_nonneg (Real.log_pos ht).le,
    Real.norm_of_nonneg (show 0 ≤ t by linarith)] at h
  have he' := (div_le_iff₀ hd).mp he
  nlinarith [Real.log_le_self (show (0:ℝ) ≤ 40 by norm_num)]

structure Scales (K : ℕ) (δ : ℝ) : Prop where
  large : 1 < (K : ℝ)
  Lbig : 2 ≤ log K
  tBig : 2 ≤ log (log K)
  pow6 : log K ^ 6 ≤ (K : ℝ)
  primes : (K.primeCounting : ℝ) ≤ (1+δ) * ((K : ℝ) / log K)
  second : log 40 + 2 * log (log (log K)) ≤ δ * log (log K)
  slack : 200 ≤ δ * log (log K)
  ratio : 6 * log (log K) ≤ log K

theorem scales {δ : ℝ} (hd : 0 < δ) : ∀ᶠ K : ℕ in atTop, Scales K δ := by
  have hn : Tendsto (fun K : ℕ ↦ (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := tendsto_log_atTop.comp hn
  have ht := tendsto_log_atTop.comp hL
  filter_upwards [hn.eventually (eventually_gt_atTop 1), hL.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop 2), large_pow, pnt_upper hd, ht.eventually (log_small hd),
    ht.eventually (eventually_ge_atTop (200/δ)),
    hL.eventually (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/6 by norm_num))]
    with K hk hL' ht' hp hpi hlog hsl hratio
  change 200/δ ≤ log (log K) at hsl
  change 2 ≤ log K at hL'
  change 2 ≤ log (log K) at ht'
  change ‖log (log K)‖ ≤ (1:ℝ)/6 * ‖log K‖ at hratio
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (log K)),
      Real.norm_of_nonneg (by linarith : 0 ≤ log K)] at hratio
  exact ⟨hk, hL', ht', hp, hpi, hlog, by linarith [(div_le_iff₀ hd).mp hsl], by linarith⟩

end Windows
