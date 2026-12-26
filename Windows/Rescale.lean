/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Widths

namespace Windows
open Finset Filter Real Chebyshev Topology

noncomputable def width (r : ℕ) : ℝ :=
  1 / (r+1 : ℝ) +
  (4 / (4*r+3 : ℝ) - 3 / (3*r+3 : ℝ)) +
  (4 / (4*r+2 : ℝ) - 3 / (3*r+2 : ℝ)) +
  (if r = 0 then 0 else 4 / (4*r+1 : ℝ) - 3 / (3*r+1 : ℝ))

theorem width_bounds (r : ℕ) : 0 < width r ∧ width r ≤ 10 := by
  unfold width
  have h (i : ℝ) (hi : 1 ≤ i) :
      0 ≤ 4 / (4*r+i : ℝ) - 3 / (3*r+i : ℝ) ∧
      4 / (4*r+i : ℝ) - 3 / (3*r+i : ℝ) ≤ 4/i := by
    have hi0 : 0 < i := by linarith
    constructor
    · rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · apply (sub_le_self _ (by positivity : 0 ≤ 3 / (3*r+i : ℝ))).trans
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) r]
  have h1 : 1 / (r+1 : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
  have h2 : 0 < 1 / (r+1 : ℝ) := by positivity
  have := h 3 (by norm_num)
  have := h 2 (by norm_num)
  have := h 1 (by norm_num)
  split <;> constructor <;> linarith

noncomputable def testSize (a : ℝ) (N : ℕ) := ⌊a * (N:ℝ)^2⌋₊

noncomputable def charge (a : ℝ) (r N : ℕ) := ⌊a * width r * N⌋₊

theorem charge_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (r N : ℕ) :
    charge a r N ≤ 10*N := by
  have h := width_bounds r
  have hp := h.1
  have hh : (charge a r N : ℝ) ≤ a * width r * N := Nat.floor_le (by positivity)
  have hb : (charge a r N : ℝ) ≤ 1 * 10 * N := by
    apply hh.trans
    have := h.2
    gcongr
  rw [one_mul] at hb
  exact_mod_cast hb

theorem cast_top : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

theorem square_top : Tendsto (fun N : ℕ ↦ (N:ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp cast_top

theorem test_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ (testSize a N : ℝ) / (N:ℝ)^2) atTop (𝓝 a) := by
  have h := (tendsto_nat_floor_div_atTop.comp (square_top.const_mul_atTop ha)).mul_const a
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp [testSize]
  rw [div_mul_eq_mul_div, mul_comm _ a, mul_div_mul_left _ _ ha.ne']

theorem charge_ratio {a : ℝ} (ha : 0 < a) (r : ℕ) :
    Tendsto (fun N : ℕ ↦ (charge a r N : ℝ) / N) atTop (𝓝 (a * width r)) := by
  have hq := mul_pos ha (width_bounds r).1
  have h := (tendsto_nat_floor_div_atTop.comp (cast_top.const_mul_atTop hq)).mul_const (a*width r)
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp [charge]
  rw [div_mul_eq_mul_div, mul_comm _ (a*width r), mul_div_mul_left _ _ hq.ne']

theorem small_ratio :
    Tendsto (fun N : ℕ ↦ (↑(10*N) : ℝ) / (N:ℝ)^2) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (10:ℝ)) |>.div_atTop cast_top).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  push_cast
  field_simp

theorem size_guard {a : ℝ} (ha : 0 < a) : ∀ᶠ N in atTop, 10*N ≤ testSize a N := by
  filter_upwards [small_ratio.eventually_lt (test_ratio ha) ha, eventually_gt_atTop 0] with N h hn
  exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity : 0 < (N:ℝ)^2)).mp h).le

theorem theta_rescale {g : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto (fun N : ℕ ↦ g N / (N:ℝ)^2) atTop (𝓝 a))
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ theta (g N / d) / (N:ℝ)^2) atTop (𝓝 (a / d)) := by
  have hy : Tendsto (fun N : ℕ ↦ g N / d / (N:ℝ)^2) atTop (𝓝 (a / d)) :=
    (hg.div_const d).congr' (Eventually.of_forall fun _ ↦ div_right_comm _ _ _)
  have hx : Tendsto (fun N : ℕ ↦ g N / d) atTop atTop := by
    refine (hy.pos_mul_atTop (div_pos ha hd) square_top).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    simp [hn.ne']
  have ht := (tendsto_theta_div_atTop.comp hx).mul hy
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with N hN
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hN.ne']

end Windows
