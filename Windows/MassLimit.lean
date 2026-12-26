/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Rescale

namespace Windows
open Finset Filter Real Chebyshev Topology

theorem layer_ratio {a : ℝ} (ha : 0 < a) (r : ℕ) :
    Tendsto (fun N : ℕ ↦ lowerMass (testSize a N) (10*N) r / (N:ℝ)^2)
      atTop (𝓝 (a * width r)) := by
  have ht := test_ratio ha
  have hb : Tendsto (fun N ↦ (↑(testSize a N - 10*N) : ℝ) / (N:ℝ)^2) atTop (𝓝 a) := by
    have hu := ht.sub small_ratio
    rw [sub_zero] at hu
    refine hu.congr' ?_
    filter_upwards [size_guard ha] with N hN
    rw [Nat.cast_sub hN, sub_div]
  have h4 : Tendsto (fun N ↦ (↑(4*testSize a N) : ℝ) / (N:ℝ)^2) atTop (𝓝 (4*a)) := by
    refine (ht.const_mul 4).congr fun N ↦ ?_
    push_cast
    ring
  have h3 : Tendsto (fun N ↦ (↑(3*testSize a N + 10*N) : ℝ) / (N:ℝ)^2)
      atTop (𝓝 (3*a)) := by
    have hu := (ht.const_mul 3).add small_ratio
    rw [add_zero] at hu
    refine hu.congr fun N ↦ ?_
    push_cast
    ring
  have h0 := theta_rescale ha hb (show 0 < (r:ℝ)+1 by positivity)
  have he (i : ℝ) (hi : 0 < i) :=
    (theta_rescale (by positivity : 0 < 4*a) h4 (show 0 < 4*r+i by positivity)).sub
      (theta_rescale (by positivity : 0 < 3*a) h3 (show 0 < 3*r+i by positivity))
  have hs := (h0.add (he 3 (by norm_num))).add (he 2 (by norm_num))
  unfold lowerMass width
  by_cases hr : r = 0
  · simp only [ite_eq_left hr, add_zero, add_div, sub_div]
    convert hs using 2
    ring
  · simp only [ite_eq_right hr, add_div, sub_div]
    convert hs.add (he 1 (by norm_num)) using 2
    ring

noncomputable def contribution (a : ℝ) (r N : ℕ) : ℝ :=
  let w := (charge a r N : ℝ)
  let A := lowerMass (testSize a N) (10*N) r
  (w*A - w*(w+1)/2*((N:ℝ)+2)) / (N:ℝ)^3

theorem contribution_limit {a : ℝ} (ha : 0 < a) (r : ℕ) :
    Tendsto (contribution a r) atTop (𝓝 (a^2 / 2 * width r ^ 2)) := by
  have hw := charge_ratio ha r
  have hv := layer_ratio ha r
  have hu := tendsto_inv_atTop_zero.comp cast_top
  have h := (hw.mul hv).sub
    (((hw.mul (hw.add hu)).div_const 2).mul (tendsto_const_nhds (x := (1:ℝ)) |>.add
      (hu.const_mul 2)))
  rw [show (a*width r) * (a*width r) - a*width r * (a*width r+0) / 2 *
    (1+2*0) = a^2/2 * width r^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  dsimp [contribution]
  field_simp

theorem overflow {a : ℝ} (ha : 0 < a) {J : ℕ}
    (hJ : 4 < a * ∑ r ∈ range J, width r ^ 2) :
    ∀ᶠ N in atTop, (testSize a N : ℝ)*(2*((N:ℝ)+1)) / (N:ℝ)^3 <
      ∑ r ∈ range J, contribution a r N := by
  have hs := tendsto_finsetSum (range J) (fun r _ ↦ contribution_limit ha r)
  have hu := tendsto_inv_atTop_zero.comp cast_top
  have hb : Tendsto (fun N : ℕ ↦ (testSize a N : ℝ)*(2*((N:ℝ)+1)) / (N:ℝ)^3)
      atTop (𝓝 (2*a)) := by
    have h := (test_ratio ha).mul ((tendsto_const_nhds (x := (1:ℝ)) |>.add hu).const_mul 2)
    rw [show a*(2*(1+0)) = 2*a by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    dsimp
    field_simp
  apply hb.eventually_lt hs
  rw [← mul_sum]
  nlinarith [mul_lt_mul_of_pos_left hJ ha]

end Windows
