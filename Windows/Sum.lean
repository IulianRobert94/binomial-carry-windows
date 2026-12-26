/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Rescale

/-! An exact certificate for the sum of squared widths. -/
namespace Windows
open Finset

noncomputable def tailWeight (r : ℕ) : ℝ := 1 / (r:ℝ) - 1 / (27*(r:ℝ)^3)

set_option maxHeartbeats 1400000 in
theorem width_square {r : ℕ} (hr : 0 < r) :
    tailWeight r - tailWeight (r+1) ≤ width r ^ 2 := by
  unfold tailWeight width
  rw [ite_eq_right hr.ne',Nat.cast_succ,← sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem weighted_total {J : ℕ} (hJ : 4 ≤ J) :
    (∑ r ∈ range 4, width r ^ 2) + tailWeight 4 - tailWeight J ≤
      ∑ r ∈ range J, width r ^ 2 := by
  induction J, hJ using Nat.le_induction with
  | base => linarith
  | succ J hJ ih =>
    rw [sum_range_succ _ J]
    linarith [width_square (by omega : 0 < J)]

private theorem cert_aux {J : ℕ} (hj : 4 ≤ J)
    (hh : 4 < (739/800 : ℝ) *
      ((∑ r ∈ range 4, width r ^ 2) + tailWeight 4 - tailWeight J)) :
    4 < (739/800 : ℝ) * ∑ r ∈ range J, width r ^ 2 :=
  hh.trans_le (mul_le_mul_of_nonneg_left (weighted_total hj) (by norm_num : (0:ℝ) ≤ 739/800))

theorem width_certificate {J : ℕ} (hj : 1000000 ≤ J) :
    4 < (739/800 : ℝ) * ∑ r ∈ range J, width r ^ 2 := by
  apply cert_aux (by omega)
  have he : tailWeight J ≤ 1 / 1000000 := by
    refine (sub_le_self _ (by positivity : 0 ≤ 1 / (27*(J:ℝ)^3))).trans ?_
    have he : (1000000:ℝ) ≤ J := by exact_mod_cast hj
    gcongr
  have hn : (4:ℝ) < 739/800 *
      ((∑ r ∈ range 4, width r ^ 2) + tailWeight 4 - 1/1000000) := by
    norm_num [Finset.sum_range_succ, width, tailWeight]
  linarith

end Windows
