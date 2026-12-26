/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Part

/-!
Logarithmic bounds for the size of the constructed row and the common
upper bound on the K-smooth divisors. No asymptotics enter this file.
-/
namespace Windows
open Finset Real

theorem log_lcm_le (h : ℕ) :
    log (Nat.lcmUpto (2*h) : ℝ) ≤ 16 * (h : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  refine (Chebyshev.psi_le_const_mul_self (by positivity)).trans ?_
  push_cast
  have ha : log 4 ≤ 4 := Real.log_le_self (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

theorem log_cap {K h E : ℕ} (hE : 0 < E) :
    log (rowCap K h E : ℝ) ≤
      K.primeCounting * log (colourCount K h : ℝ) + 2 + log (E : ℝ) + 64*(h : ℝ) := by
  have hh : 0 < (Nat.lcmUpto (2*h) : ℝ) := mod_cast Nat.lcmUpto_pos _
  have hc : 0 < (colourCount K h : ℝ) := by unfold colourCount; positivity
  unfold rowCap
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  norm_num
  linarith [log_lcm_le h, Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num)]

private theorem log_choose {k K h : ℕ} (hh : 0 < h) (hk : k ≤ K) :
    log ((k+2*h).choose (2*h) : ℝ) ≤
      2 * h * (1 + log (colourCount K h : ℝ)) := by
  have hb : (0:ℝ) < (↑((k+2*h).choose (2*h)) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hc : (0:ℝ) < colourCount K h := by unfold colourCount; positivity
  have he : (↑((k+2*h).choose (2*h)) : ℝ) ≤
      (exp 1 * colourCount K h) ^ (2*h) := by
    calc
      _ ≤ ∑ i ∈ range (2*h+1), (↑((k+2*h).choose i) : ℝ) :=
        single_le_sum (f := fun i ↦ (↑((k+2*h).choose i) : ℝ))
          (fun _ _ ↦ by positivity) (mem_range.mpr (by omega))
      _ ≤ _ := Real.sum_choose_le_exp_pow (show 2*h ≤ k+2*h by omega)
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (↑(2*h) : ℝ)), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        norm_cast
        have hK := Nat.lt_mul_div_succ K hh
        have h1 : h ≤ h * (K / h + 1) := Nat.le_mul_of_pos_right _ (by positivity)
        unfold colourCount
        nlinarith
  refine (Real.log_le_log hb he).trans ?_
  rw [log_pow, log_mul (exp_pos _).ne' hc.ne', log_exp]
  push_cast
  exact le_rfl

theorem log_part {K h n k : ℕ} (hh : 0 < h) (hk : k ≤ K)
    (hd : part K n k ∣ Nat.lcmUpto (2*h) * (k + 2*h).choose (2*h)) :
    log (part K n k : ℝ) ≤ (h : ℝ) * (18 + 2 * log (colourCount K h : ℝ)) := by
  have hl := Nat.lcmUpto_pos (2*h)
  have hb := Nat.choose_pos (show 2*h ≤ k + 2*h by omega)
  have hp := part_pos K n k
  refine (Real.log_le_log (by exact_mod_cast hp)
    (show (part K n k : ℝ) ≤ ↑(Nat.lcmUpto (2*h) * (k+2*h).choose (2*h)) by
      exact_mod_cast Nat.le_of_dvd (mul_pos hl hb) hd)).trans ?_
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  linarith [log_lcm_le h, log_choose hh hk]

end Windows
