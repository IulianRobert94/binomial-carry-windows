/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Lanes

namespace Windows
open Finset Real

def layer (T B r : ℕ) := {p ∈ Nat.primesLE (4*T) | r < lanes T B p}

theorem layer_prime {T B r : ℕ} (p : ℕ) (hp : p ∈ layer T B r) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

private theorem column {n k : ℕ} (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hk : k ≤ n) : (∑ p ∈ S, if hit n k p then log (p : ℝ) else 0) ≤
    log (Erdos684.smallPrimePart n k : ℝ) := by
  rw [← sum_filter]
  unfold Erdos684.smallPrimePart
  rw [Nat.cast_prod, Real.log_prod (fun p hp ↦ by
    exact_mod_cast pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ ↦ log (↑(p ^ ((n.choose k).factorization p)) : ℝ))
    (s := {p ∈ S | hit n k p}) (t := k.primesLE) ?_
    (fun p _ _ ↦ Real.log_natCast_nonneg _))
  · apply sum_le_sum
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    rw [Nat.cast_pow, Real.log_pow]
    apply le_mul_of_one_le_left (Real.log_natCast_nonneg p)
    exact_mod_cast hit_factor (hs p h1) hk h2
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨h2.1, hs p h1⟩

private theorem sum_lanes (T B n J : ℕ) :
    (∑ r ∈ range J, ∑ p ∈ layer T B r, (min B (deficit n p) : ℕ) * log (p : ℝ)) ≤
      ∑ k ∈ Ico (3*T) (4*T), ∑ p ∈ Nat.primesLE (4*T),
        if hit n k p then log (p : ℝ) else 0 := by
  simp only [layer, sum_filter]
  rw [sum_comm, sum_comm (s := Ico (3*T) (4*T))]
  apply sum_le_sum
  intro p hp
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  have hc : #{r ∈ range J | r < lanes T B p} ≤ lanes T B p :=
    calc
      _ ≤ #(range (lanes T B p)) := card_le_card fun _ h ↦ mem_range.mpr (mem_filter.mp h).2
      _ = _ := card_range _
  exact_mod_cast (Nat.mul_le_mul_right (min B (deficit n p)) hc).trans
    (hit_count T B n (Nat.mem_primesLE.mp hp).2.pos)

theorem quarter_budget {n T B : ℕ} (ht : 4*T ≤ n)
    (hbad : ∀ k ∈ Ico (3*T) (4*T), Erdos684.smallPrimePart n k ≤ n^2) (J : ℕ) :
    (∑ r ∈ range J, ∑ p ∈ layer T B r, (min B (deficit n p) : ℕ) * log (p : ℝ)) ≤
      T * (2 * log (n : ℝ)) := by
  apply (sum_lanes T B n J).trans
  refine le_trans (b := ∑ _ ∈ Ico (3*T) (4*T), 2 * log (n : ℝ)) (sum_le_sum ?_) ?_
  · intro k hk
    have := (mem_Ico.mp hk).2
    have hp : 0 < Erdos684.smallPrimePart n k := part_pos k n k
    apply (column _ (fun _ h ↦ (Nat.mem_primesLE.mp h).2) (show k ≤ n by omega)).trans
    have hl := Real.log_le_log (by exact_mod_cast hp : 0 < (Erdos684.smallPrimePart n k : ℝ))
      (by exact_mod_cast hbad k hk : (Erdos684.smallPrimePart n k : ℝ) ≤ (n:ℝ)^2)
    simpa [log_pow] using hl
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 4*T-3*T = T by omega]

end Windows
