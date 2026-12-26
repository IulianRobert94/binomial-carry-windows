/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Minimum

/-! A capacity inequality for the first multiples of a set of primes. -/
namespace Windows
open Finset Real

def deficit (n p : ℕ) := p - 1 - n % p

noncomputable def mass (S : Finset ℕ) := ∑ p ∈ S, log (p : ℝ)

private theorem next_dvd (n : ℕ) {p : ℕ} (hp : 0 < p) :
    p ∣ n + (deficit n p + 1) := by
  have := Nat.mod_lt n hp
  have h := (Nat.mod_modEq n p).symm.add_right (deficit n p + 1)
  rw [show n % p + (deficit n p + 1) = p by unfold deficit; omega] at h
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

theorem early_mass {n w : ℕ} {S : Finset ℕ} {L : ℝ}
    (hs : ∀ p ∈ S, p.Prime) (hl : ∀ i ∈ Icc 1 (w+1), log (↑(n+i) : ℝ) ≤ L) :
    mass {p ∈ S | deficit n p ≤ w} ≤ (w+1:ℝ) * L := by
  let A := {p ∈ S | deficit n p ≤ w}
  have ha (p : ℕ) (hp : p ∈ A) := hs p (mem_filter.mp hp).1
  let I := Icc 1 (w+1)
  have he (i : ℕ) (hi : i ∈ I) : 0 < n+i := by have := (mem_Icc.mp hi).1; omega
  have hd : (∏ p ∈ A, p) ∣ ∏ i ∈ I, (n + i) := by
    refine prod_primes_dvd _ (fun p hp => (ha p hp).prime) ?_
    intro p hp
    have hm : deficit n p + 1 ∈ I := mem_Icc.mpr
      ⟨Nat.succ_pos _,Nat.succ_le_succ (mem_filter.mp hp).2⟩
    exact (next_dvd n (ha p hp).pos).trans (dvd_prod_of_mem (fun i ↦ n+i) hm)
  have hn := Nat.le_of_dvd (prod_pos he) hd
  have hlog := Real.log_le_log (by exact_mod_cast prod_pos (fun p hp => (ha p hp).pos) :
    (0:ℝ) < ↑(∏ p ∈ A, p)) (by exact_mod_cast hn :
      (↑(∏ p ∈ A, p) : ℝ) ≤ ↑(∏ i ∈ I, (n+i)))
  rw [Nat.cast_prod, Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast (ha p hp).ne_zero), Real.log_prod (fun i hi => by
        exact_mod_cast (he i hi).ne')] at hlog
  refine hlog.trans ((sum_le_sum hl).trans ?_)
  simp [Nat.card_Icc]

/-- At most j units of log-capacity can be spent in the first j places.
Summing the savings for all j up to w gives the triangular term. -/
theorem capacity {n B : ℕ} {S : Finset ℕ} {L : ℝ}
    (hs : ∀ p ∈ S, p.Prime) (hl : ∀ i ∈ Icc 1 B, log (↑(n+i) : ℝ) ≤ L)
    {w : ℕ} (hw : w ≤ B) :
    (w:ℝ) * mass S - w * ((w:ℝ)+1) / 2 * L ≤
      ∑ p ∈ S, (min B (deficit n p) : ℕ) * log (p : ℝ) := by
  suffices hh : (w:ℝ) * mass S - w * ((w:ℝ)+1) / 2 * L ≤
      ∑ p ∈ S, (min w (deficit n p) : ℕ) * log (p : ℝ) by
    apply hh.trans
    exact sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast min_le_min_right _ hw) (Real.log_natCast_nonneg _)
  induction w with
  | zero => simp
  | succ w ih =>
    have he := early_mass hs (fun i hi ↦ hl i (Icc_subset_Icc le_rfl hw hi))
    have hi := ih (by omega)
    have hsum : ∑ p ∈ S, (min (w+1) (deficit n p) : ℕ) * log (p : ℝ) =
        (∑ p ∈ S, (min w (deficit n p) : ℕ) * log (p : ℝ)) +
        mass S - mass {p ∈ S | deficit n p ≤ w} := by
      unfold mass
      rw [sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      by_cases h : deficit n p ≤ w
      · rw [ite_eq_left h, min_eq_right (by omega : deficit n p ≤ w+1), min_eq_right h]
        ring
      · rw [ite_eq_right h, min_eq_left (by omega : w+1 ≤ deficit n p),
          min_eq_left (by omega : w ≤ deficit n p)]
        push_cast
        ring
    rw [hsum, Nat.cast_succ]
    linarith

end Windows
