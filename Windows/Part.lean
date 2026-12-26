/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Cover

/-! The definition Erdos684.smallPrimePart comes from Formal Conjectures,
Copyright 2026 The Formal Conjectures Authors, Apache-2.0. -/

namespace Erdos684

open Filter Real

/-- The factor of $\binom{n}{k}$ containing the full multiplicity of every prime at most $k$. -/
def smallPrimePart (n k : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE k, p ^ ((n.choose k).factorization p)

end Erdos684

namespace Windows
open Finset

/-- A fixed cutoff for the whole window, including primes above k. -/
def part (K n k : ℕ) := ∏ p ∈ Nat.primesLE K, p ^ ((n.choose k).factorization p)

theorem part_pos (K n k : ℕ) : 0 < part K n k :=
  prod_pos fun _ hp ↦ pow_pos (Nat.mem_primesLE.mp hp).2.pos _

theorem smaller {K k : ℕ} (hk : k ≤ K) (n : ℕ) :
    Erdos684.smallPrimePart n k ≤ part K n k := by
  apply Nat.le_of_dvd (part_pos _ _ _)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primesLE_mono hk)

private theorem carries {n k q : ℕ} (hkn : k ≤ n) (hq : 0 < q)
    (hc : q ≤ k%q + (n-k)%q) : n%q < k%q := by
  have ha := Nat.mod_add_mod_eq (a := k) (b := n-k) (c := q)
  rw [Nat.add_sub_of_le hkn, ite_eq_right (not_lt.mpr hc)] at ha
  have := Nat.mod_lt (n-k) hq
  omega

theorem valuation {K h n k p : ℕ} (hc : Covered K h n)
    (hkn : k ≤ n) (hk : k ≤ K) (hp : p.Prime) (hpK : p ≤ K) :
    (n.choose k).factorization p ≤ Nat.log p (2*h) + ((k+2*h).choose (2*h)).factorization p := by
  let b := Nat.log p n + Nat.log p (k+2*h) + 1
  rw [Nat.factorization_choose hp hkn (show Nat.log p n < b by unfold b; omega),
      Nat.factorization_choose' hp (show Nat.log p (k+2*h) < b by unfold b; omega)]
  let A := Icc 1 (Nat.log p (2*h))
  let B := {i ∈ Ico 1 b | p ^ i ≤ 2*h % p ^ i + k % p ^ i}
  have ha : #A = Nat.log p (2*h) := by simp [A, Nat.card_Icc]
  apply le_trans _ (show #(A ∪ B) ≤ Nat.log p (2*h) + #B from
    (Finset.card_union_le A B).trans (by rw [ha]))
  apply card_le_card
  intro i hi
  obtain ⟨hb, hcarry⟩ := mem_filter.mp hi
  rw [mem_union]
  have hip := (mem_Ico.mp hb).1
  rcases le_or_gt (p^i) (2*h) with hs|hs
  · exact .inl (mem_Icc.mpr ⟨hip, Nat.le_log_of_pow_le hp.one_lt hs⟩)
  · have hc' := carries hkn (pow_pos hp.pos i) hcarry
    right
    refine mem_filter.mpr ⟨hb, ?_⟩
    rw [Nat.mod_eq_of_lt hs]
    have := Nat.mod_le k (p^i)
    rcases hc p hp hpK i hip with hq|hq <;> omega

theorem part_dvd {K h n k : ℕ} (hc : Covered K h n)
    (hkn : k ≤ n) (hk : k ≤ K) :
    part K n k ∣ Nat.lcmUpto (2*h) * (k + 2*h).choose (2*h) := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hep q heq hpq
    exact Nat.coprime_iff_isRelPrime.mp <| Nat.coprime_pow_primes _ _
      (Nat.mem_primesLE.mp hep).2 (Nat.mem_primesLE.mp heq).2 hpq
  · intro p hep
    obtain ⟨hpK,hp⟩ := Nat.mem_primesLE.mp hep
    have hl := (Nat.lcmUpto_pos (2*h)).ne'
    have hb := (Nat.choose_pos (show 2*h ≤ k + 2*h by omega)).ne'
    rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hl hb),
      Nat.factorization_mul hl hb, Finsupp.add_apply, Nat.factorization_lcmUpto _ hp]
    exact valuation hc hkn hk hp hpK

/-- For *every* k in the initial interval, even the K-smooth part is controlled. -/
theorem finite_window {K h E : ℕ} (hh : 0 < h) (hk : K ≤ h^2)
    (he : h ≤ E) (hkE : K ≤ E) :
    ∃ n : ℕ, E ≤ n ∧ n ≤ rowCap K h E ∧
    ∀ k ≤ K, part K n k ∣ Nat.lcmUpto (2*h) * (k + 2*h).choose (2*h) := by
  obtain ⟨n,hn,hu,hc⟩ := covered_row hh hk he
  exact ⟨n,hn,hu, fun _ hj ↦ part_dvd hc (hj.trans (hkE.trans hn)) hj⟩

end Windows
