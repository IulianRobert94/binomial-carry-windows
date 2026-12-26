/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Budget
import Mathlib.Data.Nat.Prime.Infinite

/-! The definition Erdos457.q comes from Formal Conjectures,
Copyright 2025 The Formal Conjectures Authors, Apache-2.0. -/

/-- Compatibility with the auxiliary lemma used by Formal Conjectures. -/
theorem Nat.exists_prime_not_dvd {n : ℕ} (hn : n ≠ 0) : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨p,hpr,fun h => (Nat.not_lt.mpr (Nat.le_of_dvd (by omega) h)) hp⟩

namespace Erdos457

noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

end Erdos457

namespace Windows
open Finset Real

/-- All prime powers at most K, including those with very small base,
divide individual members of one short interval after n. -/
theorem Covered.interval {K h n p e : ℕ} (hc : Covered K h n)
    (hp : p.Prime) (he : 1 ≤ e) (hK : p^e ≤ K) :
    ∃ i ∈ Icc 1 (2*h), p^e ∣ n+i := by
  have hpk : p ≤ K := le_trans (by simpa using Nat.pow_le_pow_right hp.pos he) hK
  have hlo := Nat.mod_lt n (pow_pos hp.pos e)
  have ha := (hc p hp hpk e he).resolve_left (not_le.mpr (hlo.trans_le hK))
  refine ⟨p^e - n % (p^e), mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  have heq : n + (p^e - n % (p^e)) ≡ p^e [MOD p^e] := by
    have := (Nat.mod_modEq n (p^e)).symm.add_right (p^e - n % (p^e))
    rwa [Nat.add_sub_of_le hlo.le] at this
  exact heq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

theorem Covered.q_gt {K h n : ℕ} {y : ℝ} (hc : Covered K h n)
    (hy : (2:ℝ)*h ≤ y) : K < Erdos457.q n y := by
  by_contra! hbad
  obtain ⟨hp, hnot⟩ : (Erdos457.q n y).Prime ∧
      ¬Erdos457.q n y ∣ ∏ i ∈ Finset.Icc 1 ⌊y⌋₊, (n + i) :=
    Nat.find_spec (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊y⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))
  obtain ⟨i,hi,hdiv⟩ := hc.interval hp (show 1 ≤ 1 by decide) (by simpa only [pow_one] using hbad)
  rw [pow_one] at hdiv
  have hfloor : 2*h ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; exact hy)
  have hmem : i ∈ Icc 1 ⌊y⌋₊ := Icc_subset_Icc le_rfl hfloor hi
  exact hnot (hdiv.trans (dvd_prod_of_mem (fun j ↦ n+j) hmem))

/-- Moving the top of a row back by r costs r columns and widens the
allowed residue interval by r. -/
theorem Covered.shift {K h n r b : ℕ} (hc : Covered K h n) (hr : r ≤ n)
    (hb : 2*h + r ≤ 2*b) : Covered (K-r) b (n-r) := by
  intro p hp hpk e he
  have hn : n % (p^e) ≤ (n-r) % (p^e) + r := by
    calc
      _ = ((n-r) % (p^e) + r % (p^e)) % (p^e) := by
        rw [← Nat.add_mod, Nat.sub_add_cancel hr]
      _ ≤ _ := (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mod_le _ _) _)
  have := hp.pos
  rcases hc p hp (by omega) e he with a|a
  · exact .inl (by omega)
  · exact .inr (by omega)

theorem shifted_divisor {K h n r b k : ℕ} (hc : Covered K h n) (hn : K ≤ n)
    (hb : 2*h + r ≤ 2*b) (hk : k + r ≤ K) :
    part (K-r) (n-r) k ∣ Nat.lcmUpto (2*b) * (k+2*b).choose (2*b) :=
  part_dvd (hc.shift (by omega) hb) (by omega) (by omega)

end Windows
