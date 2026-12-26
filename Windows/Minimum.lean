/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Part

/-!
The catalogue defines a minimum over a set which can be empty for small n.
We give an elementary nonemptiness certificate for n at least 20000.
-/
namespace Erdos684
open Finset

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | k ≤ n ∧ n^2 < smallPrimePart n k}

private theorem truncated {n k d a : ℕ} (hkn : k ≤ n)
    (hd : 0 < d) (ha : 0 < a) (hdiv : d ∣ a * n.choose k)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ k) :
    d ≤ a * smallPrimePart n k := by
  have hb := Nat.choose_pos hkn
  have he (m : ℕ) :
      ∏ p ∈ Nat.primesLE k, p ^ m.factorization p ∣ m := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hep q heq hpq
      exact Nat.coprime_iff_isRelPrime.mp <| Nat.coprime_pow_primes _ _
        (Nat.mem_primesLE.mp hep).2 (Nat.mem_primesLE.mp heq).2 hpq
    · exact fun p _ ↦ Nat.ordProj_dvd m p
  have hsub : d.primeFactors ⊆ Nat.primesLE k := by
    intro p hp
    obtain ⟨hp',hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨hsmall p hp' hpd,hp'⟩
  have hx : d ∣ ∏ p ∈ Nat.primesLE k, p ^ (a * n.choose k).factorization p := by
    have hu := (Nat.factorization_le_iff_dvd hd.ne' (mul_pos ha hb).ne').mpr hdiv
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _
      (fun p ↦ p ^ (a * n.choose k).factorization p) hsub)
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hd.ne']
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ Nat.pow_dvd_pow p (hu p)
  simp only [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, pow_add, prod_mul_distrib] at hx
  have hz : 0 < smallPrimePart n k := Windows.part_pos k n k
  exact Nat.le_of_dvd (mul_pos ha hz) (hx.trans (mul_dvd_mul (he a) dvd_rfl))

private theorem half_product {n : ℕ} (hn : 20000 ≤ n) :
    n/2 * (n/2-1) * (n/2-2) ∣ n.descFactorial 6 := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero]
  let t := n / 2
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have h0 : n = 2*t := by unfold t; omega
    use 8 * (n-1) * (n-3) * (n-5)
    change _ = t * (t-1) * (t-2) * _
    rw [show n-4 = 2*(t-2) by omega, show n-2 = 2*(t-1) by omega, h0]
    ring
  · use 8 * n * (n-2) * (n-4)
    change _ = t * (t-1) * (t-2) * _
    rw [show n-5 = 2*(t-2) by unfold t; omega, show n-3 = 2*(t-1) by unfold t; omega,
      show n-1 = 2*t by unfold t; omega]
    ring

theorem end_column {n : ℕ} (hn : 20000 ≤ n) : n^2 < smallPrimePart n (n-6) := by
  have hd : n/2 * (n/2-1) * (n/2-2) ∣ 720 * n.choose (n-6) := by
    rw [Nat.choose_symm (by omega : 6 ≤ n)]
    have := half_product hn
    rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 6 = 720 by decide] at this
    exact this
  have ha : 0 < n/2 := by omega
  have hb : 0 < n/2-1 := by omega
  have hc : 0 < n/2-2 := by omega
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ n/2 * (n/2-1) * (n/2-2) → p ≤ n-6 := by
    intro p hp h
    rcases hp.dvd_mul.mp h with h' | h'
    · rcases hp.dvd_mul.mp h' with h''|h''
      · have := Nat.le_of_dvd ha h''; omega
      · have := Nat.le_of_dvd hb h''; omega
    · have := Nat.le_of_dvd hc h'; omega
  have hx := truncated (by omega : n-6 ≤ n) (mul_pos (mul_pos ha hb) hc)
    (by decide : 0 < 720) hd hsmall
  have hy : n^2*n ≤ (3*(n/2))*(3*(n/2-1))*(3*(n/2-2)) := by
    rw [sq]
    gcongr <;> omega
  have hz := Nat.mul_lt_mul_of_pos_left (show 27*720 < n by omega) (show 0 < n^2 by positivity)
  nlinarith only [hx, hy, hz]

theorem f_spec {n : ℕ} (hn : 20000 ≤ n) :
    f n ≤ n ∧ n^2 < smallPrimePart n (f n) := by
  have h : {k : ℕ | k ≤ n ∧ n^2 < smallPrimePart n k}.Nonempty :=
    ⟨n-6, Nat.sub_le _ _, end_column hn⟩
  exact Nat.sInf_mem h

end Erdos684
