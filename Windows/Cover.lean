/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Colour
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization

/-! A finite construction controlling a whole initial segment of the row. -/
open Finset

namespace Windows

def Covered (K h n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ K → ∀ e : ℕ, 1 ≤ e →
    K ≤ n % (p^e) ∨ p^e ≤ n % (p^e) + 2*h

private theorem small_prime {K h n p x y : ℕ} (hh : 0 < h) (hk : K ≤ h^2)
    (hp : p.Prime) (hp' : p ≤ 2*h) (hy : y = x + h + n)
    (hx : (Nat.lcmUpto (2*h))^4 ∣ x) (hyy : (Nat.lcmUpto (2*h))^4 ∣ y) (e : ℕ) :
    K ≤ n % (p^e) ∨ p^e ≤ n % (p^e) + 2*h := by
  let l := Nat.log p (2*h)
  have hl : 1 ≤ l := Nat.le_log_of_pow_le hp.one_lt (by simpa)
  have ht : 2*h < (p^l)^2 := by
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self hp.one_lt (2*h)).trans_le
      (Nat.pow_le_pow_right hp.pos (show l.succ ≤ l*2 by omega))
  have hs : K+2*h ≤ p^(l*4) := by
    rw [pow_mul, show 4 = 2*2 by decide, pow_mul]
    exact le_trans (show K+2*h ≤ (2*h)^2 by nlinarith) (Nat.pow_le_pow_left ht.le _)
  have hd : p^(l*4) ∣ (Nat.lcmUpto (2*h))^4 := by
    rw [pow_mul]
    apply pow_dvd_pow_of_dvd
    have ha := Nat.ordProj_dvd (Nat.lcmUpto (2*h)) p
    rw [Nat.factorization_lcmUpto _ hp] at ha
    exact ha
  have hc (i : ℕ) (hi : i ≤ l*4) : p^i ≤ n % p^i + 2*h := by
    have hdiv := (Nat.pow_dvd_pow p hi).trans hd
    apply low_close hy <;>
      rw [Nat.mod_eq_zero_of_dvd (hdiv.trans hx), Nat.mod_eq_zero_of_dvd (hdiv.trans hyy)] <;>
      omega
  rcases le_total e (l*4) with he|he
  · exact .inr (hc _ he)
  · have hm := Nat.mod_le (n % p^e) (p^(l*4))
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p he)] at hm
    have := hc (l*4) le_rfl
    exact .inl (by omega)

def code (K h x : ℕ) (hh : 0 < h) (p : ↥(Nat.primesLE K)) : Fin (colourCount K h) :=
  if hp : 2*h < p.val then
    ⟨colour K h p x, colour_lt hh (by omega) (Nat.mem_primesLE.mp p.2).1 x⟩
  else ⟨0, by unfold colourCount; positivity⟩

def rowCap (K h E : ℕ) :=
  (colourCount K h) ^ (Nat.primeCounting K) * (2 * E * (Nat.lcmUpto (2*h))^4)

theorem covered_row {K h E : ℕ} (hh : 0 < h) (hk : K ≤ h^2) (he : h ≤ E) :
    ∃ n : ℕ, E ≤ n ∧ n ≤ rowCap K h E ∧ Covered K h n := by
  let Z := 2 * E * (Nat.lcmUpto (2*h))^4
  let C := (colourCount K h) ^ (Nat.primeCounting K)
  have hZ : 2 * E ≤ Z := Nat.le_mul_of_pos_right _ (pow_pos (Nat.lcmUpto_pos _) _)
  let f := fun i : Fin (C+1) ↦ code K h (i.val * Z) hh
  have hcard : Fintype.card (↥(Nat.primesLE K) → Fin (colourCount K h)) <
      Fintype.card (Fin (C+1)) := by
    simp [Nat.primesLE_card_eq_primeCounting, C]
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨a,b,hab,hcode⟩ : ∃ a b : Fin (C+1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i,j,hlt,heq⟩
    · exact ⟨j,i,hgt,heq.symm⟩
  let x := a.val * Z
  let y := b.val * Z
  have hxy : x + Z ≤ y := by simpa [x,y, Nat.succ_mul] using Nat.mul_le_mul_right Z hab
  let n := y - (x+h)
  have hy : y = x + h + n := by unfold n; omega
  refine ⟨n, by omega, ?_, ?_⟩
  · exact le_trans (show n ≤ y by exact Nat.sub_le _ _)
      (Nat.mul_le_mul_right Z (show b.val ≤ C by omega))
  · intro p hp hpK e hpos
    rcases le_or_gt p (2*h) with hs|hs
    · exact small_prime hh hk hp hs hy
        (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) e
    · have hcol := congrArg Fin.val (congrFun hcode
        (⟨p, Nat.mem_primesLE.mpr ⟨hpK,hp⟩⟩ : ↥(Nat.primesLE K)))
      simp only [f, code, dite_eq_left hs] at hcol
      exact large_prime hh hs hk hy hcol e hpos

end Windows
