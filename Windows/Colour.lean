/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
For a prime p > 2h we record a cell of width h in the low digit.
For the next digit we record its half and one residue class. Distinct
digits of the same colour then differ by enough to miss the whole
interval of potential carries, even when reduced modulo p².
-/
namespace Windows

def colourCount (K h : ℕ) := 20 * (K / h + 1)

def stepSize (K p : ℕ) := K / p + 3

def upperDigit (p x : ℕ) := x / p % p

def colour (K h p x : ℕ) : ℕ :=
  2 * (stepSize K p * (x % p / h) + upperDigit p x % stepSize K p) +
    (2 * upperDigit p x) / p

private theorem close_digits {x y h : ℕ} (hh : 0 < h) (he : x / h = y / h) :
    x < y + h ∧ y < x + h := by
  have a := Nat.lt_mul_div_succ x hh
  have b := Nat.lt_mul_div_succ y hh
  rw [Nat.mul_add, he, mul_one] at a
  rw [Nat.mul_add, ← he, mul_one] at b
  have := Nat.mul_div_le x h
  have := Nat.mul_div_le y h
  omega

private theorem upper_lt {p : ℕ} (hp : 0 < p) (x : ℕ) : upperDigit p x < p :=
  Nat.mod_lt _ hp

private theorem half_lt {p : ℕ} (hp : 0 < p) (x : ℕ) :
    2 * upperDigit p x / p < 2 := by
  rw [Nat.div_lt_iff_lt_mul hp]
  exact Nat.mul_lt_mul_of_pos_left (upper_lt hp x) (by decide)

theorem colour_lt {K h p : ℕ} (hh : 0 < h) (hhp : h < p) (hpK : p ≤ K) (x : ℕ) :
    colour K h p x < colourCount K h := by
  have hp : 0 < p := hh.trans hhp
  have hstep : stepSize K p * p ≤ 4*K := by
    unfold stepSize
    rw [add_mul, mul_comm (K / p)]
    have := Nat.mul_div_le K p
    omega
  have hsize : stepSize K p ≤ 4 * (K / h + 1) := by
    have hdiv : K / p ≤ K / h := Nat.div_le_div_left hhp.le hh
    unfold stepSize
    exact le_trans (Nat.add_le_add_right hdiv 3) (by nlinarith [Nat.zero_le (K / h)])
  have hm : stepSize K p * (x % p / h) ≤ 4 * (K / h + 1) := by
    apply le_of_mul_le_mul_left _ hh
    calc
      _ = stepSize K p * (h * (x % p / h)) := by ring
      _ ≤ stepSize K p * p := Nat.mul_le_mul_left _
        ((Nat.mul_div_le _ _).trans (Nat.mod_lt x hp).le)
      _ ≤ 4*K := hstep
      _ ≤ _ := by
        have hK := Nat.lt_mul_div_succ K hh
        nlinarith
  have hr := Nat.mod_lt (upperDigit p x) (show 0 < stepSize K p from Nat.succ_pos _)
  have := half_lt hp x
  unfold colour colourCount
  omega

private theorem unpack {d a b u v : ℕ} (hu : u < d) (hv : v < d)
    (he : d*a+u = d*b+v) : a = b ∧ u = v := by
  have h : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have h' := Nat.mul_le_mul_left d h
      rw [Nat.mul_succ] at h'
      omega
    · exact h
    · have h' := Nat.mul_le_mul_left d h
      rw [Nat.mul_succ] at h'
      omega
  exact ⟨h, by rw [h] at he; omega⟩

theorem colour_eq {K h p x y : ℕ} (hp : 0 < p) (he : colour K h p x = colour K h p y) :
    (x % p / h = y % p / h) ∧
    upperDigit p x ≡ upperDigit p y [MOD stepSize K p] ∧
    (2 * upperDigit p x) / p = (2 * upperDigit p y) / p := by
  have hs : 0 < stepSize K p := Nat.succ_pos _
  obtain ⟨hab,hc⟩ := unpack (half_lt hp x) (half_lt hp y) he
  obtain ⟨ha,hb⟩ := unpack (Nat.mod_lt _ hs) (Nat.mod_lt _ hs) hab
  exact ⟨ha,hb,hc⟩

private theorem rem_congr {n h x y : ℕ} (hy : y = x + h + n) (q : ℕ) :
    x % q + h + n % q ≡ y % q [MOD q] := by
  rw [hy]
  exact (((Nat.mod_modEq x q).add_right h).add (Nat.mod_modEq n q)).trans
    (Nat.mod_modEq _ _).symm

theorem low_close {n h x y : ℕ} (hy : y = x + h + n) (q : ℕ)
    (hxy : x % q < y % q + h) (hyx : y % q < x % q + h) : q ≤ n % q + 2*h := by
  by_contra! hbad
  have := (rem_congr hy q).eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)
  omega

private theorem separated {a b d : ℕ} (h : a ≡ b [MOD d]) (hab : a < b) :
    a + d ≤ b := by
  by_contra! ha
  have := h.eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)
  omega

private theorem far_digit {K h p x y : ℕ} (hh : 0 < h) (hhp : 2*h < p)
    (he : colour K h p x = colour K h p y) (hlt : upperDigit p x < upperDigit p y) :
    x % p^2 + h + K ≤ y % p^2 ∧
    y % p^2 + h + K ≤ x % p^2 + p^2 := by
  have hp : 0 < p := by omega
  obtain ⟨ha,hb,hc⟩ := colour_eq hp he
  obtain ⟨hu,hv⟩ := close_digits hh ha
  have sep := Nat.mul_le_mul_left p (separated hb hlt)
  unfold stepSize at sep
  rw [mul_add, mul_add] at sep
  have small := Nat.lt_mul_div_succ K hp
  rw [mul_add, mul_one] at small
  have half := (close_digits hp hc).2
  have wrap : upperDigit p y + (K / p + 3) ≤ upperDigit p x + p := by
    have := separated hb hlt
    unfold stepSize at this
    omega
  have large := Nat.mul_le_mul_left p wrap
  rw [mul_add, mul_add, mul_add] at large
  rw [sq, Nat.mod_mul, Nat.mod_mul (x := y)]
  change x % p + p * upperDigit p x + h + K ≤ y % p + p * upperDigit p y ∧
    y % p + p * upperDigit p y + h + K ≤ x % p + p * upperDigit p x + p*p
  omega

theorem square_bound {n K h p x y : ℕ} (hh : 0 < h) (hhp : 2*h < p)
    (hk : K + 2*h ≤ p^2) (hy : y = x + h + n)
    (he : colour K h p x = colour K h p y) : K ≤ n % p^2 := by
  by_contra! hbad
  have hn : 0 ≤ n % p^2 := Nat.zero_le _
  have hK : 0 ≤ K := Nat.zero_le _
  rcases lt_trichotomy (upperDigit p x) (upperDigit p y) with hd|hd|hd
  · obtain ⟨a,b⟩ := far_digit hh hhp he hd
    have := (rem_congr hy (p^2)).eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)
    omega
  · obtain ⟨a,b⟩ := close_digits hh (colour_eq (by omega) he).1
    have e : x % p^2 < y % p^2 + h ∧ y % p^2 < x % p^2 + h := by
      unfold upperDigit at hd
      rw [sq, Nat.mod_mul, Nat.mod_mul (x := y), hd]
      omega
    have := low_close hy _ e.1 e.2
    omega
  · obtain ⟨a,b⟩ := far_digit hh hhp he.symm hd
    have := (rem_congr hy (p^2)).eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)
    omega

theorem large_prime {n K h p x y : ℕ} (hh : 0 < h) (hp : 2*h < p)
    (hk : K ≤ h^2) (hy : y = x + h + n)
    (he : colour K h p x = colour K h p y) (e : ℕ) (hepos : 1 ≤ e) :
    K ≤ n % (p^e) ∨ p^e ≤ n % (p^e) + 2*h := by
  rcases eq_or_lt_of_le hepos with ha|ha
  · subst e
    rw [pow_one]
    obtain ⟨a,b⟩ := close_digits hh (colour_eq (by omega) he).1
    exact .inr (low_close hy p a b)
  · have hs : K + 2*h ≤ p^2 := by nlinarith
    have ht := square_bound hh hp hs hy he
    have hm := Nat.mod_le (n % p^e) (p^2)
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p ha)] at hm
    exact .inl (ht.trans hm)

end Windows
