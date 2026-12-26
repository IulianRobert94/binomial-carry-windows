/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Average
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! Four rational intervals inside each multiplicity level. -/
namespace Windows
open Finset Real Chebyshev

private def gate (x m p : ℕ) := if m*p ≤ x then 1 else 0

private theorem gate_sum {T x m : ℕ} (ht : x ≤ 4*T) (hm : 0 < m) :
    (∑ p ∈ Nat.primesLE (4*T), (gate x m p : ℝ) * log (p : ℝ)) =
    theta ((x : ℝ) / m) := by
  rw [theta_eq_sum_primesLE]
  have he : Nat.primesLE ⌊(x:ℝ) / m⌋₊ = {p ∈ Nat.primesLE (4*T) | m*p ≤ x} := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE,
      Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
    have hi : (p:ℝ) * m ≤ x ↔ m*p ≤ x := by rw [mul_comm]; norm_cast
    have hu := Nat.le_mul_of_pos_left p hm
    rw [hi]
    exact ⟨fun h ↦ ⟨⟨hu.trans (h.1.trans ht),h.2⟩,h.1⟩,fun h ↦ ⟨h.2,h.1.2⟩⟩
  rw [he, sum_filter]
  apply sum_congr rfl
  intro p _
  simp [gate, ite_mul]

private theorem sufficient {T B r p m : ℕ} (hp : 0 < p) (hm : r+2 ≤ m)
    (hu : m*p ≤ 4*T) (hl : 3*T+B < (m-r)*p) : r < lanes T B p := by
  have ha := (Nat.div_lt_iff_lt_mul hp).mpr hl
  have hb := (Nat.le_div_iff_mul_le hp).mpr hu
  unfold lanes
  omega

private theorem low {T B r p : ℕ} (hp : 0 < p) (hs : B ≤ T) (hg : (r+1)*p ≤ T-B) :
    r < lanes T B p := by
  have ha := Nat.mul_div_le (3*T+B) p
  have hu : (r+1+(3*T+B)/p)*p ≤ 4*T := by rw [add_mul, mul_comm ((3*T+B)/p)]; omega
  have hv : (r+2)*p ≤ 4*T := by
    have : p ≤ (r+1)*p := Nat.le_mul_of_pos_left p (by omega)
    rw [show r+2 = r+1+1 by omega, add_mul,one_mul]; omega
  have h1 := (Nat.le_div_iff_mul_le hp).mpr hu
  have h2 := (Nat.le_div_iff_mul_le hp).mpr hv
  unfold lanes
  omega

private theorem pointwise {T B : ℕ} (hs : B ≤ T) (r : ℕ) {p : ℕ} (hp : 0 < p) :
    gate (T-B) (r+1) p + gate (4*T) (4*r+3) p + gate (4*T) (4*r+2) p +
      (if r = 0 then 0 else gate (4*T) (4*r+1) p) ≤
    (if r < lanes T B p then 1 else 0) +
      gate (3*T+B) (3*r+3) p + gate (3*T+B) (3*r+2) p +
      (if r = 0 then 0 else gate (3*T+B) (3*r+1) p) := by
  have h0 := low (r := r) hp hs
  have h1 (hr : r ≠ 0) := sufficient (r := r) (T := T) (B := B) (m := 4*r+1)
    hp (by omega)
  have h2 := sufficient (r := r) (T := T) (B := B) (m := 4*r+2) hp (by omega)
  have h3 := sufficient (r := r) (T := T) (B := B) (m := 4*r+3) hp (by omega)
  rw [show 4*r+1-r = 3*r+1 by omega] at h1
  rw [show 4*r+2-r = 3*r+2 by omega] at h2
  rw [show 4*r+3-r = 3*r+3 by omega] at h3
  simp only [gate, add_mul, mul_assoc, one_mul] at h0 h1 h2 h3 ⊢
  split_ifs <;> omega

noncomputable def lowerMass (T B r : ℕ) :=
  theta (↑(T-B) / (r+1 : ℝ)) +
  (theta (↑(4*T) / (4*r+3 : ℝ)) - theta (↑(3*T+B) / (3*r+3 : ℝ))) +
  (theta (↑(4*T) / (4*r+2 : ℝ)) - theta (↑(3*T+B) / (3*r+2 : ℝ))) +
  (if r = 0 then 0 else
    theta (↑(4*T) / (4*r+1 : ℝ)) - theta (↑(3*T+B) / (3*r+1 : ℝ)))

theorem lowerMass_le {T B : ℕ} (hs : B ≤ T) (r : ℕ) :
    lowerMass T B r ≤ mass (layer T B r) := by
  have hh := sum_le_sum (s := Nat.primesLE (4*T)) (fun p hp ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (pointwise hs r (Nat.mem_primesLE.mp hp).2.pos)) (Real.log_natCast_nonneg p))
  have g0 := gate_sum (m := r+1) (show T-B ≤ 4*T by omega) (by omega)
  have g1 := gate_sum (m := 4*r+1) (T := T) le_rfl (by omega)
  have g2 := gate_sum (m := 4*r+2) (T := T) le_rfl (by omega)
  have g3 := gate_sum (m := 4*r+3) (T := T) le_rfl (by omega)
  have h1 := gate_sum (m := 3*r+1) (show 3*T+B ≤ 4*T by omega) (by omega)
  have h2 := gate_sum (m := 3*r+2) (show 3*T+B ≤ 4*T by omega) (by omega)
  have h3 := gate_sum (m := 3*r+3) (show 3*T+B ≤ 4*T by omega) (by omega)
  unfold lowerMass mass layer
  rw [sum_filter]
  by_cases hr : r = 0
  · simp only [ite_eq_left hr, Nat.cast_add, Nat.cast_zero, add_zero, add_mul, sum_add_distrib,
      g0, g2, g3, h2, h3, apply_ite Nat.cast, Nat.cast_one, ite_mul, one_mul, zero_mul] at hh
    rw [ite_eq_left hr]
    push_cast at hh ⊢
    linarith
  · simp only [ite_eq_right hr, Nat.cast_add, add_mul, sum_add_distrib,
      g0, g1, g2, g3, h1, h2, h3, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero,
      ite_mul, one_mul, zero_mul] at hh
    rw [ite_eq_right hr]
    push_cast at hh ⊢
    linarith

end Windows
