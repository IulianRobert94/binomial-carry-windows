/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted as a research and verification tool.
-/
import Windows.Capacity

/-! Count final digits in the upper quarter of the test interval. -/
namespace Windows
open Finset Real

def lanes (T B p : ℕ) := 4*T/p - max 1 ((3*T+B)/p)

def hit (n k p : ℕ) : Prop := p ≤ k ∧ n % p < k % p

instance (n k p : ℕ) : Decidable (hit n k p) := by unfold hit; infer_instance

private theorem slot {T B m j n p : ℕ} (hp : 0 < p)
    (hm : m ∈ Ioc (max 1 ((3*T+B)/p)) (4*T/p))
    (hj : j ∈ Icc 1 (min B (deficit n p))) :
    m*p-j ∈ Ico (3*T) (4*T) ∧ hit n (m*p-j) p ∧ (m*p-j) % p = p-j := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  have ha := (Nat.div_lt_iff_lt_mul hp).mp (show (3*T+B)/p < m by omega)
  have hb := (Nat.le_div_iff_mul_le hp).mp hu
  have hd : 2*p ≤ m*p := Nat.mul_le_mul_right _ (by omega)
  unfold deficit at hj2
  have hmod : (m*p-j) % p = p-j := by
    have hc : m*p-j ≡ p-j [MOD p] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl j)
      rw [Nat.sub_add_cancel (by omega : j ≤ m*p), Nat.sub_add_cancel (by omega : j ≤ p)]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
    rw [hc, Nat.mod_eq_of_lt (by omega : p-j < p)]
  exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,⟨by omega,by omega⟩,hmod⟩

theorem hit_count (T B n : ℕ) {p : ℕ} (hp : 0 < p) :
    lanes T B p * min B (deficit n p) ≤ #{k ∈ Ico (3*T) (4*T) | hit n k p} := by
  let S := Ioc (max 1 ((3*T+B)/p)) (4*T/p)
  let A := Icc 1 (min B (deficit n p))
  rw [show lanes T B p * min B (deficit n p) = #(S ×ˢ A) by
    simp [S,A,card_product,Nat.card_Ioc,Nat.card_Icc,lanes]]
  apply card_le_card_of_injOn (fun a ↦ a.1 * p - a.2)
  · intro a ha
    obtain ⟨hm,hj⟩ := mem_product.mp ha
    exact mem_filter.mpr ⟨(slot hp hm hj).1,(slot hp hm hj).2.1⟩
  · rintro ⟨m,j⟩ h₁ ⟨s,i⟩ h₂ h
    obtain ⟨hm,hj⟩ := mem_product.mp h₁
    obtain ⟨hs,hi⟩ := mem_product.mp h₂
    dsimp only at hm hj hs hi
    change m*p-j = s*p-i at h
    have ha := (slot hp hm hj).2.2
    have hb := (slot hp hs hi).2.2
    rw [h] at ha
    have hc : j < p ∧ i < p := by
      have h1 := (mem_Icc.mp hj).2
      have h2 := (mem_Icc.mp hi).2
      unfold deficit at *
      omega
    have hd := (slot hp hm hj).2.1.1
    have he := (slot hp hs hi).2.1.1
    apply Prod.ext
    · change m = s
      exact Nat.eq_of_mul_eq_mul_right hp (by omega)
    · change j = i
      omega

theorem hit_factor {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n) (h : hit n k p) :
    1 ≤ (n.choose k).factorization p := by
  rw [Nat.factorization_choose hp hk (show Nat.log p n < Nat.log p n+2 by omega)]
  apply card_pos.mpr
  refine ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
  rw [pow_one]
  have ha := Nat.mod_add_mod_eq (a := k) (b := n-k) (c := p)
  rw [Nat.add_sub_of_le hk] at ha
  have := h.2
  split at ha <;> omega

end Windows
