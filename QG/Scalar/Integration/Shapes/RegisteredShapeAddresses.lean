import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

/-! Count the pre-fit settings at one dyad using their two lattice addresses. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH
open private weight_one_le from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

set_option autoImplicit false

/-- The mass and delay addresses on a fixed dyad bound the number of active keys. -/
theorem exists_keys (s : Schedule) (j : ℕ) (active : ScalarModel.BH.IdleLaw.Setting → Prop)
    (hζ : 0 < s.ζ j) (hstep : (1 / 2 : ℝ) ≤ s.ζ j * r j)
    (data : ∀ t, active t → t.1 = j →
      t.2.1 ∈ Set.Icc (0.45 * r j) (2.1 * r j) ∧ t.2.2 ≤ 1 / 16 ∧
        (∃ n : ℤ, t.2.1 = n * weight s j) ∧ ∃ m : ℕ, t.2.2 = m * s.ζ j) :
    ∃ inst : Fintype {l : {t // active t} // l.val.1 = j},
      letI := inst
      (Fintype.card {l : {t // active t} // l.val.1 = j} : ℝ) ≤ 16 * r j ^ 2 := by
  let Key := {l : {t // active t} // l.val.1 = j}
  let radix : ℕ := ⌊3 * r j⌋₊ + 1
  let decode (z : Fin radix × Fin radix) : ScalarModel.BH.IdleLaw.Setting :=
    (j, (z.1.val : ℝ) * weight s j, (z.2.val : ℝ) * s.ζ j)
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hw := weight_one_le s j
  have hwpos := zero_lt_one.trans_le hw
  have hasAddress (l : Key) : ∃ z, decode z = l.val.val := by
    let t := l.val.val
    obtain ⟨hband, hdelay, ⟨n, hn⟩, m, hm⟩ := data t l.val.property l.property
    have hmass : 0 < t.2.1 := (mul_pos (by norm_num) (zero_lt_one.trans_le hr)).trans_le hband.1
    have hn0 : 0 ≤ n := by
      rw [hn] at hmass
      exact_mod_cast (pos_of_mul_pos_left hmass hwpos.le).le
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    have hmassAddress : n.toNat < radix := by
      apply Nat.lt_succ_of_le (Nat.le_floor ?_)
      rw [hcast]
      calc
        (n : ℝ) ≤ (n : ℝ) * weight s j := le_mul_of_one_le_right (by exact_mod_cast hn0) hw
        _ = t.2.1 := hn.symm
        _ ≤ 3 * r j := hband.2.trans (by linarith only [hr])
    have hdelayAddress : m < radix := by
      apply Nat.lt_succ_of_le (Nat.le_floor ?_)
      apply (mul_le_mul_iff_of_pos_right hζ).mp
      rw [← hm]
      nlinarith only [hdelay, hstep]
    exact ⟨(⟨n.toNat, hmassAddress⟩, ⟨m, hdelayAddress⟩),
      Prod.ext l.property.symm (Prod.ext ((congrArg (· * weight s j) hcast).trans hn.symm) hm.symm)⟩
  choose address hAddress using hasAddress
  have one : Function.Injective address := by
    intro k l h
    exact Subtype.ext (Subtype.ext ((hAddress k).symm.trans ((congrArg decode h).trans (hAddress l))))
  let inst := Fintype.ofInjective address one
  refine ⟨inst, ?_⟩
  let _ : Fintype Key := inst
  change (Fintype.card Key : ℝ) ≤ 16 * r j ^ 2
  have cardBound := Fintype.card_le_of_injective address one
  rw [Fintype.card_prod, Fintype.card_fin] at cardBound
  have radixBound : (radix : ℝ) ≤ 4 * r j := by
    dsimp only [radix]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ 3 * r j by positivity), hr]
  calc
    (Fintype.card Key : ℝ) ≤ (radix : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast cardBound
    _ ≤ (4 * r j) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) radixBound 2
    _ = 16 * r j ^ 2 := by ring

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
