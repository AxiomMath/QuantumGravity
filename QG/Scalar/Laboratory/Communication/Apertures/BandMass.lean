import QG.Scalar.Laboratory.Communication.Apertures.BandCount

/-! The marked part of each shell bounds the squared mass of the band read. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Removal
open private labelHead labelSectorMass labelSectorMass_nonneg labelSectorMass_hasSum
  from QG.Scalar.Laboratory.Controls.LabFrameOccupation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem splitHigh_bandDensity (v : x.H.E) (p : Forty) (m : ℕ) (y : Modes m) :
    ‖(if ∀ i, y.1 i ∈ lowRegion x then splitHigh x j v p m y.1 y.2 else 0)‖ ^ 2 =
      (((40 + m).factorial : ℝ) / m.factorial) *
        bandDensity x j (x.F.wave (40 + m) v) (labelHead m) (Removal.join (p, fun _ => sc) y) := by
  have hm : bandMark x j (labelHead m) (Removal.join (p, fun _ => sc) y) ↔
      highSupport c j p ∧ ∀ i, y.1 i ∈ lowRegion x := by
    rw [bandMark_join]
    simp
  by_cases hLow : ∀ i, y.1 i ∈ lowRegion x
  · rw [ite_eq_left hLow, bandDensity]
    by_cases hHigh : highSupport c j p
    · rw [ite_eq_left (hm.mpr ⟨hHigh, hLow⟩), splitHigh, ite_eq_left hHigh]
      simp only [Removal.join, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity : 0 ≤ ((40 + m).factorial : ℝ) / m.factorial)]
    · rw [ite_eq_right (fun h => hHigh (hm.mp h).1), splitHigh, ite_eq_right hHigh]
      simp
  · rw [ite_eq_right hLow, bandDensity, ite_eq_right (fun h => hLow (hm.mp h).2)]
    simp

private theorem band_split_integral (v : x.H.E) (m : ℕ) :
    (∫ p : Forty, ∫ y : Modes m,
      ‖(if ∀ i, y.1 i ∈ lowRegion x then splitHigh x j v p m y.1 y.2 else 0)‖ ^ 2 ∂dm m) =
      (((40 + m).factorial : ℝ) / m.factorial) *
        (∫ y, bandDensity x j (x.F.wave (40 + m) v) (labelHead m) y ∂dm (40 + m)) := by
  let G := bandDensity x j (x.F.wave (40 + m) v) (labelHead m)
  have hp : MeasurePreserving (joinEquiv 40 m) ((dm 40).prod (dm m)) (dm (40 + m)) := by
    simpa only [funext (joinEquiv_apply (d := 40) (n := m)), Function.uncurry_def] using join_preserving 40 m
  have hG : Integrable G (dm (40 + m)) := bandDensity_integrable (x.F.valid _ v) _
  have hGj : Integrable (fun z : Modes 40 × Modes m => G (Removal.join z.1 z.2)) ((dm 40).prod (dm m)) := by
    simpa only [Function.comp_def, joinEquiv_apply] using
      (hp.integrable_comp_emb (joinEquiv 40 m).measurableEmbedding).2 hG
  have hOuter : Integrable (fun a : Modes 40 => ∫ y, G (Removal.join a y) ∂dm m) (dm 40) :=
    hGj.integral_prod_left
  have hSpins (p : Forty) :
      (∑ a : Spins 40, ∫ y, G (Removal.join (p, a) y) ∂dm m) =
        ∫ y, G (Removal.join (p, fun _ => sc) y) ∂dm m := by
    rw [Finset.sum_eq_single_of_mem (fun _ => sc) (Finset.mem_univ _)]
    intro a _ ha
    have hz (y : Modes m) : G (Removal.join (p, a) y) = 0 :=
      ite_eq_right fun h => ha ((bandMark_join m _ _).1 h).1.2
    simp only [hz, integral_zero]
  calc
    _ = (((40 + m).factorial : ℝ) / m.factorial) *
        (∫ p : Forty, ∫ y : Modes m, G (Removal.join (p, fun _ => sc) y) ∂dm m) := by
      simp_rw [splitHigh_bandDensity (j := j) v, integral_const_mul]
      rfl
    _ = _ := by
      congr 1
      rw [← hp.integral_comp' G]
      simp only [joinEquiv_apply]
      rw [integral_prod _ hGj]
      change _ = ∫ a : Modes 40, (∫ y, G (Removal.join a y) ∂dm m)
        ∂(volume : Measure Forty).prod Measure.count
      rw [integral_prod _ hOuter]
      simp only [integral_count, hSpins]

private theorem bandRead_sector_mass_le (hSep : SeparatedBands x j) {v : x.H.E} {u : Forty → x.H.E}
    (hRead : BandRead x j v u) (m : ℕ) :
    (∫ p : Forty, labelSectorMass (u p) m) ≤ labelSectorMass v (40 + m) := by
  calc
    _ = ∫ p : Forty, ∫ y : Modes m,
        ‖(if ∀ i, y.1 i ∈ lowRegion x then splitHigh x j v p m y.1 y.2 else 0)‖ ^ 2 ∂dm m := by
      apply integral_congr_ae
      filter_upwards [hRead.2.2 m] with p hp
      rw [labelSectorMass, ← sector_integral_sq (x.F.valid m (u p))]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with y hy
      rw [hy]
      by_cases hLow : ∀ i, y.1 i ∈ lowRegion x
      · rw [ite_eq_left hLow, ite_eq_left hLow]
      · rw [ite_eq_right hLow, ite_eq_right hLow, Pi.zero_apply]
    _ = _ := band_split_integral (j := j) v m
    _ ≤ _ := bandDensity_count_le hSep v m

/-- The squared norm of the band read is bounded by the mass of the
input on the same Fock space. Every marked shell is counted at most once. -/
theorem bandRead_sq_norm_le (hSep : SeparatedBands x j) {v : x.H.E} {u : Forty → x.H.E}
    (hRead : BandRead x j v u) : (∫ p, ‖u p‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  have hFull := labelSectorMass_hasSum (x := x) v
  have hTail : Summable (fun m => labelSectorMass (x := x) v (40 + m)) := by
    simpa only [Nat.add_comm] using ((summable_nat_add_iff (f := labelSectorMass (x := x) v) 40).2 hFull.summable)
  have hTailLe : (∑' m, labelSectorMass (x := x) v (40 + m)) ≤ ‖v‖ ^ 2 := by
    rw [← hFull.tsum_eq, ← hFull.summable.sum_add_tsum_nat_add 40]
    simp_rw [Nat.add_comm 40]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun m _ => labelSectorMass_nonneg v m)
  have hInt (m : ℕ) : Integrable (fun p => labelSectorMass (x := x) (u p) m) volume := by
    simp only [labelSectorMass, QG.Scalar.Scattering.sectorInner_projected]
    exact ((x.F.number.P {(m : ℝ)}).comp_memLp' hRead.2.1).integrable_norm_pow
      (by decide : (2 : ℕ) ≠ 0)
  have hMass : Summable (fun m => ∫ p, labelSectorMass (x := x) (u p) m) :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun p => labelSectorMass_nonneg (u p) m)
      (bandRead_sector_mass_le hSep hRead) hTail
  have hIntSum : Summable (fun m => ∫ p, ‖labelSectorMass (x := x) (u p) m‖) := by
    simpa only [Real.norm_of_nonneg (labelSectorMass_nonneg (u _) _)] using hMass
  calc
    _ = ∫ p, ∑' m, labelSectorMass (x := x) (u p) m := by
      simp_rw [(labelSectorMass_hasSum (u _)).tsum_eq]
    _ = ∑' m, ∫ p, labelSectorMass (x := x) (u p) m :=
      (integral_tsum_of_summable_integral_norm hInt hIntSum).symm
    _ ≤ ∑' m, labelSectorMass (x := x) v (40 + m) := hMass.tsum_le_tsum (bandRead_sector_mass_le hSep hRead) hTail
    _ ≤ _ := hTailLe

end QG.Scalar.Measurements.Laboratory
