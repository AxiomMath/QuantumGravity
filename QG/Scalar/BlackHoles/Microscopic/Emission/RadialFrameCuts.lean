import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLinear

/-! Physical momentum projections and scalar parity of the fixed-profile
momentum–Haar insertion. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Microscopic.RadialInsertion

open private frameWave frameWave_congr_ae slotWave slotOther from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLinear
open private slotSupport frameMap
  from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLift
open private fockWave_ext from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

variable {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ) (c : Constants) (r D : ℝ)
variable (hn : m + 2 = 5 ∨ m + 2 = 6) (hcone : r ≤ D / 10) (x : Realized c)

private theorem frameWave_indicator (A : Set Space3) (f : Space3 × VacancySO3 → ℂ)
    (k : Shell (m + 2)) :
    frameWave F j c r D ((Prod.fst ⁻¹' A).indicator f) k =
      if (vacancyTotals c k).2 ∈ A then frameWave F j c r D f k else 0 := by
  by_cases hA : (vacancyTotals c k).2 ∈ A <;>
    by_cases hS : ((vacancyTotals c k).2, shape k) ∈ slotSupport F j r <;>
    simp [frameWave, wave, frameLift, frameMap, indicator_apply, hA, hS]

/-- The fixed radial profile intertwines the spatial part of the actual
Fock charge with the corresponding mask on the source coefficient. -/
theorem insertFrame_momentumCut {U : Set Space3} (hU : MeasurableSet U)
    (f : VacancyMomentumFrameL2 r) :
    x.F.charge.P (Prod.snd ⁻¹' U) (insertFrame F j c r x hn D hcone f) =
      insertFrame F j c r x hn D hcone
        (vacancyMomentumFrameCut ((measurable_id.const_smul (c.hbar / c.length)) hU :
          MeasurableSet ((fun p : Space3 => (c.hbar / c.length) • p) ⁻¹' U)) f) := by
  let A : Set Space3 := (fun p : Space3 => (c.hbar / c.length) • p) ⁻¹' U
  have hA : MeasurableSet A := (measurable_id.const_smul (c.hbar / c.length)) hU
  let g := vacancyMomentumFrameCut hA f
  let V := insertFrame F j c r x hn D hcone
  apply fockWave_ext x.F
  intro n
  have hp := x.F.particles _ (measurable_snd hU) n (V f)
  by_cases h : n = m + 2
  · subst n
    have hg := frameWave_congr_ae F j c r D hn hcone
      (Lp.stronglyMeasurable g).measurable
      ((Lp.stronglyMeasurable f).measurable.indicator (measurable_fst hA))
      (vacancyMomentumFrameCut_ae hA f)
    filter_upwards [hp, slotWave F j c r D hn hcone x f, slotWave F j c r D hn hcone x g, hg]
      with k hp hf hg hm
    change x.F.wave (m + 2) (x.F.charge.P (Prod.snd ⁻¹' U) (V f)) k =
      x.F.wave (m + 2) (V g) k
    rw [hp, hf, hg, ← vacancyChargeCoordinates_totals]
    change (if (vacancyTotals c k).2 ∈ A then vacancyScalarSector (frameWave F j c r D f) k
      else 0) = _
    funext σ
    simp only [vacancyScalarSector]
    rw [hm, frameWave_indicator]
    by_cases hpk : (vacancyTotals c k).2 ∈ A <;>
      simp only [hpk, ite_true, ite_false, vacancyScalarSector, ite_self, Pi.zero_apply]
  · filter_upwards [hp, slotOther F j c r D hn hcone x f n h,
      slotOther F j c r D hn hcone x g n h] with k hp hf hg
    change x.F.wave n (x.F.charge.P (Prod.snd ⁻¹' U) (V f)) k = x.F.wave n (V g) k
    rw [hp, hf, hg]
    change (if freeTotal c.hbar k ∈ Prod.snd ⁻¹' U then (0 : Spins n → ℂ) else 0) = 0
    exact ite_self _

theorem insertFrame_sign (f : VacancyMomentumFrameL2 r) :
    x.θ.boundary.symmetry.sign (insertFrame F j c r x hn D hcone f) =
      ((-1 : ℂ) ^ (m + 2)) • insertFrame F j c r x hn D hcone f :=
  vacancyFock_sign_singleScalar x.F x.θ.boundary.symmetry
    (slotWave F j c r D hn hcone x f) (slotOther F j c r D hn hcone x f)

end QG.Scalar.Microscopic.RadialInsertion
