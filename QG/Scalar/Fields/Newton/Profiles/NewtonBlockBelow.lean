import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialTransfer

/-! A lower-tail contraction for the bounded trial energy at a coarse boundary. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum)
open private trialCut_inverse inverseAbove complement_upper_cut boundedCut_contract
  freeEnergyCap_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
open private trialEnergyClamp trialEnergyClamp_bounded coarseFreeEnergy_selfAdjoint
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

set_option autoImplicit false

/-- On the complement of the trial cut, the free lower tail contracts by
a factor of at most two thirds after enlarging its endpoint by two transfer
widths. The estimate holds uniformly over the indicated interval of endpoints. -/
theorem newton_block_below {c : Constants} (x : Realized c) {b : ℝ} (hb : 0 < b)
    (T : Op x.H) (hT : IsSelfAdjoint T)
    (hClose : ‖T - coarseFreeEnergy x b‖ ≤ b / 5) {w : ℝ} (hw : 0 < w)
    (hTransfer : TrialTransferUp x.F.energy (T - coarseFreeEnergy x b) w) :
    let P := (boundedSpectrum T hT).P (Iio b)
    ∀ s ∈ Icc (b / 2) (2 * b / 3),
      ‖x.F.energy.P (Iio s) * (1 - P)‖ ≤
        (2 / 3 : ℝ) * ‖x.F.energy.P (Iio (s + 2 * w)) * (1 - P)‖ := by
  intro P s hs
  let E := coarseFreeEnergy x b
  let A := x.F.energy
  let L := A.P (Iio s)
  let R := A.P (Iio (s + 2 * w))
  let Q := 1 - P
  let B := boundedSpectrum T hT
  let D := B.bounded (inverseAbove id b)
  have hQ : Q = B.P (Ici b) := complement_upper_cut B b
  obtain ⟨hTD, hQD, hD⟩ : T * D = B.P (Ici b) ∧ B.P (Ici b) * D = D ∧ ‖D‖ ≤ b⁻¹ :=
    trialCut_inverse hT hb
  have hLL : L * L = L := by
    change A.P (Iio s) * A.P (Iio s) = A.P (Iio s)
    rw [← A.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hComm : Commute L E := freeEnergyCap_commutes x hb measurableSet_Iio
  have hLE : L * E = L * E * L := calc
    _ = (L * L) * E := by rw [hLL]
    _ = L * (L * E) := mul_assoc _ _ _
    _ = L * (E * L) := congrArg (L * ·) hComm.eq
    _ = _ := (mul_assoc _ _ _).symm
  have hLEn : ‖L * E‖ ≤ 2 * b / 3 := by
    let g : ℝ → ℂ := fun e => (trialEnergyClamp b e : ℂ)
    have hI := indBB (X := ℝ) (measurableSet_Iio (a := s))
    have hOp : L * E = A.bounded (ind (Iio s) * g) := by
      apply ContinuousLinearMap.ext
      intro v
      change A.P (Iio s) (A.bounded g v) = _
      rw [← boundedInd A measurableSet_Iio, boundedMul A hI (trialEnergyClamp_bounded hb)]
    rw [hOp]
    apply boundedNorm A (bbMul hI (trialEnergyClamp_bounded hb)) (by positivity)
    intro e
    change ‖ind (Iio s) e * (trialEnergyClamp b e : ℂ)‖ ≤ 2 * b / 3
    by_cases he : e ∈ Iio s
    · have hInd : ind (Iio s) e = 1 := by simp [ind, he]
      rw [hInd, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ trialEnergyClamp b e from le_max_left _ _)]
      exact max_le (by positivity) ((min_le_left _ _).trans (he.le.trans hs.2))
    · have hInd : ind (Iio s) e = 0 := by simp [ind, he]
      rw [hInd, zero_mul, norm_zero]
      positivity
  have hPerturb : ‖L * (T - E)‖ ≤ b / 5 := calc
    _ ≤ ‖L‖ * ‖T - E‖ := norm_mul_le _ _
    _ ≤ 1 * (b / 5) := mul_le_mul (boundedCut_contract A measurableSet_Iio)
      hClose (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
  let F := A.P (Iic s)
  let U := A.P (Iic (s + w))
  have hLF : L * F = L := by
    change A.P (Iio s) * A.P (Iic s) = A.P (Iio s)
    rw [← A.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_left.mpr Iio_subset_Iic_self]
  have hUR : U * R = U := by
    change A.P (Iic (s + w)) * A.P (Iio (s + 2 * w)) = A.P (Iic (s + w))
    rw [← A.inter _ _ measurableSet_Iic measurableSet_Iio,
      inter_eq_left.mpr (Iic_subset_Iio.mpr (by linarith))]
  have hFMove : F * (T - E) * U = F * (T - E) :=
    hTransfer.lower_of_selfAdjoint (hT.sub (coarseFreeEnergy_selfAdjoint x hb)) s
  have hLMove : L * (T - E) * U = L * (T - E) := calc
    _ = L * (F * (T - E) * U) := by
      rw [← mul_assoc L, ← mul_assoc L, hLF]
    _ = _ := by rw [hFMove, ← mul_assoc, hLF]
  have hMove : L * (T - E) = L * (T - E) * R := calc
    _ = (L * (T - E) * U) * R := by rw [mul_assoc, hUR, hLMove]
    _ = _ := by rw [hLMove]
  have hRatio : b⁻¹ * (2 * b / 3) = (2 : ℝ) / 3 := by field_simp [hb.ne']
  have hPrice : (b / 5) * b⁻¹ = (1 : ℝ) / 5 := by field_simp [hb.ne']
  have hStep := lowerTrialTail_step E T Q L R D (hTD.trans hQ.symm)
    (by simpa only [hQ] using hQD) hLE hMove
    (a := b⁻¹) (b := 2 * b / 3) (ζ := b / 5)
    (by positivity) (by rw [hRatio]; norm_num) hD hLEn hPerturb
  rw [hPrice, hRatio] at hStep
  exact hStep.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

end QG.Scalar.Fields
