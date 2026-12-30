import QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetry
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountDilation

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding FittedOrderedSymmetry
open private realDiagonal_physical from QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetryDiagonal
open private energyEvent_equivariant from QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetry
open private scaling_boost from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

variable {c : Constants} {x : Realized c}

theorem trialAnnularCountWindow_physical {V : Set Space3} (hV : MeasurableSet V)
    (hInv : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) k, R k ∈ V ↔ k ∈ V)
    (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) (r : ℝ) :
    Physical x (trialAnnularCountWindow x.F hV f r) := by
  apply realDiagonal_physical _ (fun _ k => f (((trialActiveLegs V k).card : ℝ) / r^2))
    (trialAnnularCountWindow_wave x.F hV f r hf)
  intro R n k
  simp only [trialActiveLegs, Function.comp_apply, hInv]

private theorem scaling_sign {r : ℝ} (hr : 0 < r) :
    Function.Commute (x.F.scaling r) x.θ.boundary.symmetry.sign := by
  let S := x.θ.boundary.symmetry
  let U := unitaryOp (x.F.scaling r)
  let Q := unitaryOp S.sign
  have h : U.comp Q = Q.comp U := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    change x.F.scaling r (S.sign (x.F.expVec f)) = S.sign (x.F.scaling r (x.F.expVec f))
    rw [S.onSign f hf, x.F.scalingLaw r hr f hf, x.F.scalingLaw r hr _ (Boson.sign_valid hf),
      S.onSign _ (Boson.dilate_valid hr hf)]
    congr 1
    funext k i
    by_cases hi : i = sc <;> simp [dilate, signAmp, hi]
  intro v
  exact DFunLike.congr_fun h v

private theorem scaling_mate {r : ℝ} (hr : 0 < r) :
    Function.Commute (x.F.scaling r) x.θ.boundary.symmetry.mate := by
  let S := x.θ.boundary.symmetry
  let U := unitaryOp (x.F.scaling r)
  let Q := RowMate.mateOp S
  have h : U.comp Q = Q.comp U := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    change x.F.scaling r (S.mate (x.F.expVec f)) = S.mate (x.F.scaling r (x.F.expVec f))
    rw [S.onMate f hf, x.F.scalingLaw r hr f hf, x.F.scalingLaw r hr _ (Boson.mate_valid hf),
      S.onMate _ (Boson.dilate_valid hr hf)]
    congr 1
    funext k i
    simp [dilate, realMate, smul_neg]
  intro v
  exact DFunLike.congr_fun h v

private theorem commute_carry {H : Hilbert} (S : Unitary H H) (T : Op H) (J : H.E → H.E)
    (hS : Function.Commute S J) (hT : Function.Commute T J) :
    Function.Commute (carry S T) J := by
  intro v
  have hinv : S.symm (J v) = J (S.symm v) := by
    apply S.injective
    rw [S.apply_symm_apply, hS (S.symm v), S.apply_symm_apply]
  rw [carryApply, carryApply, hinv, hT _, hS _]

/-- Positive physical Fock dilation preserves the three symmetries of
the normalized Wick operator. -/
theorem carry_scaling_physical {r : ℝ} (hr : 0 < r) {T : Op x.H}
    (hT : Physical x T) : Physical x (carry (x.F.scaling r) T) := by
  refine ⟨fun g => ?_, ?_, commute_carry _ _ _ (scaling_mate hr) hT.2.2⟩
  · apply ContinuousLinearMap.ext
    exact commute_carry _ _ _
      (fun v => scaling_boost x hr (physicalRotationLorentz g) v)
      (fun v => DFunLike.congr_fun (hT.1 g).eq v)
  · apply ContinuousLinearMap.ext
    exact commute_carry _ _ _ (scaling_sign hr) (fun v => DFunLike.congr_fun hT.2.1.eq v)

theorem physical_mul {T U : Op x.H} (hT : Physical x T) (hU : Physical x U) :
    Physical x (T * U) :=
  ⟨fun g => (hT.1 g).mul_left (hU.1 g), hT.2.1.mul_left hU.2.1,
    hT.2.2.comp_left hU.2.2⟩

/-- Free-energy cuts at either side preserve the symmetries of the carried
operator, including the literal two-sided trial compression. -/
theorem energySandwich_physical {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U)
    {T : Op x.H} (hT : Physical x T) :
    Physical x (x.F.energy.P D * T * x.F.energy.P U) := by
  have hEvent (B : Set ℝ) (hB : MeasurableSet B) : Physical x (x.F.energy.P B) := by
    have h := energyEvent_equivariant (x := x) B hB
    exact ⟨fun g => h.2.1 _ (physicalRotationLorentz_rest g), h.2.2.1, h.2.2.2⟩
  exact physical_mul (physical_mul (hEvent D hD) hT) (hEvent U hU)

end FittedCartesianSymmetry
end QG.Scalar.Scattering
