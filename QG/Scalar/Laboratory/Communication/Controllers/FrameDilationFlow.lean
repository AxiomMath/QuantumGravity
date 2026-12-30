import QG.Scalar.Laboratory.Communication.Controllers.FrameDilation
import QG.Scalar.Laboratory.Communication.Controllers.DialFlow
import QG.Scalar.Laboratory.Communication.Offers.ScaledGate
import QG.Boson.Motion

/-! Dilation conjugates the exact moved dial at the normalized duration. -/

noncomputable section

open MeasureTheory NormedSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition
open ScalarModel.Lab (Forty)
open private movedUnitary translation translation_apply from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private dialAt_apply dialOp from QG.Scalar.Laboratory.Communication.Controllers.Interaction
open private dialOp_exp_ae from QG.Scalar.Laboratory.Communication.Controllers.DialFlow
open private ScaledGate.carry_exp ScaledGate.carry_smul
  from QG.Scalar.Laboratory.Communication.Offers.ScaledGate

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

private theorem movedUnitary_dilate (hF : x.F = S.fock c.hbar)
    (j : ℕ) (X : Forty) (v : x.H.E) :
    movedUnitary x (physicalS j) X (S.scaling (physicalS j) v) =
      S.scaling (physicalS j) (movedUnitary x (physicalS 0) X v) := by
  let T := freeOrbit (S.fock c.hbar) c.quantum
  have hTranslation (b : Four) (z : x.H.E) : translation x b z = T.V b z := by
    rw [translation_apply, T.spectral, hF]
  have hScale : 0 < physicalS j := by unfold physicalS; positivity
  have hPosition : physicalS j • ((0, (physicalS 0 * c.length) • X 0) : Four) =
      (0, (physicalS j * c.length) • X 0) := by
    simp [physicalS, Prod.smul_mk, smul_smul]
  simp only [movedUnitary, LinearIsometryEquiv.trans_apply, hTranslation, hF]
  change T.V (0, (physicalS j * c.length) • X 0)
      (S.boost (QG.Scalar.Laboratory.LabTriangle.triangle.pose X) (S.scaling (physicalS j) v)) =
    S.scaling (physicalS j)
      (T.V (0, (physicalS 0 * c.length) • X 0) (S.boost (QG.Scalar.Laboratory.LabTriangle.triangle.pose X) v))
  rw [S.boost_scaling _ hScale, S.scaling_translates c.quantum hScale, hPosition]

private theorem dialAt_dilate (hF : x.F = S.fock c.hbar)
    (j : ℕ) (d : Op x.H) (X : Forty) :
    carry (S.scaling (physicalS j)) (dialAt x 0 d X) =
      dialAt x j (carry (S.scaling (physicalS j)) d) X := by
  let U := S.scaling (physicalS j)
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := U.surjective z
  have hInverse : (movedUnitary x (physicalS j) X).symm (U v) =
      U ((movedUnitary x (physicalS 0) X).symm v) := by
    apply (movedUnitary x (physicalS j) X).injective
    rw [LinearIsometryEquiv.apply_symm_apply, movedUnitary_dilate hF j X,
      LinearIsometryEquiv.apply_symm_apply]
  change carry U (dialAt x 0 d X) (U v) = dialAt x j (carry U d) X (U v)
  rw [carryAt, dialAt_apply, dialAt_apply, hInverse, carryAt, map_smul, movedUnitary_dilate hF j X]

/-- Conjugacy of the original dial flow at every signed duration on the
full position section space, including the carrier phase. -/
theorem dilateFrame_dialFlow (hF : x.F = S.fock c.hbar)
    (j : ℕ) (d : Op x.H) (a : ℝ) (u : FrameSpace x.H) :
    dilateFrame S j (dialFlow x 0 d (a / physicalS j) u) =
      dialFlow x j (carry (S.scaling (physicalS j)) d) a (dilateFrame S j u) := by
  let U := S.scaling (physicalS j)
  let q : ℂ := -Complex.I * (a / physicalS j : ℝ)
  have h₀ : dialFlow x 0 d (a / physicalS j) = exp (q • dialOp x 0 d) := by
    simp [dialFlow, q, physicalS]
  have hj : dialFlow x j (carry U d) a = exp (q • dialOp x j (carry U d)) := rfl
  change dilateFrame S j (dialFlow x 0 d (a / physicalS j) u) =
    dialFlow x j (carry U d) a (dilateFrame S j u)
  rw [h₀, hj]
  apply Lp.ext
  filter_upwards [dilateFrame_ae S j (exp (q • dialOp x 0 d) u), dialOp_exp_ae (j := 0) d q u,
    dialOp_exp_ae (j := j) (carry U d) q (dilateFrame S j u), dilateFrame_ae S j u]
    with X hD hDial₀ hDialJ hu
  rw [hD, hDial₀, hDialJ, hu, map_smul]
  congr 1
  rw [← dialAt_dilate hF j d X, ← ScaledGate.carry_smul, ← ScaledGate.carry_exp, carryAt]

end QG.Scalar.Measurements.Laboratory
