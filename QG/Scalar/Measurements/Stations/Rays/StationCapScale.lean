import QG.Scalar.Measurements.Stations.Rays.StationMatchedCap

/-! Scalar multiplication on the matched cap and linearity of polar momentum. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem cap_residual_scale (V Y : QuotientPoint → ℝ) (r : ℝ) (p : QuotientPoint) :
    stationWaveResidual V (r • Y) p = r • stationWaveResidual V Y p := by
  have ht (F : QuotientPoint → ℝ) : angularSliceDeriv (r • F) = r • angularSliceDeriv F := by
    funext q
    exact deriv_const_smul_field r (fun s => F (s,q.2))
  have hx (F : QuotientPoint → ℝ) : radialSliceDeriv (r • F) = r • radialSliceDeriv F := by
    funext q
    exact deriv_const_smul_field r (fun s => F (q.1,s))
  simp only [stationWaveResidual, ht, hx, Pi.smul_apply, smul_eq_mul]
  ring

private theorem cap_wave_scale {b : ℝ} {V Y : QuotientPoint → ℝ}
    (hY : StationWaveField b 0 0 V Y (fun _ s => Y (b-s,s))) (r : ℝ) :
    StationWaveField b 0 0 V (r • Y) (fun _ s => (r • Y) (b-s,s)) := by
  refine ⟨fun p ht hb hx => (hY.regular p ht hb hx).const_smul r, ?_, ?_, ?_⟩
  · intro p ht hb hx i hi
    have he := hY.equation p ht hb hx 0 le_rfl
    simp only [stationWaveTime_zero] at he
    simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero, cap_residual_scale, he, smul_zero]
  · intro s hs i hi
    obtain ⟨hReg, hZero⟩ := hY.axis s hs 0 le_rfl
    simp only [stationWaveTime_zero] at hReg hZero
    simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero]
    exact ⟨hReg.const_smul r, by rw [Pi.smul_apply, hZero, smul_zero]⟩
  · intro s _ i hi
    simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero]

private theorem cap_polar_operator_scale (A V : QuotientPoint → Block2)
    (Y : QuotientPoint → Duo) (r : ℝ) (p : QuotientPoint) :
    stationPolarOperator A V (r • Y) p = r • stationPolarOperator A V Y p := by
  have hDeriv (Z : QuotientPoint → Duo) :
      fderiv ℝ (fun q => r • Z q) = r • fderiv ℝ Z :=
    fderiv_const_smul_field r
  ext i
  simp only [stationPolarOperator, facePolarWaveAt, hDeriv, fderiv_const_smul_field,
    _root_.smul_apply, Pi.smul_apply, ← smul_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H} {G W : Profile}

def StationCapField.scale (Y : StationCapField C G) (r : ℝ) : StationCapField C (r • G) where
  scalar j := r • Y.scalar j
  polar m := r • Y.polar m
  ordinary j hj := by
    obtain ⟨hY, hTrace⟩ := Y.ordinary j hj
    exact ⟨cap_wave_scale hY r, fun s hs => congrArg (r • ·) (hTrace s hs)⟩
  coupled m := by
    obtain ⟨hY, hTrace⟩ := Y.coupled m
    refine ⟨⟨?_, ?_⟩, fun i s hs => congrArg (r • ·) (hTrace i s hs)⟩
    · intro s hs
      obtain ⟨hReg, hZero⟩ := hY.axis s hs
      exact ⟨hReg.const_smul r, by rw [Pi.smul_apply, hZero, smul_zero]⟩
    · intro p ht hb hx
      obtain ⟨hReg, hEq⟩ := hY.wave p ht hb hx
      exact ⟨hReg.const_smul r, by rw [cap_polar_operator_scale, hEq, smul_zero]⟩

def StationFlatCap.scale {d : ℝ} (Y : StationFlatCap d G) (r : ℝ) : StationFlatCap d (r • G) where
  field j := r • Y.field j
  wave j := cap_wave_scale (Y.wave j) r
  trace j s hs := congrArg (r • ·) (Y.trace j s hs)

def StationMatchedCap.scale (Y : StationMatchedCap C G) (r : ℝ) : StationMatchedCap C (r • G) where
  curved := Y.curved.scale r
  flat := Y.flat.scale r
  ordinary j hj := congrArg (r • ·) (Y.ordinary j hj)
  coupled m i := congrArg (r • ·) (Y.coupled m i)

theorem StationCapField.momentum_diff (Y : StationCapField C W) (T : StationCapField C G)
    (m : StationPolarIndex) (x : ℝ) (hx : x ∈ Ioo 0 b) :
    (Y.diff T).polarMomentum m x = Y.polarMomentum m x - T.polarMomentum m x := by
  have hb : (0 : ℝ) + x ≤ b := by simpa only [zero_add] using hx.2.le
  have hY := ((Y.coupled m).1.wave (0,x) le_rfl hb hx.1).1.differentiableAt (by decide)
  have hT := ((T.coupled m).1.wave (0,x) le_rfl hb hx.1).1.differentiableAt (by decide)
  simp only [StationCapField.polarMomentum, facePolarMomentum, StationCapField.diff,
    fderiv_sub hY hT, Pi.sub_apply, _root_.sub_apply, mulVec_sub]
  abel

theorem StationCapField.momentum_scale (Y : StationCapField C G) (r : ℝ)
    (m : StationPolarIndex) (x : ℝ) (hx : x ∈ Ioo 0 b) :
    (Y.scale r).polarMomentum m x = r • Y.polarMomentum m x := by
  have hb : (0 : ℝ) + x ≤ b := by simpa only [zero_add] using hx.2.le
  have hY := ((Y.coupled m).1.wave (0,x) le_rfl hb hx.1).1.differentiableAt (by decide)
  simp only [StationCapField.polarMomentum, facePolarMomentum, StationCapField.scale,
    fderiv_const_smul hY, Pi.smul_apply, _root_.smul_apply, mulVec_smul, smul_sub]

end QG.Scalar.Measurements.Stations
