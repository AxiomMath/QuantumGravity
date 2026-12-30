import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointBounds
import QG.Scalar.Measurements.Stations.Ward.StationWardPolar
import QG.Scalar.Measurements.Stations.Rays.StationCapEstimate
import QG.Scalar.Measurements.Stations.Rays.StationCapResidual
import QG.Scalar.Measurements.Stations.Rays.StationCapSum

/-! Uniform two-sided affine cap estimates for a classical polar field. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open scoped Matrix.Norms.Frobenius

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

theorem stationCapPolarEstimate {N M b : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hb : 0 < b) (hbN : b ≤ N) :
    ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ u v H),
      C.Bounds M → StationWaveControl b 0 N 0 u v →
      (∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, N⁻¹ ≤ deriv C.X s ∧ deriv C.X s ≤ N) →
      ∀ (m : StationPolarIndex) (Y : QuotientPoint → Duo) (G : Fin 2 → ℝ → ℝ),
      StationPolarField b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
        (stationPolarPotential C.P (D.bondi θ b) m.eigen) Y →
      (∀ i, ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, Y (b-C.X s,C.X s) i = G i s) →
      let E := fun i x => stationWaveDensity (stationCapMass u m.1.val) (fun q => Y q i) (0,x)
      let I := ∑ i, ∫ x in (0:ℝ)..b, E i x
      let J := ∑ i, stationCapMode (C.P.realize hχ C.hz).B m.1.val (G i)
      (∀ i, IntervalIntegrable (E i) volume 0 b) ∧ 0 ≤ I ∧ 0 ≤ J ∧ I ≤ K*J ∧ J ≤ K*I := by
  obtain ⟨R, hR, hResidual⟩ := stationCapResidual hN (hN.trans hNM)
  obtain ⟨L, hL, hEstimate⟩ := stationCapEstimate hN
  have hFactor : 0 ≤ 2*R+1 := by linarith only [hR]
  let K := L * Real.exp ((2*R+1)*N)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hL
    (Real.one_le_exp_iff.mpr (mul_nonneg hFactor (zero_le_one.trans hN)))
  have hCost : L * Real.exp ((2*R+1)*b) ≤ K :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbN hFactor)) (zero_le_one.trans hL)
  refine ⟨K, hK, ?_⟩
  intro c x e χ hχ a τ p θ D B u v H C hBounds hControl hRate m Y G hField hMatch E I J
  let W := stationCapMass u m.1.val
  let A := stationPolarConnection C.P (D.bondi θ b) m.eigen
  let V := stationPolarPotential C.P (D.bondi θ b) m.eigen
  have hn : 1 ≤ m.1.val := (by decide : 1 ≤ (2:ℕ)).trans m.1.property
  have hPoint (q : QuotientPoint) (ht : 0 ≤ q.1) (hq : q.1+q.2 ≤ b) (hx : 0 < q.2) :
      (ContDiffAt ℝ 1 W q ∧ 1 ≤ W q ∧ |angularSliceDeriv W q| ≤ R*W q) ∧
      (∑ i, (stationWaveResidual W (fun p => Y p i) q)^2) ≤
        R * ∑ i, stationWaveDensity W (fun p => Y p i) q := by
    obtain ⟨hw, hOne, hDeriv, _, hPolar⟩ := hResidual hControl m.1.val q ht hq hx
    obtain ⟨hA, hV⟩ := hBounds.high q ht hq hx m.eigen m.six
    obtain ⟨hReg, hEq⟩ := hField.wave q ht hq hx
    have hWeighted := hPolar m.six A V Y hA hV hReg hEq
    refine ⟨⟨hw, hOne, hDeriv⟩, ?_⟩
    have hEigen : 1 ≤ m.eigen := (by norm_num : (1:ℝ) ≤ 6).trans m.six
    exact (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ => sq_nonneg
      (stationWaveResidual W (fun p => Y p i) q)) hEigen).trans hWeighted
  have hReg (i : Fin 2) (q : QuotientPoint) (ht : 0 ≤ q.1) (hq : q.1+q.2 ≤ b)
      (hx : 0 < q.2) : ContDiffAt ℝ 2 (fun r => Y r i) q :=
    contDiffAt_pi.mp (hField.wave q ht hq hx).1 i
  have hAxis (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 b) :
      ContDiffAt ℝ 1 (fun r => Y r i) (t,0) ∧ Y (t,0) i = 0 := by
    obtain ⟨hReg, hZero⟩ := hField.axis t ht
    exact ⟨contDiffAt_pi.mp hReg i, congrFun hZero i⟩
  have hRim : C.X (C.P.realize hχ C.hz).B = b := by
    simpa only [sub_zero] using C.cone.rim
  obtain ⟨hCut, hIJ, hJI⟩ :=
    hEstimate (n := m.1.val) hb hbN C.cone.length hR hn hControl C.cone.coord C.cone.smooth
      C.cone.tip hRim hRate (fun i q => Y q i) G
      (fun q ht hq hx => (hPoint q ht hq hx).1) hReg hAxis
      (fun q ht hq hx => (hPoint q ht hq hx).2) hMatch
  have hI : 0 ≤ I := Finset.sum_nonneg fun i _ => (hCut i).2
  have hJ : 0 ≤ J := by
    dsimp only [J, stationCapMode]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg_of_forall C.cone.length.le (fun _ => by positivity)
  exact ⟨fun i => (hCut i).1, hI, hJ,
    hIJ.trans (mul_le_mul_of_nonneg_right hCost hJ),
    hJI.trans (mul_le_mul_of_nonneg_right hCost hI)⟩

end QG.Scalar.Measurements.Stations
