import QG.Scalar.Measurements.Stations.Ward.StationWardWave
import QG.Scalar.Measurements.Stations.Ward.StationWardPairing
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointBounds

/-! A uniform wave package for the ordinary modes and coupled polar pairs. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

theorem stationWardModes {N M : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∃ L ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a b τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ u v H),
    C.Bounds M → StationWaveControl b 0 N 0 u v →
    ∀ {G : Profile} (Y : StationCapField C G),
    (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 →
      StationWardWave b L (stationCapMass u (order true j)) (fun _ : Unit => Y.scalar j)) ∧
    (∀ m : StationPolarIndex, StationWardWave b L (stationCapMass u m.1.val)
      (fun i q => Y.polar m q i)) := by
  obtain ⟨L, hL, hResidual⟩ := stationCapResidual hN (hN.trans hNM)
  refine ⟨L, hL, ?_⟩
  intro c x e χ hχ a b τ p θ D B u v H C hBounds hControl G Y
  refine ⟨?_, ?_⟩
  · intro j hj
    have hField := (Y.ordinary j hj).1
    let n := order true j
    let V := stationScalarPotential C.P (D.bondi θ b) u v j
    refine StationWardWave.ofMass (n := n) C.P.radius_pos hL hControl
      (fun _ q ht hq hx => (hField.regular q ht hq hx).of_le (by norm_num))
      (fun _ t ht => by simpa only [stationWaveTime_zero] using hField.axis t ht 0 le_rfl) ?_
    intro q ht hq hx
    obtain ⟨hW, hOne, hDeriv, hScalar, _⟩ := hResidual hControl n q ht hq hx
    refine ⟨⟨hW, hOne, hDeriv⟩, ?_⟩
    have hV : |V q - (n:ℝ)*(n+1)*(1+q.2^2*u q)/q.2^2| ≤ M := by
      by_cases ho : j.type = .odd
      · have hDegree : 2 ≤ j.degree := j.high (by rw [ho]; decide)
        have h₀ : j.degree ≠ 0 := by omega
        have h₁ : j.degree ≠ 1 := by omega
        have hOrder : n = j.degree := by simp [n, order, h₀, h₁]
        have hv : |v q| ≤ N := by
          simpa only [stationWaveTime_zero] using
            ((hControl.bounds q ht hq hx.le).2.2.2 0 (by omega)).2
        simpa only [V, stationScalarPotential, ite_eq_left ho, stationWavePotential, id_eq,
          hOrder, angular, add_sub_cancel_left] using hv.trans hNM
      · simpa only [V, stationScalarPotential, ite_eq_right ho, n] using
          hBounds.low q ht hq hx j (hj.resolve_left ho)
    have hEq : stationWaveResidual V (Y.scalar j) q = 0 := by
      simpa only [stationWaveTime_zero] using hField.equation q ht hq hx 0 le_rfl
    simpa only [Fintype.sum_unique] using hScalar V (Y.scalar j) hV hEq
  · intro m
    have hField := (Y.coupled m).1
    let A := stationPolarConnection C.P (D.bondi θ b) m.eigen
    let V := stationPolarPotential C.P (D.bondi θ b) m.eigen
    refine StationWardWave.ofMass (n := m.1.val) C.P.radius_pos hL hControl
      (fun i q ht hq hx => contDiffAt_pi.mp (hField.wave q ht hq hx).1 i) ?_ ?_
    · intro i t ht
      obtain ⟨hReg, hZero⟩ := hField.axis t ht
      exact ⟨contDiffAt_pi.mp hReg i, congrFun hZero i⟩
    · intro q ht hq hx
      obtain ⟨hW, hOne, hDeriv, _, hPolar⟩ := hResidual hControl m.1.val q ht hq hx
      obtain ⟨hA, hV⟩ := hBounds.high q ht hq hx m.eigen m.six
      obtain ⟨hReg, hEq⟩ := hField.wave q ht hq hx
      have hWeighted := hPolar m.six A V (Y.polar m) hA hV hReg hEq
      refine ⟨⟨hW, hOne, hDeriv⟩, ?_⟩
      have hEigen : 1 ≤ m.eigen := (by norm_num : (1:ℝ) ≤ 6).trans m.six
      exact (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ => sq_nonneg
        (stationWaveResidual (stationCapMass u m.1.val) (fun q => Y.polar m q i) q)) hEigen).trans
        hWeighted

end QG.Scalar.Measurements.Stations
