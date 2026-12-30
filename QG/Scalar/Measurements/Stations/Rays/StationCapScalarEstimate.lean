import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointBounds
import QG.Scalar.Measurements.Stations.Rays.StationScalarPairing
import QG.Scalar.Measurements.Stations.Rays.StationCapEstimate
import QG.Scalar.Measurements.Stations.Rays.StationCapResidual
import QG.Scalar.Measurements.Stations.Rays.StationCapSum

/-! Uniform comparison of the cut and cap energies for scalar master waves. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Scalar.Fields

set_option autoImplicit false

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-- A common constant controls both scalar energy comparisons on the cone. -/
theorem stationCapScalarEstimate {N M b : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hb : 0 < b) (hbN : b ≤ N) :
    ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ u v H),
      C.Bounds M → StationWaveControl b 0 N 0 u v →
      (∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, N⁻¹ ≤ deriv C.X s ∧ deriv C.X s ≤ N) →
      ∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 →
      ∀ (Y : QuotientPoint → ℝ) (G : ℝ → ℝ),
      StationWaveField b 0 0 (stationScalarPotential C.P (D.bondi θ b) u v j)
        Y (fun _ r => Y (b-r,r)) →
      (∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, Y (b-C.X s,C.X s) = G s) →
      let E := fun x => stationWaveDensity (stationCapMass u (order true j)) Y (0,x)
      let I := ∫ x in (0:ℝ)..b, E x
      let J := stationCapMode (C.P.realize hχ C.hz).B (order true j) G
      IntervalIntegrable E volume 0 b ∧ 0 ≤ I ∧ 0 ≤ J ∧ I ≤ K*J ∧ J ≤ K*I := by
  obtain ⟨K, hK, hCap⟩ := stationCapEstimate hN
  obtain ⟨L, hL, hResidual⟩ := stationCapResidual hN (hN.trans hNM)
  let A := Real.exp ((2*L+1)*b)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  refine ⟨K*A, one_le_mul_of_one_le_of_one_le hK hA, ?_⟩
  intro c x e χ hχ a τ p θ D B u v H C hBounds hControl hRate j hj Y G hY hg E I J
  let n := order true j
  have hn : 1 ≤ n := by
    by_cases h₀ : j.degree = 0
    · simp [n,order,h₀]
    · by_cases h₁ : j.degree = 1
      · simp [n,order,h₁]
      · have hDegree : 1 ≤ j.degree := by omega
        simpa only [n,order,Bool.true_eq, true_and, ite_eq_right h₀, ite_eq_right h₁] using hDegree
  let V := stationScalarPotential C.P (D.bondi θ b) u v j
  have hV (q : QuotientPoint) (ht : 0 ≤ q.1) (hd : q.1+q.2 ≤ b) (hr : 0 < q.2) :
      |V q - (n:ℝ)*(n+1)*(1+q.2^2*u q)/q.2^2| ≤ M := by
    by_cases ho : j.type = .odd
    · have hDegree : 2 ≤ j.degree := j.high (by rw [ho]; decide)
      have h₀ : j.degree ≠ 0 := by omega
      have h₁ : j.degree ≠ 1 := by omega
      have hOrder : n = j.degree := by simp [n,order,h₀,h₁]
      have hv : |v q| ≤ N := by
        simpa only [stationWaveTime_zero] using
          ((hControl.bounds q ht hd hr.le).2.2.2 0 (by omega)).2
      simpa only [V,stationScalarPotential,ite_eq_left ho,stationWavePotential,id_eq,hOrder,angular,
        add_sub_cancel_left] using hv.trans hNM
    · simpa only [V,stationScalarPotential,ite_eq_right ho,n] using
        hBounds.low q ht hd hr j (hj.resolve_left ho)
  have hLocal (q : QuotientPoint) (ht : 0 ≤ q.1) (hd : q.1+q.2 ≤ b) (hr : 0 < q.2) :=
    hResidual hControl n q ht hd hr
  have hEquation (q : QuotientPoint) (ht : 0 ≤ q.1) (hd : q.1+q.2 ≤ b) (hr : 0 < q.2) :
      stationWaveResidual V Y q = 0 := by
    simpa only [stationWaveTime_zero] using hY.equation q ht hd hr 0 le_rfl
  have hRim : C.X (C.P.realize hχ C.hz).B = b := by
    simpa only [sub_zero] using C.cone.rim
  obtain ⟨hCut,hFirst,hSecond⟩ := hCap (ι := Unit) (C := L) (n := n)
    hb hbN C.cone.length hL hn hControl C.cone.coord C.cone.smooth C.cone.tip hRim hRate
    (fun _ => Y) (fun _ => G)
    (fun q ht hd hr => ⟨(hLocal q ht hd hr).1,(hLocal q ht hd hr).2.1,(hLocal q ht hd hr).2.2.1⟩)
    (fun _ q ht hd hr => (hY.regular q ht hd hr).of_le (by norm_num))
    (fun _ t ht => by simpa only [stationWaveTime_zero] using hY.axis t ht 0 le_rfl)
    (fun q ht hd hr => by
      simpa only [Fintype.sum_unique] using
        (hLocal q ht hd hr).2.2.2.1 V Y (hV q ht hd hr) (hEquation q ht hd hr))
    (fun _ => hg)
  refine ⟨(hCut ()).1,(hCut ()).2,?_,?_,?_⟩
  · exact intervalIntegral.integral_nonneg_of_forall C.cone.length.le (fun _ => by positivity)
  · simpa only [Fintype.sum_unique,I,J,E,A,n,stationCapMode] using hFirst
  · simpa only [Fintype.sum_unique,I,J,E,A,n,stationCapMode] using hSecond

end QG.Scalar.Measurements.Stations
