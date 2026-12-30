import QG.Scalar.Measurements.Stations.Ward.StationWardSkewStrip
import QG.Scalar.Measurements.Stations.Ward.StationWardList
import QG.Scalar.Measurements.Stations.Ward.StationWardScalarColumn
import QG.Scalar.Measurements.Stations.Ward.StationWardSkewSum

/-! Observation and compact-test estimates for finite lists of station waves. -/

noncomputable section

open MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private angularSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

theorem StationWardStrip.lists {s l t r d b N M : ℝ}
    (U : StationWardStrip s l t r d b) (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∃ K > (0:ℝ), ∃ L > (0:ℝ),
    ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ u v H),
    C.Bounds M → StationWaveControl b 0 N 0 u v →
    ∀ {W : Profile} (Y : StationCapField C W) (S : Finset ModeIndex) (P : Finset StationPolarIndex),
    (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
    Y.wardInitial S P t ≤ K * Y.wardTimeNormSq S P s l d ∧
    ∀ {G : Profile} (T : StationCapField C G),
      (∀ j ∈ S, ∀ x ∈ Ioo t b, T.scalar j (0,x) = 0 ∧ angularSliceDeriv (T.scalar j) (0,x) = 0) →
      (∀ m ∈ P, ∀ x ∈ Ioo t b, T.polar m (0,x) = 0 ∧ fderiv ℝ (T.polar m) (0,x) (1,0) = 0) →
      (Y.form T S P)^2 ≤ L * T.wardInitial S P b * Y.wardValueNormSq S P s l r := by
  have hM := hN.trans hNM
  obtain ⟨_, _, _, _, _, hr, _⟩ := U.geometry
  obtain ⟨C₀, hC₀, hModes⟩ := stationWardModes hN hNM
  obtain ⟨K, hK, hObserve⟩ := U.observe hC₀
  obtain ⟨L, hL, hSkew⟩ := U.skew C₀ hM
  refine ⟨K, hK, L, hL, ?_⟩
  intro c x e χ hχ a τ p θ D B u v H C hBounds hControl W Y S P hOrd
  obtain ⟨hYScalar, hYPolar⟩ := hModes C hBounds hControl Y
  constructor
  · unfold StationCapField.wardInitial StationCapField.wardTimeNormSq
    simp only [mul_add, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun j hj => hObserve (hYScalar j (hOrd j hj)))
      (Finset.sum_le_sum fun m _ => hObserve (hYPolar m))
  intro G T hScalarSupport hPolarSupport
  obtain ⟨hTScalar, hTPolar⟩ := hModes C hBounds hControl T
  apply Y.wardSkewSum T S P U.window hr hL
  · intro j hj
    have hYMode := hYScalar j (hOrd j hj)
    have hTMode := hTScalar j (hOrd j hj)
    have hYField := (Y.ordinary j (hOrd j hj)).1
    have hTField := (T.ordinary j (hOrd j hj)).1
    let A : QuotientPoint → Matrix Unit Unit ℝ := fun _ => 0
    let V : QuotientPoint → Matrix Unit Unit ℝ := fun q _ _ =>
      stationScalarPotential C.P (D.bondi θ b) u v j q
    let X : QuotientPoint → Unit → ℝ := fun q _ => Y.scalar j q
    let Z : QuotientPoint → Unit → ℝ := fun q _ => T.scalar j q
    have hEquation q (hq : q ∈ seedMasterGraphTriangle 1 b) (hx : 0 < q.2) :
        ContDiffAt ℝ 1 A q ∧ ‖A q‖ ≤ M ∧ (A q)ᵀ = -A q ∧
          V q - (V q)ᵀ = (2:ℝ) • fderiv ℝ A q (-1,1) ∧
          stationPolarOperator A V Z q = 0 ∧ stationPolarOperator A V X q = 0 := by
      obtain ⟨ht, hq'⟩ := stationWaveBall_mem hq
      have hY₂ : ContDiffAt ℝ 2 (Y.scalar j) q :=
        (hYField.regular q ht hq' hx).of_le (by norm_num)
      have hT₂ : ContDiffAt ℝ 2 (T.scalar j) q :=
        (hTField.regular q ht hq' hx).of_le (by norm_num)
      have hYeq := hYField.equation q ht hq' hx 0 le_rfl
      have hTeq := hTField.equation q ht hq' hx 0 le_rfl
      rw [stationWaveTime_zero] at hYeq hTeq
      refine ⟨contDiffAt_const, ?_, ?_, ?_,
        stationWardScalarColumn hT₂ hTeq, stationWardScalarColumn hY₂ hYeq⟩
      · simpa only [A, norm_zero] using zero_le_one.trans hM
      · simp [A]
      · have hSymm : (V q)ᵀ = V q := rfl
        simp [hSymm, A]
    refine ⟨(hTMode.initial hTMode.radius le_rfl).2, ?_⟩
    have hAt (z : ℝ) (hz : z ∈ Ioo 0 b) : (0:ℝ)+z ≤ b := by
      simpa only [zero_add] using hz.2.le
    rw [stationWardScalarForm (Y := Y.scalar j) (T := T.scalar j) hYMode.radius
      (fun z hz => (hYField.regular (0,z) le_rfl (hAt z hz) hz.1).of_le (by norm_num))
      (fun z hz => (hTField.regular (0,z) le_rfl (hAt z hz) hz.1).of_le (by norm_num))]
    exact hSkew (A := A) (V := V) (T := Z) (Y := X) hTMode hYMode hEquation
      (fun _ z hz => hScalarSupport j hj z hz)
  · intro m hm
    have hYMode := hYPolar m
    have hTMode := hTPolar m
    have hYField := (Y.coupled m).1
    have hTField := (T.coupled m).1
    let A := stationPolarConnection C.P (D.bondi θ b) m.eigen
    let V := stationPolarPotential C.P (D.bondi θ b) m.eigen
    have ha : (2:ℝ) < m.eigen := (by norm_num : (2:ℝ) < 6).trans_le m.six
    have hah : 1 ≤ m.eigen := (by norm_num : (1:ℝ) ≤ 6).trans m.six
    have hEquation q (hq : q ∈ seedMasterGraphTriangle 1 b) (hx : 0 < q.2) :
        ContDiffAt ℝ 1 A q ∧ ‖A q‖ ≤ M ∧ (A q)ᵀ = -A q ∧
          V q - (V q)ᵀ = (2:ℝ) • fderiv ℝ A q (-1,1) ∧
          stationPolarOperator A V (T.polar m) q = 0 ∧
          stationPolarOperator A V (Y.polar m) q = 0 := by
      obtain ⟨ht, hq'⟩ := stationWaveBall_mem hq
      obtain ⟨_, hTranspose, hSymm⟩ := C.chart.polarSymmetry hχ C.hz ha ht hq' hx
      exact ⟨C.chart.polarConnectionRegular hχ C.hz ha ht hq' hx,
        ((hBounds.high q ht hq' hx m.eigen m.six).1).trans
          (div_le_self (zero_le_one.trans hM) hah),
        hTranspose, hSymm, (hTField.wave q ht hq' hx).2, (hYField.wave q ht hq' hx).2⟩
    refine ⟨(hTMode.initial hTMode.radius le_rfl).2, ?_⟩
    refine hSkew (A := A) (V := V) hTMode hYMode hEquation ?_
    intro i z hz
    obtain ⟨hValue, hTime⟩ := hPolarSupport m hm z hz
    have hz' : (0:ℝ)+z ≤ b := by simpa only [zero_add] using hz.2.le
    have hDiff := ((hTField.wave (0,z) le_rfl hz' (U.inner.trans hz.1)).1).differentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)
    refine ⟨congrFun hValue i, ?_⟩
    rw [angularSliceDeriv_eq (differentiableAt_pi.mp hDiff i), fderiv_apply hDiff i]
    exact congrFun hTime i

end QG.Scalar.Measurements.Stations
