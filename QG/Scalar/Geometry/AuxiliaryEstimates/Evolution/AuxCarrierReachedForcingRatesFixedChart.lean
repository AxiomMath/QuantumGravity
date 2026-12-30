import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTimeRateSup
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialRatePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

/-! Physical pointwise time and space rates on the fitted cutoff orbit.
The raw longitudinal rate price and the supplied high norm also price
the transverse rates by the same carrier scale. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private modeConjugateSymmetric_rate modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem exists_reducedCoefficient_nearZero_bound (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ z : ReducedComponent → ℝ, ‖z‖ < δ → ∀ k, ‖reducedCoefficient c k z‖ ≤ K := by
  classical
  let K₀ (k : ReducedCoefficient) := ‖reducedCoefficient c k 0‖ + 1
  have hK₀ k : 0 ≤ K₀ k := by dsimp [K₀]; positivity
  have hEach : ∀ᶠ z : ReducedComponent → ℝ in 𝓝 0, ∀ k, ‖reducedCoefficient c k z‖ < K₀ k := by
    apply eventually_all.mpr
    intro k
    exact (analyticAt_reducedCoefficient c k).continuousAt.norm.eventually
      (gt_mem_nhds (by dsimp [K₀]; linarith))
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp hEach
  let K := ∑ k, K₀ k
  refine ⟨δ,K,hδ,Finset.sum_nonneg fun k _ => hK₀ k,?_⟩
  intro z hz k
  exact ((hNear (by simpa only [mem_ball, dist_zero_right] using hz) k).le).trans
    (Finset.single_le_sum (fun l _ => hK₀ l) (Finset.mem_univ k))

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 6000 in
/-- On both time signs the low rate prices needed by the energy forcing
follow slice by slice. The cutoff threshold precedes the reached state,
and the constants precede the cutoff, carrier and high cap. -/
theorem exists_eventually_carrierReached_forcingRates_le_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∃ δ K C : ℝ, ∃ δF : ℝ≥0∞, 0 < δ ∧ 0 ≤ K ∧ 0 ≤ C ∧ 0 < δF ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {μ E : ℝ} {H : ℝ≥0∞}, 0 < μ → μ ≤ 1 → 0 ≤ E → H < ⊤ →
    K*(ε^10)⁻¹*E ≤ Q →
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n 0 θ x a u
    let w (k : ReducedRate) := u (.inr k)
    let v (k : ReducedRate) := cylinderCompressedField P M s n Q a u (.inr k)
    u.FourierReal → (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s Z → ‖Z‖ₑ < δF → ‖cylinderMassSource M s Z‖ ≤ 1/2 →
    (∀ θ x, ‖z θ x‖ < δ) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
    (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (w k) (l,ξ)) ≤ ENNReal.ofReal (E*μ)) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (w k)).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (w k))).re‖ ≤ G*Q*μ) →
    (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ C*Q*μ) ∧
    (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ C*Q*μ) := by
  obtain ⟨δ,L,hδ,hL,hCoe⟩ := exists_reducedCoefficient_nearZero_bound c
  obtain ⟨K,hK,hSpatial⟩ := exists_cylinderCutReadout_lowSpatialRatePrices
  let D := G+1
  let C := D + 1 + (Fintype.card Axis : ℝ) * (Fintype.card Index : ℝ) * (L*D) +
    (Fintype.card ReducedRate : ℝ)^2 * (L*G^2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDC : D ≤ C := by dsimp only [C]; nlinarith only [
    show 0 ≤ (Fintype.card Axis : ℝ) * (Fintype.card Index : ℝ) * (L*D) by positivity,
    show 0 ≤ (Fintype.card ReducedRate : ℝ)^2 * (L*G^2) by positivity]
  obtain ⟨δF,hδF,hDef⟩ := eventually_cylinderCompressedField_normalizedCharacteristicDefect_of_orderTen_fixed_chart P M s
  refine ⟨δ,K,C,δF,hδ,hK,hC,hδF,?_⟩
  intro ε hε hε₁ Q hQ μ E H hμ hμ₁ hE hH hPrice
  have hDef := hDef hε hε₁ Q hQ hH (ENNReal.ofReal_lt_top (r := E*μ)) hμ
  filter_upwards [hDef] with n hn
  intro a u Z z w v hu ha hP hZ hMass hNear hRad hHigh hRate hLow
  have hMass' : ‖cylinderMassSource M s Z‖ < 1 := hMass.trans_lt (by norm_num)
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hReadD (i : Axis) (k : ReducedRate) (θ : ℝ) (x : Space3) :
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n i (w k))).re‖ ≤ D*Q*μ := by
    by_cases hi : i = 2
    · subst i
      exact ((hLow k θ x).2).trans (by dsimp [D]; nlinarith only [mul_nonneg hQ₀ hμ.le])
    · rw [cylinderCutDerivative_transverse_eq_ordinary Q n i hi]
      rw [Real.norm_eq_abs]
      refine ((hSpatial hε hε₁ Q hQ n (w k) (mul_nonneg hE hμ.le) (hRate k) (x,θ)).2.1 i).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hPrice hμ.le).trans
        (by dsimp [D]; nlinarith only [hG,mul_nonneg hQ₀ hμ.le,mul_nonneg hG (mul_nonneg hQ₀ hμ.le)])
  refine ⟨fun i k θ x => ?_,?_⟩
  · have hd := hReadD i k θ x
    rw [cylinderCutReadout_apply, cylinderCut_cutDerivative] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hQ₀) hμ.le)
  rintro ⟨b,j⟩ θ x
  let θ' := θ + 0*x 2 - Q*x 2
  have hShift (f : ModeDensity) : evalMode Q f θ' x = evalMode 0 f θ x :=
    evalMode_change_carrier Q 0 θ x f
  let w' (k : ReducedRate) := (cylinderCutReadout n 0 θ x (w k)).re
  let m' (i : Axis) (k : Index) := (cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n i (w (k,j)))).re
  have hVal (k : ReducedComponent) :
      evalMode Q (sourceDensity s (Z k)) θ' x = (z θ x k : ℂ) := by
    rw [hShift]
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_configurationSources s n a ha u hu k) θ x
  have hW (k : ReducedRate) :
      evalMode Q (intersectionDensity s (sourceRate s n u k)) θ' x = (w' k : ℂ) := by
    have hw : w' k = (evalMode 0 (intersectionDensity s (sourceRate s n u k)) θ x).re := by
      change (cylinderCutReadout n 0 θ x (w k)).re = _
      rw [cylinderCutReadout_apply]
      exact congrArg Complex.re (evalMode_congr_ae 0 θ x (cylinderCutToRate_density s n (w k))).symm
    rw [hShift,hw]
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (w k) (hu _)) θ x
  have hDeriv (i : Axis) (k : Index) :
      evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (k,j))) θ' x = (m' i k : ℂ) := by
    let d := cylinderCutDerivative Q n i (w (k,j))
    have hd : cylinderRealityReflection d = d :=
      (cylinderRealityReflection_cutDerivative Q n i _).trans (congrArg (cylinderCutDerivative Q n i) (hu _))
    have hm : m' i k = (evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i (k,j))) θ x).re := by
      change (cylinderCutReadout n 0 θ x d).re = _
      rw [cylinderCutReadout_apply]
      exact congrArg Complex.re (evalMode_congr_ae 0 θ x (cylinderCutToRate_density s n d)).symm
    rw [hShift,hm]
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n d hd) θ x
  have hDefect : ‖(evalMode Q (fun l k => (v (0,j) -
      accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)) (l,k)) θ' x).re‖ ≤ μ := by
    rw [hShift,Real.norm_eq_abs]
    exact ((hn a u j hZ hMass hHigh hRate).2 (x,θ)).1
  have hTime := norm_evalMode_cylinderCompressedField_timeRate_le P M s n Q θ' x a u j
    (z θ x) w' m' hL (mul_nonneg hG hμ.le) hP hMass' (hRad θ x) hVal hW hDeriv
    (fun i k => hCoe _ (hNear θ x) (.inl (i,k))) (fun k l => hCoe _ (hNear θ x) (.inr (j,k,l)))
    (fun k => (hLow k θ x).1) (fun i k => hReadD i (k,j) θ x) hDefect b
  rw [hShift] at hTime
  have hProj : cylinderCut n (v (b,j)) = v (b,j) := by
    induction b using Fin.cases with
    | zero => exact (cylinderTimeBlock_inverse_projected n _ hMass' (cylinderBeforeDivision P M s n Q a u j)).1
    | succ i => exact cylinderCut_cutDerivative Q n i (w (0,j))
  rw [hProj]
  refine hTime.trans (max_le ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hQ₀) hμ.le
  · have hμQ : μ ≤ Q*μ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hμ.le
    have hμ₂ : μ^2 ≤ Q*μ := (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ.le :
      μ^2 ≤ μ).trans hμQ
    have hFin : 0 ≤ (Fintype.card ReducedRate : ℝ)^2 * L * G^2 := by positivity
    have hQuad := mul_le_mul_of_nonneg_left hμ₂ hFin
    have hNonneg : 0 ≤ D*Q*μ := by positivity
    dsimp only [C]
    nlinarith only [hμQ,hQuad,hNonneg]

end QG.Scalar.Geometry.AuxiliaryPrice
