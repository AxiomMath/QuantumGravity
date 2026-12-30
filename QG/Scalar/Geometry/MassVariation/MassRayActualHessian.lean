import QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
import QG.Scalar.Geometry.MassVariation.MassRayPhysicalMultipliers
import QG.Scalar.Geometry.MassVariation.MassRayMultiplierTranslation

/-! Identify the operator and its translation orbit at each actual
radial continuation entrance. -/

noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped Topology ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.ScalarModel.BH

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

@[reducible] local instance actualHessNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance actualHessInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local instance actualHessCoeffFact (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

local instance actualHessThreeFact : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

open private fieldHessianCoefficient_gg_zero from QG.Scalar.Geometry.Dirichlet.PerturbPointwise
open private baseCoords_continuous flatValueCoordinates flatDet from QG.Scalar.Geometry.Dirichlet.PerturbNearby

/-- The coefficient entries of the true action Hessian at the selected
radial entrance as spatial Lebesgue equivalence classes. -/
def continuationCentreHessianCoefficients
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) : WeakHessianCoefficients :=
  fun i j => (continuation_centre_canonicalHessianKernel_memLp A t i j).toLp _

theorem continuationCentreHessianCoefficients_ae
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (i j : AuxiliaryJet) :
    (continuationCentreHessianCoefficients A t).kernel i j =ᵐ[volume]
      canonicalHessianKernel units (A.y t) (A.a t) i j :=
  (continuation_centre_canonicalHessianKernel_memLp A t i j).coeFn_toLp

/-- The existing weak inverse acts on the exact coefficient operator
at the radial entrance with its original inverse constant. -/
theorem continuationCentreHessian_inverse
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) :
    ∃ T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary,
      T.toContinuousLinearMap = weakHessianOperator (continuationCentreHessianCoefficients A t) ∧
      ∀ z, ‖T.symm z‖ ≤ C * ‖z‖ := by
  obtain ⟨_, hy, _, _, _, hstat, _⟩ := A.lift t
  exact weakHessianOperator_matches_entrance hstat hy hC _ (continuationCentreHessianCoefficients_ae A t)

private theorem continuationCentreValues_tendsto
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    Tendsto (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords)
      (Bornology.cobounded Space3) (𝓝 flatValueCoordinates) := by
  let ψ (x : Space3) := conf (A.D t) ‖x‖
  let a := A.a t
  let V (x : Space3) := baseDensityValues units (A.y t) a x
  obtain ⟨hscalar, _, _, hfield, _, hstat, _⟩ := A.lift t
  obtain ⟨hmetric, _, _, hψEnd⟩ := conformal_stationary_geometry hstat hscalar
    (fun x => (hfield x).1) (fun x => Real.sqrt_nonneg _)
  have hV (x : Space3) : (V x).coords = ((fun i j => ψ x ^ 4 * (1 : Mat3) i j), a.2.1 x, fun i => a.2.2 i x) := by
    change (((Energy.data (A.y t)).metric units (Energy.potentials a) x : Mat3), _, _) = _
    rw [Energy.metric_data, hmetric]
    rfl
  have hu := hstat.regular a.2.1 (by simp [a, auxFields])
  have hY (i : Axis) := hstat.regular (a.2.2 i) (by
    change a.2.2 i ∈ auxFields a
    exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  change Tendsto (fun x => (V x).coords) (Bornology.cobounded Space3) (𝓝 flatValueCoordinates)
  simp_rw [hV]
  have hm : Tendsto (fun x i j => ψ x ^ 4 * (1 : Mat3) i j) (Bornology.cobounded Space3)
      (𝓝 (1 : Mat3)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [one_pow, one_mul] using ((hψEnd.pow 4).mul_const ((1 : Mat3) i j))
  have he := hm.prodMk_nhds (hu.2.1.prodMk_nhds (tendsto_pi_nhds.mpr fun i => (hY i).2.1))
  have hflat : flatValueCoordinates = ((1 : Mat3),0,0) := by
    apply Prod.ext _ rfl
    funext i j
    simp only [flatValueCoordinates, kr]
  rw [hflat]
  exact he

private theorem continuationCentreKernel_gg_uniformContinuous
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (i j : AuxiliarySlot × Axis) :
    UniformContinuous (canonicalHessianKernel units (A.y t) (A.a t) (.inr i) (.inr j)) := by
  obtain ⟨_, hy, _, _, _, hstat, _⟩ := A.lift t
  obtain ⟨hV, _⟩ := baseCoords_continuous hstat hy
  let V (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let F (z : ValueCoordinates) :=
    fieldHessianCoefficient units (z,0) (Sum.inr i,Sum.inr j)
  have hF (z : ValueCoordinates) (hz : 0 < (DensityValues.ofCoords z).metric.det) :
      ContinuousAt F z :=
    (densityJetCoefficient_continuousAt_coords units (z,0) hz _ _).comp
      (f := fun v => (v,0)) (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨_, m, hm, hmargin⟩ := continuation_centre_value_margin A t
  have hp (x : Space3) : 0 < (DensityValues.ofCoords (V x)).metric.det :=
    hm.trans_le (hmargin x).2
  have he : canonicalHessianKernel units (A.y t) (A.a t) (.inr i) (.inr j) = F ∘ V := by
    funext x
    have hv' (z : DensityValues) : DensityValues.ofCoords z.coords = z := by cases z; rfl
    have hd' (z : DensityRates) : DensityRates.ofCoords z.coords = z := by cases z; rfl
    have h := fieldHessianCoefficient_gg_zero units (V x)
      (baseDensityRates units (A.y t) (A.a t) x).coords (hp x) i j
    simpa only [fieldHessianCoefficient, hv', hd', V, Function.comp_apply, F,
      canonicalHessianKernel] using h
  rw [he]
  have hc : Continuous (F ∘ V) := continuous_iff_continuousAt.mpr fun x =>
    (hF (V x) (hp x)).comp hV.continuousAt
  apply hc.uniformContinuous_of_tendsto_cocompact
  rw [← Metric.cobounded_eq_cocompact]
  exact (hF _ flatDet).tendsto.comp (continuationCentreValues_tendsto A t)

/-- Strong continuity of the actual translated wide Hessian
coefficients in their multiplier spaces, including the L∞ block. -/
theorem continuationCentreHessian_coefficientShift_continuous
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    Continuous (fun s => weakHessianCoefficientShift s (continuationCentreHessianCoefficients A t)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  rcases i with i | i <;> rcases j with j | j
  · have h32 : (1 : ℝ≥0∞) ≤ 3/2 := by
      rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
        (ENNReal.div_ne_top (by norm_num) (by norm_num))]
      norm_num [ENNReal.toReal_div]
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3/2) := ⟨h32⟩
    exact continuous_multiplierTranslate_of_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (continuationCentreHessianCoefficients A t (.inl i) (.inl j))
  · exact continuous_multiplierTranslate_of_ne_top (p := 3) (by norm_num)
      (continuationCentreHessianCoefficients A t (.inl i) (.inr j))
  · exact continuous_multiplierTranslate_of_ne_top (p := 3) (by norm_num)
      (continuationCentreHessianCoefficients A t (.inr i) (.inl j))
  · exact continuous_multiplierTranslate_top (continuationCentreHessianCoefficients A t (.inr i) (.inr j))
      (continuationCentreHessianCoefficients_ae A t _ _) (continuationCentreKernel_gg_uniformContinuous A t i j)

end QG.Scalar.Geometry.Dirichlet
