import QG.Scalar.Scattering.Collision.Angular.SubleadingPacket
import QG.Scalar.Scattering.Collision.Angular.SubleadingRest
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketDynamics
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketTriangle
import QG.Scalar.Scattering.Radial.RadialPrincipalValue

/-! Narrowing the scalar packet matrix element of the installed collision. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel AnnularFrame Canonical.LogMass Canonical.CellFrame

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private occupationFubini_massCutRestSections
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMassSections
open private fockVelocityRest_eq_zero_iff from QG.Scalar.Scattering.Collision.Mixed.MixedPacketFibreGraph

private theorem ae_scalarTestRestSections {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    (hFloor : 0 < m/2/c.mass) {u : Angle → ℂ} (hu : symmetricAngle u)
    (v : massCutFock x (m/2/c.mass)) (hv : v.val = p.inject 2 (scalarTest m δ u)) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      massCutRestSections x ϑ hFloor v t =
        ((velocityMassScale ϑ 0 t.1 * restWeight m δ (massVelocityTotal ϑ t) : ℝ) : ℂ) •
          subleadingRest u := by
  let F := massCutRestSections x ϑ hFloor v
  have hpos (n : ℕ) : ∀ᵐ t ∂velocityMassBaseMeasure, 0 < n → F t n = 0 := by
    by_cases hn : 0 < n
    · have hwave : x.F.wave (2+n) v.val =ᵐ[volume] 0 := hv ▸
        p.others 2 (scalarTest m δ u) (scalarTest_ordered c hm hδ hδm hu) (2+n) (by omega)
      have hz := (fockVelocityRest_eq_zero_iff x ϑ n v.val).mpr hwave
      have hfub : occupationFubini velocityMassBaseMeasure F n = 0 := by
        rw [occupationFubini_massCutRestSections x ϑ hFloor v n,
          massCutCommonCoordinates_apply, hz, map_zero, map_zero]
        rfl
      exact ((ae_occupationFubini velocityMassBaseMeasure F n).symm.trans
        (Lp.eq_zero_iff_ae_eq_zero.mp hfub)).mono fun _ ht _ => ht
    · exact ae_of_all _ fun _ h => (hn h).elim
  filter_upwards [ae_all_iff.mpr hpos,
    ae_massCutRestSections_scalarTestInjection p ϑ hFloor hu v hv] with t ht hWave
  exact subleadingRest_unique hu _ (massVelocityTotal_future ϑ t) _ (F t) ht hWave

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

private def scalarTestFibrePair (s : ℝ) (u v : Angle → ℂ) (P : Four) : ℂ :=
  if hP : P ∈ futureCone then
    ⟪subleadingRest v, (fixedTotalRestGroup P hP (D.groups ⟨P,hP⟩)).U s (subleadingRest u)⟫_ℂ
  else 0

private theorem scalarTestFibrePair_of_mem (s : ℝ) (u v : Angle → ℂ) (P : futureCone) :
    D.scalarTestFibrePair s u v P =
      ⟪subleadingRest v, (fixedTotalRestGroup P P.property (D.groups P)).U s (subleadingRest u)⟫_ℂ := by
  simp only [scalarTestFibrePair, dite_eq_left P.property]

private theorem continuousOn_scalarTestFibrePair (s : ℝ) (u v : Angle → ℂ) :
    ContinuousOn (D.scalarTestFibrePair s u v) futureCone := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_const.inner
    (D.solution.continuous D.solution.contraction.fixedPoint s (subleadingRest u))).congr
      fun P => (D.scalarTestFibrePair_of_mem s u v P).symm

private theorem scalarTest_collision_eq_average {x : Realized c} {p : Packets x}
    (g : GeneratorLaw p (adjusted A D.adjustment) true) (s : ℝ)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    {u v : Angle → ℂ} (hu : symmetricAngle u) (hv : symmetricAngle v) :
    ⟪p.inject 2 (scalarTest m δ v), collision x s (p.inject 2 (scalarTest m δ u))⟫_ℂ =
      ∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) •
        D.scalarTestFibrePair s u v P := by
  let ϑ := radialCutoff c.mass (planck_pos c)
  let floor := m/2/c.mass
  have hFloor : 0 < floor := div_pos (by positivity) (planck_pos c)
  let R := massCutRestSections x ϑ hFloor
  let y := p.inject 2 (scalarTest m δ u)
  let z := p.inject 2 (scalarTest m δ v)
  let W := collision x s
  have hy : y ∈ massCutFock x floor := scalarTest_inject_mem_massCutFock p hm hδ hδm hu
  have hz : z ∈ massCutFock x floor := scalarTest_inject_mem_massCutFock p hm hδ hδm hv
  have hW : massCut x floor (W y) = W y := by
    have hc := collision_charge g s _ (massEvent_measurable (c := c) floor) y
    change W (massCut x floor y) = massCut x floor (W y) at hc
    exact hc.symm.trans (congrArg W hy)
  let Y : massCutFock x floor := ⟨y, hy⟩
  let Z : massCutFock x floor := ⟨z, hz⟩
  let WY : massCutFock x floor := ⟨W y, hW⟩
  let J := R.toContinuousLinearMap.comp (massCutInput x floor)
  have hY : R Y = J y := congrArg R (Subtype.ext (show massCut x floor y = y from hy).symm)
  have hWY : R WY = J (W y) := congrArg R (Subtype.ext hW.symm)
  have hr : Measurable (restWeight m δ) := by
    unfold restWeight
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  refine massCut_inner_eq_restWeight_average x ϑ (m := m) (δ := δ) hFloor WY Z
    ((hr.pow_const 2).aestronglyMeasurable.smul
      ((D.continuousOn_scalarTestFibrePair s u v).aestronglyMeasurable
        isOpen_futureCone.measurableSet)) ?_
  filter_upwards [D.ae_collision g ϑ hFloor s y,
    ae_scalarTestRestSections p ϑ hm hδ hδm hFloor hu Y rfl,
    ae_scalarTestRestSections p ϑ hm hδ hδm hFloor hv Z rfl] with t hc hU hV
  let P : futureCone := ⟨massVelocityTotal ϑ t, massVelocityTotal_future ϑ t⟩
  let M := (fixedTotalRestGroup P P.property (D.groups P)).U s
  let a := velocityMassScale ϑ 0 t.1
  let b := restWeight m δ P
  change J (W y) t = M (J y t) at hc
  change R Y t = ((a*b : ℝ) : ℂ) • subleadingRest u at hU
  change R Z t = ((a*b : ℝ) : ℂ) • subleadingRest v at hV
  change ⟪R Z t, R WY t⟫_ℂ = (a^2 * b^2) • D.scalarTestFibrePair s u v P
  rw [hV, hWY, hc, ← hY, hU, D.scalarTestFibrePair_of_mem]
  change ⟪((a*b : ℝ) : ℂ) • subleadingRest v, M (((a*b : ℝ) : ℂ) • subleadingRest u)⟫_ℂ =
    (a^2 * b^2) • ⟪subleadingRest v, M (subleadingRest u)⟫_ℂ
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← Complex.coe_smul (a^2*b^2), smul_eq_mul, ← mul_assoc, ← pow_two,
    ← Complex.ofReal_pow, mul_pow]

/-- The narrow scalar packets recover the fixed-total unit-rest collision
matrix element at their central invariant mass, for every signed time. -/
theorem tendsto_scalarTest_collision {x : Realized c} {p : Packets x}
    (g : GeneratorLaw p (adjusted A D.adjustment) true) {ξ : ℝ} (hξ : 0 < ξ)
    (s : ℝ) {u v : Angle → ℂ} (hu : symmetricAngle u) (hv : symmetricAngle v) :
    let m := c.mass * Real.sqrt ξ
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    Tendsto (fun δ => ⟪p.inject 2 (scalarTest m δ v),
      collision x s (p.inject 2 (scalarTest m δ u))⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪subleadingRest v, (fixedTotalRestGroup P P.property (D.groups P)).U s
        (subleadingRest u)⟫_ℂ) := by
  intro m P
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hP : (m, (0 : Space3)) ∈ futureCone := P.property
  let f := D.scalarTestFibrePair s u v
  have hf : ContinuousOn f futureCone := D.continuousOn_scalarTestFibrePair s u v
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_futureCone.mem_nhds hP)
  have hsub : Metric.closedBall (m, 0) (R / 2) ⊆ futureCone :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hi : IntegrableOn f (Metric.ball (m, 0) (R / 2)) volume :=
    ((hf.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have h := tendsto_restWeight_average hm (hf.continuousAt (isOpen_futureCone.mem_nhds hP))
    (half_pos hR) hi
  change Tendsto _ _ (𝓝 ⟪subleadingRest v,
    (fixedTotalRestGroup P P.property (D.groups P)).U s (subleadingRest u)⟫_ℂ)
  rw [← D.scalarTestFibrePair_of_mem s u v P]
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < m/4 by positivity)] with δ hδ
  exact (D.scalarTest_collision_eq_average g s hm hδ.1 hδ.2 hu hv).symm

end SmoothMixedCollision
end QG.Scalar.Scattering
