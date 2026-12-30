import QG.Scalar.Scattering.Collision.Mixed.MixedPacketEndpoint
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredAverage
import QG.Scalar.Scattering.Radial.RadialPrincipalValue

/-! Physical deflection for the smooth signed collision. The equality
of the total-momentum averages holds before narrowing the packet, so
the measured angular kernel uses the very same Stone groups as the
fixed-point equation at every positive mass. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel AnnularFrame Canonical.LogMass Canonical.CellFrame BoundedFibreKernel

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)
    {x : Realized c} {p : Packets x} (h : FullCollisionCoreBounds p (adjusted A D.adjustment))

private theorem weighted_inner (a b : ℝ) (U : UnitRestCoefficient →L[ℂ] UnitRestCoefficient)
    (v w : UnitRestCoefficient) :
    ⟪((a*b : ℝ) : ℂ) • v,U (((a*b : ℝ) : ℂ) • w)⟫_ℂ =
      (a^2 * b^2) • ⟪v,U w⟫_ℂ := by
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← Complex.coe_smul (a^2*b^2),smul_eq_mul,← mul_assoc,← pow_two,
    ← Complex.ofReal_pow,mul_pow]

set_option maxHeartbeats 1600000 in
private theorem crossing_integral (ϑ : Cutoff) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδm : δ < m/4) {u v : Angular} (hu : AngularTest u) (hv : AngularTest v) (s : ℝ × ℝ) :
    let B := h.mixedBandDiagonal (m+δ)
    let V := h.mixedBandCrossing (m+δ)
    let U (q : ℝ) := exp (q • (Complex.I • B))
    let w (P : Four) := ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2)
    ⟪V (U (s.2-1) (p.inject 2 (mixedTest m δ v))),
      h.fullBandEvolution (m+δ) (s.2-s.1) (V (U s.1 (p.inject 2 (mixedTest m δ u))))⟫_ℂ =
      ∫ P in futureCone, w P •
        fixedTotalMeasuredCrossing A c D.adjustment D.groups hu.1 hv.1 s P := by
  intro B V U w
  let floor := m/2/c.mass
  have hFloor : 0 < floor := div_pos (by positivity) (planck_pos c)
  let R := massCutRestSections x ϑ hFloor
  let J := R.toContinuousLinearMap.comp (massCutInput x floor)
  let y := V (U s.1 (p.inject 2 (mixedTest m δ u)))
  let z := V (U (s.2-1) (p.inject 2 (mixedTest m δ v)))
  let q := s.2-s.1
  let W : Op x.H := collision h.fullSignedRealization q
  obtain ⟨hyE,hyM,hy⟩ := D.ae_endpoint h ϑ hm hδ hδm hu s.1
  obtain ⟨_,hzM,hz⟩ := D.ae_endpoint h ϑ hm hδ hδm hv (s.2-1)
  have hW : massCut x floor (W y) = W y := by
    have hc := collision_charge h.fullSignedRealization_generator q _ (massEvent_measurable (c := c) floor) y
    change W (massCut x floor y) = massCut x floor (W y) at hc
    exact hc.symm.trans (congrArg W hyM)
  let Y : massCutFock x floor := ⟨W y,hW⟩
  let Z : massCutFock x floor := ⟨z,hzM⟩
  have hY : R Y = J (W y) := congrArg R (Subtype.ext hW.symm)
  have hZ : R Z = J z := congrArg R (Subtype.ext hzM.symm)
  let b := fixedTotalMeasuredCrossing A c D.adjustment D.groups hu.1 hv.1 s
  have hb : ContinuousOn b futureCone := continuousOn_fixedTotalMeasuredCrossing A c D.adjustment
    D.groups (D.solution.continuous _) D.column hu.1 hv.1 s
  have hr : Measurable (restWeight m δ) := by
    unfold restWeight
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  change ⟪z,h.fullBandEvolution (m+δ) q y⟫_ℂ = _
  have he : h.fullBandEvolution (m+δ) q y = W y := h.fullBandEvolution_eq_collision q hyE
  rw [he]
  refine massCut_inner_eq_restWeight_average x ϑ (m := m) (δ := δ) hFloor Y Z (b := b)
    ((hr.pow_const 2).aestronglyMeasurable.smul
      (hb.aestronglyMeasurable isOpen_futureCone.measurableSet)) ?_
  have hc := D.ae_collision h.fullSignedRealization_generator ϑ hFloor q y
  filter_upwards [hy,hz,hc] with t ht hz' hc'
  let P : futureCone := ⟨massVelocityTotal ϑ t,massVelocityTotal_future ϑ t⟩
  change J (W y) t = fixedTotalCrossingMiddle P P.property (D.groups P) s (J y t) at hc'
  change ⟪R Z t,R Y t⟫_ℂ = (velocityMassScale ϑ 0 t.1 ^ 2 * restWeight m δ P ^ 2) • b P
  let l (v : Angular) (hv : Continuous v) (r : ℝ) : UnitRestCoefficient :=
    columnPair angularPhase (fixedTotalDressedPhysicalMixedColumn A c D.adjustment.β
      (D.adjustment.smooth 0).continuousOn P r) (mixedChartSpinLp v hv P)
  let M := fixedTotalCrossingMiddle P P.property (D.groups P) s
  let r := ((velocityMassScale ϑ 0 t.1 * restWeight m δ P : ℝ) : ℂ)
  have hv' : R Z t = r • l v hv.1 (s.2-1) := by rw [hZ]; exact hz'
  have hu' : R Y t = M (r • l u hu.1 s.1) := by
    rw [hY,hc']
    exact congrArg M ht
  have hP : b P = ⟪l v hv.1 (s.2-1),M (l u hu.1 s.1)⟫_ℂ :=
    fixedTotalMeasuredCrossing_of_mem A c D.adjustment D.groups hu.1 hv.1 s P
  rw [hv',hu',hP]
  exact weighted_inner (velocityMassScale ϑ 0 t.1) (restWeight m δ P) M _ _

/-- The exact finite-radius packet identity of the full signed channel. -/
theorem packetFormula : D.PacketFormula h.fullSignedPackets := by
  intro m δ hm hδ hδm u v hu hv
  have hr := ((D.solution.preparation D.adjustment).2.2 p).2.2.1
  have htri := h.mixedTest_fullCollision_scalarTriangle hr le_rfl hm hδ hδm hu hv
  have hd := h.mixedBandDiagonal_mixedTest_normalizedAverage le_rfl hm hδ hδm hu hv
  have ha := fixedTotalMeasured_average A c D.adjustment D.groups (D.solution.continuous _)
    D.column hm hδ hδm hu hv
  let ϑ := radialCutoff c.mass (planck_pos c)
  dsimp only at htri ha
  rw [hd] at htri
  refine Eq.trans ?_ ha.symm
  rw [show (∫ s, (∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) •
        fixedTotalMeasuredCrossing A c D.adjustment D.groups hu.1 hv.1 s P)
        ∂mixedDuhamelMeasure) = _ from
    integral_congr_ae (ae_of_all _ fun s => (D.crossing_integral h ϑ hm hδ hδm hu hv s).symm)]
  exact (sub_eq_iff_eq_add.mp htri).trans (by rw [sub_eq_add_neg,add_comm])

/-- The measured law on the Fock realization selected by the full collision. -/
theorem physical_deflection :
    DeflectionLaw h.fullSignedPackets (adjusted A D.adjustment) :=
  D.deflectionLaw _ (D.packetFormula h)

/-- All four collision clauses of the canonical scattering witness hold
on this single realization with the prescribed ceilings and cutoffs. -/
theorem physical_collision :
    let B := adjusted A D.adjustment
    GeneratorLaw h.fullSignedPackets B true ∧ Ceilings h.fullSignedPackets B ∧
      Canonical.WindowSeparation B c ∧ DeflectionLaw h.fullSignedPackets B := by
  obtain ⟨hw,_,hp⟩ := D.solution.preparation D.adjustment
  exact ⟨h.fullSignedRealization_generator,(hp h.fullSignedPackets).1,hw,D.physical_deflection h⟩

end SmoothMixedCollision
end QG.Scalar.Scattering
