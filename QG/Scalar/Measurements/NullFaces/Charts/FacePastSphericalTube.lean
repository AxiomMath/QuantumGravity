import QG.Scalar.Measurements.NullFaces.Charts.FacePastADMReference
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeParity

/-! The reflected ADM tube of the spherical singleton. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open NativePilotAdmission PilotGrazingNewtonMargin
open QG.Canonical.BH.FractionSymbol
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private upper_components_smooth from QG.Scalar.Measurements.NullFaces.Charts.FacePastADMReference
open private axisFlip axisFlip_apply axisFlip_radialPoint from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}

/-- Spherical reduced fields of the original singleton restart. The TT
position block vanishes, the two scalar auxiliaries are invariant, and
the shift is an equivariant vector field. -/
structure FacePastSphericalFields (D : Canonical.Null.Diamond e b z) : Prop where
  position_zero : ∀ t ∈ D.slab, ∀ (i j : Axis) (y : Space3),
    position (Canonical.segment e [(z,0)] 0 t) (tt i j) y = 0
  conformal_invariant : ∀ t ∈ D.slab, ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3),
    let a := e.lift (Canonical.segment e [(z,0)] 0 t)
    a.1.1 (U y) = a.1.1 y
  lapse_invariant : ∀ t ∈ D.slab, ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3),
    let a := e.lift (Canonical.segment e [(z,0)] 0 t)
    a.2.1 (U y) = a.2.1 y
  shift_equivariant : ∀ t ∈ D.slab, ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3),
    let a := e.lift (Canonical.segment e [(z,0)] 0 t)
    (WithLp.toLp 2 (fun i : Axis => a.2.2 i (U y)) : Space3) =
      U (WithLp.toLp 2 (fun i : Axis => a.2.2 i y))

private def singletonConformal (e : QG.Canonical.Background x) (z : Label) (p : ℝ × ℝ) : ℝ :=
  1 + (e.lift (Canonical.segment e [(z,0)] 0 p.1)).1.1 (radialPoint p.2)

private def singletonPsi (e : QG.Canonical.Background x) (z : Label) (p : ℝ × ℝ) : ℝ :=
  singletonConformal e z p ^ ((4 : ℝ)⁻¹)

private def singletonLapse (e : QG.Canonical.Background x) (z : Label) (p : ℝ × ℝ) : ℝ :=
  1 + (e.lift (Canonical.segment e [(z,0)] 0 p.1)).2.1 (radialPoint p.2)

private def singletonShift (e : QG.Canonical.Background x) (z : Label) (p : ℝ × ℝ) : ℝ :=
  (e.lift (Canonical.segment e [(z,0)] 0 p.1)).2.2 0 (radialPoint p.2)

private theorem singleton_spatial_block (S : FacePastSphericalFields D)
    {t : ℝ} (ht : t ∈ D.slab) (y : Space3) :
    let w := Canonical.segment e [(z,0)] 0 t
    spatialMetric c w (e.lift w) y = (1 + (e.lift w).1.1 y) • (1 : Mat3) := by
  ext i j
  simp [spatialMetric, S.position_zero t ht i j y, kr, Matrix.one_apply]

private theorem singleton_margins (S : FacePastSphericalFields D)
    (p : ℝ × ℝ) (hp : p ∈ D.slab ×ˢ (univ : Set ℝ)) :
    0 < singletonConformal e z p ∧ 0 < singletonLapse e z p := by
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date hp.1
  obtain ⟨hb,hs,_⟩ :=
    (e.evolution _ d hy hsize hd).1.2 p.1 (abs_le.mp ht)
  let w := Canonical.segment e [(z,0)] 0 p.1
  have h := ((e.constrained w hb hs).1.margins (radialPoint p.2))
  refine ⟨?_,h.2.1⟩
  have hpos := h.1
  rw [singleton_spatial_block S hp.1] at hpos
  simpa [singletonConformal] using hpos.diag_pos (i := (0 : Axis))

private theorem singleton_profiles_smooth (S : FacePastSphericalFields D) :
    ContDiffOn ℝ 4 (singletonPsi e z) (D.slab ×ˢ univ) ∧
      ContDiffOn ℝ 4 (singletonLapse e z) (D.slab ×ˢ univ) ∧
      ContDiffOn ℝ 4 (singletonShift e z) (D.slab ×ˢ univ) := by
  have hLocal (p : ℝ × ℝ) (hp : p ∈ D.slab ×ˢ (univ : Set ℝ)) :
      ContDiffAt ℝ 4 (singletonConformal e z) p ∧
        ContDiffAt ℝ 4 (singletonLapse e z) p ∧
        ContDiffAt ℝ 4 (singletonShift e z) p := by
    obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date hp.1
    obtain ⟨J,hJ,hCover,hSmooth⟩ := (e.regularSlices _ d hy hsize hd).smooth
    let line : ℝ × ℝ → Four := fun p => (p.1,radialPoint p.2)
    have hLine : ContDiffAt ℝ 4 line p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.smul contDiffAt_const)
    have hJp : J ×ˢ (univ : Set Space3) ∈ 𝓝 (line p) :=
      (hJ.prod isOpen_univ).mem_nhds ⟨hCover (abs_le.mp ht),mem_univ _⟩
    refine ⟨?_,?_,?_⟩
    · exact contDiffAt_const.add
        (((hSmooth.conformal.of_le (by simp)).contDiffAt hJp).comp p hLine)
    · exact contDiffAt_const.add
        (((hSmooth.lapse.of_le (by simp)).contDiffAt hJp).comp p hLine)
    · exact (((hSmooth.shift 0).of_le (by simp)).contDiffAt hJp).comp p hLine
  have hBase : ContDiffOn ℝ 4 (singletonConformal e z) (D.slab ×ˢ univ) :=
    fun p hp => (hLocal p hp).1.contDiffWithinAt
  exact ⟨hBase.rpow_const_of_ne (fun p hp => (singleton_margins S p hp).1.ne'),
    fun p hp => (hLocal p hp).2.1.contDiffWithinAt,
    fun p hp => (hLocal p hp).2.2.contDiffWithinAt⟩

private theorem spherical_shift_axis (V : Space3 → Space3)
    (hV : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) y, V (U y) = U (V y))
    (r : ℝ) : V (radialPoint r) = V (radialPoint r) 0 • axis 0 := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [PiLp.smul_apply, axis]
  · have h := congrArg (fun w : Space3 => w i) (hV (axisFlip i) (radialPoint r))
    rw [axisFlip_radialPoint hi, axisFlip_apply, ite_eq_left rfl] at h
    simp [PiLp.smul_apply, axis, Ne.symm hi]
    linarith

private theorem singleton_metric (S : FacePastSphericalFields D) (t : ℝ) (y : Space3)
    (ht : t ∈ D.slab) (hr : 0 < ‖y‖) :
    D.g (t,y) = pilotRadialADM (singletonPsi e z (t,‖y‖))
      (singletonLapse e z (t,‖y‖)) (singletonShift e z (t,‖y‖))
      (grazingUnitRadius y) := by
  let w := Canonical.segment e [(z,0)] 0 t
  let a := e.lift w
  let V (y : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => a.2.2 i y)
  let n := grazingUnitRadius y
  let r := ‖y‖
  have hn : ‖n‖ = 1 := by
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_cancel₀ hr.ne']
  let U := (ℝ ∙ (axis 0 - n))ᗮ.reflection
  have hU : U (axis 0) = n := Submodule.reflection_sub (by simp [axis, hn])
  have hUy : U (radialPoint r) = y := by
    rw [radialPoint, map_smul, hU]
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hV := spherical_shift_axis V (S.shift_equivariant t ht) r
  have hShift : V y = singletonShift e z (t,r) • n := by
    rw [← hUy, show V (U (radialPoint r)) = U (V (radialPoint r)) from
      S.shift_equivariant t ht U (radialPoint r), hV, map_smul, hU]
    rfl
  have hConf : 1 + a.1.1 y = singletonConformal e z (t,r) := by
    rw [← hUy, show a.1.1 (U (radialPoint r)) = a.1.1 (radialPoint r) from
      S.conformal_invariant t ht U (radialPoint r)]
    rfl
  have hLapse : 1 + a.2.1 y = singletonLapse e z (t,r) := by
    rw [← hUy, show a.2.1 (U (radialPoint r)) = a.2.1 (radialPoint r) from
      S.lapse_invariant t ht U (radialPoint r)]
    rfl
  have hPsi : singletonPsi e z (t,r) ^ 4 = singletonConformal e z (t,r) :=
    Real.rpow_inv_natCast_pow (n := 4) (singleton_margins S (t,r) ⟨ht,mem_univ _⟩).1.le
      (by decide)
  change assemble (spatialMetric c w a y) (1 + a.2.1 y) (fun i => V y i) = _
  rw [singleton_spatial_block S ht y, hConf, hLapse, hShift, pilotRadialADM, hPsi]
  rfl

/-- The ADM coefficients read on the signed first axis of the original
singleton, throughout the open regular time slab. -/
def facePast_sphericalADM (S : FacePastSphericalFields D) : PilotRadialADM D where
  region := D.slab ×ˢ univ
  open_region := D.regular.1.prod isOpen_univ
  rim_mem := ⟨D.regular.2.1
    ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩,mem_univ _⟩
  ψ := singletonPsi e z
  lapse := singletonLapse e z
  shift := singletonShift e z
  ψ_pos p hp := Real.rpow_pos_of_pos (singleton_margins S p hp).1 _
  lapse_pos p hp := (singleton_margins S p hp).2
  ψ_smooth := (singleton_profiles_smooth S).1.of_le (by decide)
  lapse_smooth := (singleton_profiles_smooth S).2.1.of_le (by decide)
  shift_smooth := (singleton_profiles_smooth S).2.2.of_le (by decide)
  metric t y hp hr := singleton_metric S t y hp.1 hr

private theorem seed_metric_reflection {χ : Test} {p : Param} (hz : Seed c χ p z)
    (q : Four) (hq : q.1 ∈ D.slab) (v : Four) :
    metricPair (D.g (reflectADML q)) (-reflectADML v) (-reflectADML v) =
      metricPair (D.g q) v v :=
  rimSeed_diamond_metricDateParity hz hq q.2 v

private theorem reflected_upper_dates (hTip : D.past = -D.future)
    {s : ℝ} (hs : s ∈ Icc 0 D.rim) :
    -pilotBondiTime D s ∈ Icc D.past 0 := by
  let f (s : ℝ) := -pilotBondiTime D s
  have h0 : f 0 = D.past :=
    (congrArg (fun q : QuotientPoint => -q.1) D.ends.2.2.1).trans hTip.symm
  have h1 : f D.rim = 0 := by
    change -(D.q (0,D.rim)).1 = 0
    rw [D.ends.2.2.2]
    exact neg_zero
  have hMono : StrictMonoOn f (Icc 0 D.rim) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => ((upper_components_smooth hu 1).1.neg).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    have h := (D.upper.oriented (0,u) (D.chart.2.1 (Ioo_subset_Ioc_self hu))).2.2
    have hDate : HasDerivAt f (-deriv (pilotBondiTime D) u) u :=
      ((upper_components_smooth (Ioo_subset_Icc_self hu) 1).1.differentiableAt
        one_ne_zero).hasDerivAt.neg
    rw [hDate.deriv]
    exact neg_pos.mpr h
  have hRim := D.regular.2.2.2.2.2.1
  exact ⟨h0 ▸ hMono.monotoneOn ⟨le_rfl,hRim.le⟩ hs hs.1,
    h1 ▸ hMono.monotoneOn hs ⟨hRim.le,le_rfl⟩ hs.2⟩

/-- The reflected tube contains the original closed arc and its time
reflection. Its coefficient parity comes from the seed time symmetry. -/
def facePast_sphericalReflectedTube (S : FacePastSphericalFields D)
    {χ : Test} {p : Param} (hz : Seed c χ p z) : FacePastReflectedTube D := by
  let A := facePast_sphericalADM S
  have hUpper (s : ℝ) (hs : s ∈ Icc 0 D.rim) :
      (pilotBondiTime D s,pilotBondiRadius D s) ∈ A.region := by
    refine ⟨?_,mem_univ _⟩
    rcases hs.1.eq_or_lt with he | h
    · subst s
      change (D.q (0,0)).1 ∈ D.slab
      rw [D.ends.2.2.1]
      exact D.regular.2.1 ⟨D.regular.2.2.1.le.trans D.regular.2.2.2.1.le,le_rfl⟩
    · exact (D.upper.oriented (0,s) (D.chart.2.1 ⟨h,hs.2⟩)).1
  have hTip : D.past = -D.future :=
    facePast_tip_eq_neg_future (fun q hq _ v => seed_metric_reflection hz q hq v)
  have hLower (s : ℝ) (hs : s ∈ Icc 0 D.rim) :
      (-pilotBondiTime D s,pilotBondiRadius D s) ∈ A.region := by
    have h := reflected_upper_dates hTip hs
    exact ⟨D.regular.2.1 ⟨h.1,h.2.trans D.regular.2.2.2.1.le⟩,mem_univ _⟩
  obtain ⟨hΨ,hN,hV⟩ := singleton_profiles_smooth S
  refine ⟨A,hΨ,hN,hV,hUpper,hLower,?_⟩
  intro s hs
  have hu := hUpper s (Ioc_subset_Icc_self hs)
  have hl := hLower s (Ioc_subset_Icc_self hs)
  exact rimSeed_radialDateParity hz A hu.1
    (D.upper.oriented (0,s) (D.chart.2.1 hs)).2.1 hu hl

/-- The original seed diamond admits the canonical outgoing areal chart,
with its literal Bondi rim, under the singleton spherical field premises. -/
theorem facePast_canonicalArealChart_of_sphericalSeed (S : FacePastSphericalFields D)
    {χ : Test} {p : Param} (hz : Seed c χ p z) :
    ∃ G : FaceCanonicalPastArealChart D, G.rim = D.rim :=
  facePast_canonicalArealChart_of_reflection (facePast_sphericalReflectedTube S hz)
    (fun q hq _ v => seed_metric_reflection hz q hq v)

end QG.Scalar.Laboratory
