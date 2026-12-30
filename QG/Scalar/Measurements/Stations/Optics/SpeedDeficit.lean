import QG.Scalar.Measurements.Stations.Optics.SpeedTaylor
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimRadialJet
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredJointFace

/-! Identify the divided ADM speed at the vertex from the stationary
Newton expansion on positive radii. The resulting estimate holds on a
full space-time neighbourhood before the crossing and prior choices. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Geometry (EinsteinFlow)
open private completionProfile_compact from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {a b R : ℝ}

private theorem divided_at_rim (hχ : Completion χ)
    (hb : b ∈ Ioo 0 R) (hSupp : ∀ r > R, completionProfile χ r = 0)
    (z : Param → Label) (D : ∀ p, Canonical.Null.Diamond e b (z p))
    (A : ∀ p, PilotRadialADM (D p))
    (hLabel : ∀ᶠ p in 𝓝 ((0,a) : Param), z p = seedLabel c χ p)
    (hSphere : ∀ p, ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S)
    (Z : Param × Param → ℝ) (hZ : ContinuousAt Z ((0,a),(0,b)))
    (hEq : ∀ᶠ q in 𝓝 (((0,a),(0,b)) : Param × Param), 0 ≤ q.1.1 →
      incomingSpeed e (seedLabel c χ q.1) q.2 = 1 + q.1.1 * Z q) :
    Z ((0,a),(0,b)) = -10 * radialNewton χ a b := by
  have hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,a) : Param), Seed c χ p (z p) := by
    filter_upwards [hLabel.filter_mono nhdsWithin_le_nhds] with p hp
    rw [hp]
    exact seedLabel_spec c χ p
  obtain ⟨E,_,hE,_,hExp⟩ := rimDiamond_seed_speed_expansion hχ hb hSupp z D A hSeed
  have hp : Tendsto (fun u : ℝ => (u,a)) (𝓝[>] 0) (𝓝 (0,a)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have hpos : Tendsto (fun u : ℝ => (u,a)) (𝓝[>] 0)
      (𝓝[{p : Param | 0 < p.1}] (0,a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp,self_mem_nhdsWithin⟩
  have hq := hp.prodMk_nhds (tendsto_const_nhds (x := ((0,b) : Param)))
  have he : Tendsto (fun u : ℝ => -10 * radialNewton χ a b + u * E (u,a))
      (𝓝[>] 0) (𝓝 (-10 * radialNewton χ a b)) := by
    have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero,Function.comp_def] using
      ((hu.mul (hE.continuousAt.tendsto.comp hp)).const_add (-10 * radialNewton χ a b))
  apply tendsto_nhds_unique (hZ.tendsto.comp hq)
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hp.eventually hLabel,hpos.eventually hExp,
    hq.eventually hEq] with u hu hz hx hy
  obtain ⟨S,hA⟩ := hSphere (u,a)
  have hvel : (A (u,a)).lightSpeed (0,b) + (A (u,a)).shift (0,b) =
      incomingSpeed e (seedLabel c χ (u,a)) (0,b) := by
    rw [hA,← hz]
    rfl
  have hh : 1 + u * Z ((u,a),(0,b)) =
      1 + -10 * u * radialNewton χ a b + u^2 * E (u,a) :=
    (hy (le_of_lt hu)).symm.trans (hvel.symm.trans hx.1)
  change -10 * radialNewton χ a b + u * E (u,a) = Z ((u,a),(0,b))
  apply mul_left_cancel₀ (ne_of_gt (show 0 < u from hu))
  linear_combination -hh

private theorem divided_at_origin (hχ : Completion χ)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (Z : Param × Param → ℝ) (hZ : ∀ᶠ p in 𝓝 ((0,a),0), ContinuousAt Z p)
    (hEq : ∀ᶠ q in 𝓝 (((0,a),0) : Param × Param), 0 ≤ q.1.1 →
      incomingSpeed e (seedLabel c χ q.1) q.2 = 1 + q.1.1 * Z q) :
    Z ((0,a),0) = -10 * newtonCentre χ a := by
  obtain ⟨R₀,hR₀⟩ := (completionProfile_compact hχ).bddAbove
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hSupp (r : ℝ) (hr : R < r) : completionProfile χ r = 0 := by
    by_contra hh
    exact ((le_max_left _ _).trans_lt hr).not_ge (hR₀ (subset_tsupport _ hh))
  obtain ⟨δ,hδ,hCore⟩ := completionProfile_core hχ
  have ht : Tendsto (fun b : ℝ => (((0,a),(0,b)) : Param × Param))
      (𝓝[>] 0) (𝓝 ((0,a),0)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousWithinAt
  let f := fun b : ℝ => -10 * (newtonCentre χ a - b^2/6 + a*b^4/10 - a^2*b^6/42)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (-10 * newtonCentre χ a)) := by
    have h : Continuous f := by unfold f; fun_prop
    simpa [f,ContinuousWithinAt] using
      (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  apply tendsto_nhds_unique (hZ.self_of_nhds.tendsto.comp ht)
  refine hf.congr' ?_
  filter_upwards [ht.eventually hZ,ht.eventually (eventually_eventually_nhds.mpr hEq),
    Ioo_mem_nhdsGT hR,Ioo_mem_nhdsGT hδ,
    seedRegistered_eventually_jointFaces e G hFlow hLift hχ a zero_lt_one]
    with b hz he hb hb' hfam
  obtain ⟨_,_,_,_,V,hV,hv,z,D,A,_,_,_,_,hLabel,hSphere,_⟩ := hfam
  have hl : ∀ᶠ p in 𝓝 ((0,a) : Param), z p = seedLabel c χ p :=
    Filter.Eventually.mono (hV.mem_nhds hv) hLabel
  have h := divided_at_rim hχ hb hSupp z D A hl hSphere Z hz he
  rw [radialNewton_core hχ a hb.1 (fun r hr =>
    hCore r ⟨(neg_lt_zero.mpr hδ).trans_le hr.1,hr.2.trans_lt hb'.2⟩)] at h
  exact h.symm

/-- A single positive deficit per unit strength throughout the small
crossing strip. The strength interval is chosen before the prior radius. -/
theorem incomingSpeed_deficit (hχ : Completion χ)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ d > (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∀ᶠ θ in 𝓝[{p : Param | 0 < p.1}] ((0,a) : Param),
        ∀ t ∈ Icc 0 (2*b), ∀ r ∈ Icc 0 b,
          incomingSpeed e (seedLabel c χ θ) (t,r) ≤ 1 - d * θ.1 := by
  have hA : 0 < newtonCentre χ 0 := by
    simpa only [newtonCentre_moments hχ,mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero] using completionMoment_pos hχ 1
  filter_upwards [((newtonCentre_hasDerivAt hχ 0).continuousAt.eventually
    (Ioi_mem_nhds hA)).filter_mono nhdsWithin_le_nhds] with a ha
  let d := 5 * newtonCentre χ a
  have hd : 0 < d := mul_pos (by norm_num) ha
  obtain ⟨Z,hZ,hEq⟩ := incomingSpeed_strength_extension G hFlow hLift χ a
  have h0 := divided_at_origin hχ G hFlow hLift Z hZ hEq
  have hNeg : Z ((0,a),0) < -d := by unfold d; linarith [show 0 < newtonCentre χ a from ha]
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (hEq.and (hZ.self_of_nhds.eventually (Iio_mem_nhds hNeg)))
  refine ⟨d,hd,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with b hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)]
    with θ hθ hsmall
  intro t ht r hr
  have ht' : dist (t,r) (0 : Param) < ε := by
    rw [Prod.dist_eq,max_lt_iff]
    change dist t 0 < ε ∧ dist r 0 < ε
    rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg ht.1,abs_of_nonneg hr.1]
    constructor <;> linarith [hb.2,ht.2,hr.2]
  obtain ⟨hvel,hz⟩ := h (y := (θ,(t,r))) (by rw [Prod.dist_eq]; exact max_lt hsmall ht')
  rw [hvel (le_of_lt hθ)]
  have := mul_le_mul_of_nonneg_left (le_of_lt (show Z (θ,t,r) < -d from hz)) (le_of_lt hθ)
  linarith

end QG.Scalar.Measurements.Stations
