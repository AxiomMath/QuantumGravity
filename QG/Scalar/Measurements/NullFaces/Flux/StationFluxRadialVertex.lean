import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngular

/-! Uniform bounds through the vertex from the actual polar gauge germs. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond polarGauge)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFlux_line_hasDerivAt from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularRadial
open private stationFluxScaledScalar stationFluxScaledShear
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut

set_option autoImplicit false
set_option maxHeartbeats 1200000

local instance stationFluxVertexCompact : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem stationFlux_vertex_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ B : ℝ} (hδ : 0 < δ) {F G : ℝ × Space3 → E}
    (hF : ∀ t ∈ Ioc 0 B, ∀ n : Angle, ContDiffAt ℝ 2 F (t,n.val))
    (hG : ∀ n : Angle, ContDiffAt ℝ 2 G (0,n.val))
    (hEq : ∀ t ∈ Ioo 0 δ, ∀ n : Angle, G (t,n.val) = F (t,n.val)) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Ioc 0 B, ∀ n : Angle,
      ‖F (t,n.val)‖ ≤ M ∧ ‖deriv (fun s => F (s,n.val)) t‖ ≤ M := by
  let atAngle (p : Angle × ℝ) : ℝ × Space3 := (p.2,p.1.val)
  have hAngle : Continuous atAngle :=
    continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  let jet (H : ℝ × Space3 → E) (p : ℝ × Space3) := (H p, fderiv ℝ H p (1,0))
  let J (p : Angle × ℝ) := if p.2 = 0 then jet G (atAngle p) else jet F (atAngle p)
  have hJet (H : ℝ × Space3 → E) {p : Angle × ℝ} (h : ContDiffAt ℝ 2 H (atAngle p)) :
      ContinuousAt (fun q => jet H (atAngle q)) p :=
    (h.continuousAt.prodMk ((h.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const)).comp (f := atAngle) hAngle.continuousAt
  have hCont : ContinuousOn J (univ ×ˢ Icc (0 : ℝ) B) := by
    rintro ⟨n,t⟩ hp
    by_cases ht : t = 0
    · subst t
      have hNear : ∀ᶠ p : Angle × ℝ in 𝓝 (n,0), p.2 < δ :=
        continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hδ)
      have hGNear : ∀ᶠ p : Angle × ℝ in 𝓝 (n,0), ContDiffAt ℝ 2 G (atAngle p) :=
        hAngle.continuousAt.tendsto.eventually ((hG n).eventually (by norm_num))
      apply (hJet G (hG n)).continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, hGNear.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with p hp' hPG hpS
        rcases (show 0 ≤ p.2 from hpS.2.1).eq_or_lt with he | hl
        · simp [J,he.symm]
        · have hP : p.2 ∈ Ioo 0 δ := ⟨hl,hp'⟩
          have hPF : ContDiffAt ℝ 2 F (atAngle p) := hF _ ⟨hl,hpS.2.2⟩ p.1
          have hDer := stationFlux_line_hasDerivAt (hPG.differentiableAt (by norm_num))
          have hEqD : fderiv ℝ G (atAngle p) (1,0) = fderiv ℝ F (atAngle p) (1,0) :=
            (hDer.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hP) fun s hs =>
              (hEq s hs p.1).symm)).unique
              (stationFlux_line_hasDerivAt (hPF.differentiableAt (by norm_num)))
          simp [J,hl.ne',jet,show G (atAngle p) = F (atAngle p) from hEq _ hP p.1,hEqD]
      · simp [J]
    · have ht' : 0 < t := lt_of_le_of_ne hp.2.1 (Ne.symm ht)
      have hNear : ∀ᶠ p : Angle × ℝ in 𝓝 (n,t), 0 < p.2 :=
        continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht')
      apply (hJet F (hF t ⟨ht',hp.2.2⟩ n)).continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with p hp'
        simp [J, hp'.ne']
      · simp [J,ht]
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := B))).exists_bound_of_continuousOn hCont
  refine ⟨max M 0,le_max_right _ _,fun t ht n => ?_⟩
  have hV := (hM (x := (n,t)) ⟨mem_univ _, Ioc_subset_Icc_self ht⟩).trans (le_max_left M 0)
  rw [show J (n,t) = jet F (t,n.val) by simp [J,atAngle,ht.1.ne']] at hV
  refine ⟨(norm_fst_le _).trans hV, ?_⟩
  rw [(stationFlux_line_hasDerivAt ((hF t ht n).differentiableAt (by norm_num))).deriv]
  exact (norm_snd_le (F (t,n.val), fderiv ℝ F (t,n.val) (1,0))).trans hV

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

private theorem stationFlux_vertex_scaled_bound (D : Diamond e b z) (v : Source)
    {ξ : Four → Four} (hGauge : polarGauge D.q D.patch ξ v)
    (hs : ∀ t ∈ Ioc 0 D.rim, ∀ n : Angle, ContDiffAt ℝ 2 (stationFluxScaledScalar D v) (t,n.val))
    (hT : ∀ t ∈ Ioc 0 D.rim, ∀ n : Angle, ContDiffAt ℝ 2 (stationFluxScaledShear D v) (t,n.val)) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Ioc 0 D.rim, ∀ n : Angle,
      ‖stationFluxScaledScalar D v (t,n.val)‖ ≤ M ∧
      ‖deriv (fun s => stationFluxScaledScalar D v (s,n.val)) t‖ ≤ M ∧
      ‖stationFluxScaledShear D v (t,n.val)‖ ≤ M ∧
      ‖deriv (fun s => stationFluxScaledShear D v (s,n.val)) t‖ ≤ M := by
  obtain ⟨_,δ,hδ,_,_,_,_,_,_,_,⟨S,hS,hSeq⟩,hBlock,_⟩ := hGauge
  choose T hT0 hTeq using hBlock
  let cut (p : ℝ × Space3) : QuotientPoint × Space3 := ((0,p.1),p.2)
  let E (p : ℝ × Space3) := p.1 * S (cut p)
  let A (p : ℝ × Space3) : Mat3 :=
    (c.kappa⁻¹ * p.1^3) • Matrix.of (fun i j => T i j (cut p))
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have hCut (n : Angle) : ContDiffAt ℝ 2 cut (0,n.val) :=
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
  have hEs (n : Angle) : ContDiffAt ℝ 2 E (0,n.val) :=
    contDiffAt_fst.mul ((hS n.val (mem_sphere_zero_iff_norm.mp n.property) 0 h0 2).comp
      (0,n.val) (hCut n))
  have hAs (n : Angle) : ContDiffAt ℝ 2 A (0,n.val) := by
    let E := (Matrix.ofLinearEquiv ℝ : (Axis → Axis → ℝ) ≃ₗ[ℝ] Mat3).toContinuousLinearEquiv
    have hEntries : ContDiffAt ℝ 2 (fun p i j => T i j (cut p)) (0,n.val) :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        (hT0 i j n.val (mem_sphere_zero_iff_norm.mp n.property) 0 h0 2).comp (0,n.val) (hCut n)
    exact (contDiffAt_const.mul (contDiffAt_fst.pow 3)).smul (E.contDiff.contDiffAt.comp _ hEntries)
  have hEe (t : ℝ) (ht : t ∈ Ioo 0 δ) (n : Angle) : E (t,n.val) = stationFluxScaledScalar D v (t,n.val) := by
    rw [show E (t,n.val) = t * S ((0,t),n.val) from rfl,
      hSeq (0,t) ⟨h0,ht⟩ n.val (mem_sphere_zero_iff_norm.mp n.property)]
    rfl
  have hAe (t : ℝ) (ht : t ∈ Ioo 0 δ) (n : Angle) : A (t,n.val) = stationFluxScaledShear D v (t,n.val) := by
    ext i j
    change (c.kappa⁻¹ * t^3) * T i j ((0,t),n.val) =
      (c.kappa * t)⁻¹ * QG.Canonical.Null.tangentBlock D v.1 (0,t) n.val i j
    rw [hTeq i j (0,t) ⟨h0,ht⟩ n.val (mem_sphere_zero_iff_norm.mp n.property)]
    change (c.kappa⁻¹ * t^3) * (_ / t^4) = (c.kappa * t)⁻¹ * _
    field_simp [(QG.Geometry.kappa_pos c).ne',ht.1.ne']
    rfl
  obtain ⟨Ms,hMs,hSB⟩ := stationFlux_vertex_bound hδ hs hEs hEe
  obtain ⟨MT,_,hTB⟩ := stationFlux_vertex_bound hδ hT hAs hAe
  refine ⟨max Ms MT,hMs.trans (le_max_left _ _),fun t ht n => ?_⟩
  exact ⟨(hSB t ht n).1.trans (le_max_left _ _),(hSB t ht n).2.trans (le_max_left _ _),
    (hTB t ht n).1.trans (le_max_right _ _),(hTB t ht n).2.trans (le_max_right _ _)⟩

end QG.Scalar.Laboratory
