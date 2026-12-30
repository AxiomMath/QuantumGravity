import QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse

/-! The monopole radial constraints through nearby leaves of the original signed chart. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Dlow Param Seed)
open QG.Canonical.Null
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private lowCut_deriv_zero lowCut_integral_zero lowCut_integral_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem monopole_cut_constraints {γ R : ℝ} (hR : 0 < R)
    {F K V G P T : ℝ → ℝ} (hT : LowCutTest R T)
    (hF : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ F r)
    (hV : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ V r ∧ HasDerivAt V (K r) r)
    (hG : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ G r ∧ G r ≠ 0)
    (hP : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ P r ∧ HasDerivAt P (V r * F r / r) r ∧
      P r = 2 * G r - V r * F r) :
    let ζ (r : ℝ) := ∫ s in (0 : ℝ)..r, -2 * deriv T s / G s
    let H (r : ℝ) := T r + G r * ζ r
    let L (r : ℝ) := ∫ s in (0 : ℝ)..r, γ/2 * F s * (deriv H s - H s / s)
    let v (r : ℝ) := V r * L r + γ/2 * (P r * H r - G r^2 * ζ r)
    LowCutTest R ζ ∧ LowCutTest R H ∧ LowCutTest R L ∧ LowCutTest R v ∧
      ∀ r ∈ Ioc 0 R,
        Dlow G H r = T r ∧
        HasDerivAt L (γ/2 * F r * (deriv H r - H r/r)) r ∧
        HasDerivAt v (K r * L r) r ∧
        HasDerivAt (fun s => G s^2 * ζ s) (2 * G r * deriv H r) r := by
  intro ζ H L v
  obtain ⟨hζ,hH,hRead⟩ := lowCut_inverse hR hG hT
  let Q (s : ℝ) := γ/2 * F s * (deriv H s - H s/s)
  have hQ₀ : Q =ᶠ[𝓝 0] 0 := (hH.1.and (lowCut_deriv_zero hH.1)).mono fun s hs => by
    change H s = 0 ∧ deriv H s = 0 at hs
    simp [Q,hs.1,hs.2]
  have hQ (r : ℝ) (hr : r ∈ Icc 0 R) : ContDiffAt ℝ ∞ Q r := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact contDiffAt_const.congr_of_eventuallyEq hQ₀
    have hr' : r ∈ Ioc 0 R := ⟨h,hr.2⟩
    have hHs : ContDiffAt ℝ ∞ H r := hH.2 r hr'
    exact (contDiffAt_const.mul (hF r hr')).mul
      ((hHs.derivWithin (m := ∞) (by simp)).sub (hHs.div contDiffAt_id h.ne'))
  have hL : LowCutTest R L := ⟨lowCut_integral_zero hQ₀,
    fun r hr => (lowCut_integral_smooth hR hQ r (Ioc_subset_Icc_self hr)).1⟩
  have hv : LowCutTest R v := by
    refine ⟨?_,fun r hr => ?_⟩
    · filter_upwards [hL.1,hH.1,hζ.1] with r hLr hHr hζr
      change L r = 0 at hLr
      change H r = 0 at hHr
      change ζ r = 0 at hζr
      simp [v,hLr,hHr,hζr]
    exact ((hV r hr).1.mul (hL.2 r hr)).add
      (contDiffAt_const.mul (((hP r hr).1.mul (hH.2 r hr)).sub
        (((hG r hr).1.pow 2).mul (hζ.2 r hr))))
  refine ⟨hζ,hH,hL,hv,fun r hr => ?_⟩
  have hZ : HasDerivAt ζ (-2 * deriv T r / G r) r := (hRead r hr).1
  have hGr := ((hG r hr).1.differentiableAt (by simp)).hasDerivAt
  have hHr : HasDerivAt H (deriv H r) r := ((hH.2 r hr).differentiableAt (by simp)).hasDerivAt
  have hT' := ((hT.2 r hr).differentiableAt (by simp)).hasDerivAt
  have hH' : deriv H r = deriv T r + (deriv G r * ζ r + G r * (-2 * deriv T r / G r)) :=
    (hT'.add (hGr.mul hZ)).deriv
  have hN : HasDerivAt (fun s => G s^2 * ζ s) (2 * G r * deriv H r) r := by
    apply ((hGr.fun_pow 2).mul hZ).congr_deriv
    rw [hH']
    field_simp [(hG r hr).2]
    ring
  have hL' := (lowCut_integral_smooth hR hQ r (Ioc_subset_Icc_self hr)).2
  refine ⟨(hRead r hr).2,hL',?_,hN⟩
  apply (((hV r hr).2.mul hL').add ((((hP r hr).2.1.mul hHr).sub hN).const_mul (γ/2))).congr_deriv
  change K r * L r + V r * Q r + γ/2 *
    (V r * F r / r * H r + P r * deriv H r - 2 * G r * deriv H r) = K r * L r
  dsimp only [Q]
  rw [(hP r hr).2.2]
  ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- The strict central monopole coefficient is nonzero on the actual
nearby leaves, on a single signed open radius interval covering the cut. -/
theorem SeedDiamondRawInputs.monopole_constraint_neighborhood
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (E.realize hχ hz) B true) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ ∃ l < 0, ∃ R > E.rim,
      U ×ˢ Ioo l R ⊆ E.U ×ˢ E.S ∧
      ∀ p ∈ U ×ˢ Ioo l R, angularSliceDeriv E.fields.φ p ≠ 0 := by
  let P := E.U ×ˢ E.S
  let A := angularSliceDeriv E.fields.φ
  have hP : IsOpen P := E.open_u.prod E.open_s
  have hA : ContDiffOn ℝ ∞ A P := (seedUpper_sliceSmooth hP E.fields.smooth.2.2).1
  have hZero : (0,0) ∈ P := ⟨E.zero_u,E.arc ⟨le_rfl,E.rim_pos.le⟩⟩
  have hBound (r : ℝ) (hr : r ∈ Ioc 0 E.rim) : B⁻¹ ≤ |A (0,r)| :=
    ((hStrict.2 r hr).1 (by decide)).1
  have hBound₀ : B⁻¹ ≤ |A (0,0)| := by
    have hCont : ContinuousAt (fun r : ℝ => |A (0,r)|) 0 :=
      ((hA.continuousOn.continuousAt (hP.mem_nhds hZero)).comp
        (continuousAt_const.prodMk continuousAt_id)).abs
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (hCont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iic_mem_nhds E.rim_pos)] with r hr hR
    exact hBound r ⟨hr,hR⟩
  let N := P ∩ {p | A p ≠ 0}
  have hN : IsOpen N := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hp' : p ∈ P ∧ A p ≠ 0 := hp
    exact inter_mem (hP.mem_nhds hp'.1)
      ((hA.continuousOn.continuousAt (hP.mem_nhds hp'.1)).tendsto
        (isClosed_singleton.isOpen_compl.mem_nhds hp'.2))
  have hCore : ({0} : Set ℝ) ×ˢ Icc 0 E.rim ⊆ N := by
    intro p hp
    rcases p with ⟨u,r⟩
    have hu : u = 0 := hp.1
    subst u
    refine ⟨⟨E.zero_u,E.arc hp.2⟩,abs_pos.mp ((inv_pos.mpr (zero_lt_one.trans_le hStrict.1)).trans_le ?_)⟩
    have hr : 0 ≤ r := hp.2.1
    rcases hr.eq_or_lt with h | h
    · subst r
      exact hBound₀
    exact hBound r ⟨h,hp.2.2⟩
  obtain ⟨U,S,hU,hS,h₀,hArc,hTube⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hN hCore
  obtain ⟨l,hl,R,hR,hSub⟩ := seedUpper_signedInterval hS E.rim_pos hArc
  have hMaps : U ×ˢ Ioo l R ⊆ N := (prod_subset_prod_right hSub).trans hTube
  exact ⟨U,hU,h₀ (mem_singleton 0),l,hl,R,hR,fun _ hp => (hMaps hp).1,fun _ hp => (hMaps hp).2⟩

/-- Exact monopole radial reconstruction at every nearby leaf of the
signed seed. In the frozen gauge `H = r ψ`, `L` varies the mixed
coefficient by `k L`, and `v` varies the background primitive `V`.
The expressions are vertex-normalized, use the original radial measure,
and retain the canonical `Dlow` and momentum on every leaf. -/
theorem SeedDiamondRawInputs.curved_monopole_constraint_lift
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (E.realize hχ hz) B true) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ U ×ˢ Icc 0 E.rim ⊆ E.U ×ˢ E.S ∧
      ∀ {T : ℝ × ℝ → ℝ}, (∀ u ∈ U, LowCutTest E.rim (fun r => T (u,r))) →
        let F := radialSliceDeriv E.fields.φ
        let G (u r : ℝ) := r * angularSliceDeriv E.fields.φ (u,r)
        let P (u r : ℝ) := 2 * G u r - E.fields.V (u,r) * F (u,r)
        let ζ (u r : ℝ) := ∫ s in (0 : ℝ)..r, -2 * deriv (fun t => T (u,t)) s / G u s
        let H (u r : ℝ) := T (u,r) + G u r * ζ u r
        let L (u r : ℝ) := ∫ s in (0 : ℝ)..r, c.gamma/2 * F (u,s) * (deriv (H u) s - H u s/s)
        let v (u r : ℝ) := E.fields.V (u,r) * L u r + c.gamma/2 * (P u r * H u r - G u r^2 * ζ u r)
        ∀ u ∈ U, LowCutTest E.rim (ζ u) ∧ LowCutTest E.rim (H u) ∧
          LowCutTest E.rim (L u) ∧ LowCutTest E.rim (v u) ∧
          ∀ r ∈ Ioc 0 E.rim,
            Dlow (G u) (H u) r = T (u,r) ∧
            HasDerivAt (L u) (c.gamma/2 * F (u,r) * (deriv (H u) r - H u r/r)) r ∧
            HasDerivAt (v u) (E.fields.k (u,r) * L u r) r ∧
            HasDerivAt (fun s => G u s^2 * ζ u s) (2 * G u r * deriv (H u) r) r := by
  obtain ⟨U,hU,h₀,l,hl,R,hR,hSub,hNonzero⟩ := E.monopole_constraint_neighborhood hχ hz hStrict
  have hArc : Icc 0 E.rim ⊆ Ioo l R := fun _ hr => ⟨hl.trans_le hr.1,hr.2.trans_lt hR⟩
  have hStrip : U ×ˢ Icc 0 E.rim ⊆ E.U ×ˢ E.S := (prod_subset_prod_right hArc).trans hSub
  refine ⟨U,hU,h₀,hStrip,?_⟩
  intro T hT F G P ζ H L v u hu
  have hOpen := E.open_u.prod E.open_s
  obtain ⟨hAu,hAr⟩ := seedUpper_sliceSmooth hOpen E.fields.smooth.2.2
  have hLine (r : ℝ) : ContDiffAt ℝ ∞ (fun s : ℝ => (u,s)) r := contDiffAt_const.prodMk contDiffAt_id
  have hNear (r : ℝ) (hr : r ∈ Ioc 0 E.rim) : E.U ×ˢ E.S ∈ 𝓝 (u,r) :=
    hOpen.mem_nhds (hStrip ⟨hu,Ioc_subset_Icc_self hr⟩)
  have hF (r : ℝ) (hr : r ∈ Ioc 0 E.rim) : ContDiffAt ℝ ∞ (fun s => F (u,s)) r :=
    (hAr.contDiffAt (hNear r hr)).comp r (hLine r)
  have hV (r : ℝ) (hr : r ∈ Ioc 0 E.rim) : ContDiffAt ℝ ∞ (fun s => E.fields.V (u,s)) r ∧
      HasDerivAt (fun s => E.fields.V (u,s)) (E.fields.k (u,r)) r :=
    ⟨(E.fields.smooth.2.1.contDiffAt (hNear r hr)).comp r (hLine r),
      E.fields.radialEinstein (u,r) (hStrip ⟨hu,Ioc_subset_Icc_self hr⟩) hr.1⟩
  have hG (r : ℝ) (hr : r ∈ Ioc 0 E.rim) : ContDiffAt ℝ ∞ (G u) r ∧ G u r ≠ 0 :=
    ⟨contDiffAt_id.mul ((hAu.contDiffAt (hNear r hr)).comp r (hLine r)),
      mul_ne_zero hr.1.ne' (hNonzero (u,r) ⟨hu,hArc (Ioc_subset_Icc_self hr)⟩)⟩
  refine monopole_cut_constraints E.rim_pos (hT u hu) hF hV hG ?_
  intro r hr
  refine ⟨(contDiffAt_const.mul (hG r hr).1).sub ((hV r hr).1.mul (hF r hr)),?_,rfl⟩
  have hAt := hNear r hr
  have hU' := seedUpper_sliceR ((hAu.contDiffAt hAt).differentiableAt (by simp))
  have hF' := seedUpper_sliceR ((hAr.contDiffAt hAt).differentiableAt (by simp))
  have hG' := (hasDerivAt_id' r).fun_mul hU'
  have hP' := (hG'.const_mul 2).sub ((hV r hr).2.mul hF')
  have hWave := E.scalarWave hχ hz (a := (u,r)) (hStrip ⟨hu,Ioc_subset_Icc_self hr⟩) hr.1
  apply hP'.congr_deriv
  change 2 * (angularSliceDeriv E.fields.φ (u,r) + r * radialSliceDeriv
      (angularSliceDeriv E.fields.φ) (u,r)) =
    E.fields.k (u,r) * F (u,r) + E.fields.V (u,r) *
      (radialSliceDeriv F (u,r) + F (u,r)/r) at hWave
  change 2 * (1 * angularSliceDeriv E.fields.φ (u,r) + r * radialSliceDeriv
      (angularSliceDeriv E.fields.φ) (u,r)) -
    (E.fields.k (u,r) * F (u,r) + E.fields.V (u,r) * radialSliceDeriv F (u,r)) = _
  rw [one_mul,hWave]
  ring

end QG.Scalar.Laboratory
