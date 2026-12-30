import QG.Scalar.Measurements.NullFaces.Charts.SeedArealVertex
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor
import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

/-! Signed radial factors of the background speed and scalar jets. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterSpeed_factorSliceJets {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (h0 : (0 : ℝ) ∈ I) {F G : QuotientPoint → ℝ} (hG : ContDiffOn ℝ ∞ G (U ×ˢ I))
    (hEq : ∀ q ∈ U ×ˢ I, F q = q.2 * G q) {u : ℝ} (hu : u ∈ U) :
    deriv (fun r => F (u,r)) 0 = G (u,0) ∧
      deriv (deriv (fun r => F (u,r))) 0 = 2 * deriv (fun r => G (u,r)) 0 := by
  let f (s : ℝ) := F (u,s)
  let g (s : ℝ) := G (u,s)
  have hLine : ContDiff ℝ ∞ (fun s : ℝ => (u,s)) := contDiff_const.prodMk contDiff_id
  have hg (s : ℝ) (hs : s ∈ I) : ContDiffAt ℝ ∞ g s :=
    (hG.contDiffAt ((hU.prod hI).mem_nhds (show (u,s) ∈ U ×ˢ I from ⟨hu,hs⟩))).comp s hLine.contDiffAt
  have hDeriv (s : ℝ) (hs : s ∈ I) : deriv f s = g s + s * deriv g s := by
    have hGerm : f =ᶠ[𝓝 s] fun r => r * g r :=
      (hI.eventually_mem hs).mono fun r hr => hEq (u,r) ⟨hu,hr⟩
    rw [hGerm.deriv_eq]
    simpa only [one_mul] using
      ((hasDerivAt_id' s).fun_mul ((hg s hs).differentiableAt (by simp)).hasDerivAt).deriv
  refine ⟨by simpa only [zero_mul,add_zero] using hDeriv 0 h0,?_⟩
  have hGerm : deriv f =ᶠ[𝓝 (0 : ℝ)] fun s => g s + s * deriv g s :=
    (hI.eventually_mem h0).mono fun s hs => hDeriv s hs
  have hg' := ((hg 0 h0).differentiableAt (by simp)).hasDerivAt
  have hg'' := (((hg 0 h0).derivWithin (m := 1) (by simp)).differentiableAt_one).hasDerivAt
  change deriv (deriv f) 0 = 2 * deriv g 0
  rw [hGerm.deriv_eq,(hg'.fun_add ((hasDerivAt_id' (0 : ℝ)).fun_mul hg'')).deriv]
  ring

/-- The signed smooth factors of the first nontrivial radial orders of
the areal coefficients and of the difference of scalar partials. -/
theorem SeedDiamondRawInputs.seedMaster_speedJets
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ k₂ d₂ f₁ : QuotientPoint → ℝ,
      ContDiffOn ℝ ∞ k₂ (E.U ×ˢ E.S) ∧
      ContDiffOn ℝ ∞ d₂ (E.U ×ˢ E.S) ∧
      ContDiffOn ℝ ∞ f₁ (E.U ×ˢ E.S) ∧
      ∀ p ∈ E.U ×ˢ E.S,
        E.fields.k p = 1 + p.2^2 * k₂ p ∧
        E.fields.V p = p.2 + p.2^3 * d₂ p ∧
        radialSliceDeriv E.fields.φ p - angularSliceDeriv E.fields.φ p = p.2 * f₁ p := by
  let K (p : QuotientPoint) := E.fields.k p - 1
  let W (p : QuotientPoint) := E.fields.V p - p.2
  let F := fun p => radialSliceDeriv E.fields.φ p - angularSliceDeriv E.fields.φ p
  let factor (G : QuotientPoint → ℝ) := seedFibreMean (seedFibreDerivative G)
  have h0 : (0 : ℝ) ∈ E.S := E.arc ⟨le_rfl,E.rim_pos.le⟩
  have hOpen := E.open_u.prod E.open_s
  have hK : ContDiffOn ℝ ∞ K (E.U ×ˢ E.S) := E.fields.smooth.1.sub contDiffOn_const
  have hW : ContDiffOn ℝ ∞ W (E.U ×ˢ E.S) := E.fields.smooth.2.1.sub contDiffOn_snd
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen E.fields.smooth.2.2
  have hF : ContDiffOn ℝ ∞ F (E.U ×ˢ E.S) := hφr.sub hφu
  have hK₀ (u : ℝ) (hu : u ∈ E.U) : K (u,0) = 0 :=
    sub_eq_zero.mpr (E.fields.vertex u hu).2.2.2.1
  have hW₀ (u : ℝ) (hu : u ∈ E.U) : W (u,0) = 0 := by
    simp [W,(E.fields.vertex u hu).2.2.2.2]
  have hF₀ (u : ℝ) (hu : u ∈ E.U) : F (u,0) = 0 :=
    sub_eq_zero.mpr (E.vertexScalarJet hχ hz hu).1
  have hK₁ (u : ℝ) (hu : u ∈ E.U) : deriv (fun s => K (u,s)) 0 = 0 := by
    have hNear := hOpen.mem_nhds (show (u,0) ∈ E.U ×ˢ E.S from ⟨hu,h0⟩)
    have hKU : DifferentiableAt ℝ (fun s => E.fields.k (u,s)) 0 :=
      ((E.fields.smooth.1.contDiffAt hNear).differentiableAt (by simp)).comp 0
        ((differentiableAt_const u).prodMk differentiableAt_id)
    exact ((hKU.hasDerivAt.sub_const 1).congr_deriv
      (E.vertexScalarJet hχ hz hu).2.1).deriv
  have hWJets (u : ℝ) (hu : u ∈ E.U) :
      deriv (fun s => W (u,s)) 0 = 0 ∧
        deriv (deriv (fun s => W (u,s))) 0 = 0 := by
    let w (s : ℝ) := W (u,s)
    let k (s : ℝ) := K (u,s)
    have hAt : (u,0) ∈ E.U ×ˢ E.S := ⟨hu,h0⟩
    have hLine : ContDiff ℝ ∞ (fun s : ℝ => (u,s)) := contDiff_const.prodMk contDiff_id
    have hw : ContDiffAt ℝ ∞ w 0 := (hW.contDiffAt (hOpen.mem_nhds hAt)).comp 0 hLine.contDiffAt
    have hk : ContDiffAt ℝ ∞ k 0 := (hK.contDiffAt (hOpen.mem_nhds hAt)).comp 0 hLine.contDiffAt
    have hw' := hw.derivWithin (m := 1) (by simp)
    have hInside : ∀ᶠ s in 𝓝 (0 : ℝ), (u,s) ∈ E.U ×ˢ E.S :=
      hLine.continuous.continuousAt.tendsto.eventually (hOpen.mem_nhds hAt)
    have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    have hLaw : deriv w =ᶠ[𝓝[>] (0 : ℝ)] k := by
      filter_upwards [hInside.filter_mono nhdsWithin_le_nhds,hPos] with r hr hpos
      exact ((E.fields.radialEinstein (u,r) hr hpos).fun_sub (hasDerivAt_id' r)).deriv
    have hw₀ : deriv w 0 = 0 := by
      have hwl := hw'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hkl := hk.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact (tendsto_nhds_unique hwl (hkl.congr' hLaw.symm)).trans (hK₀ u hu)
    refine ⟨hw₀,?_⟩
    have hwl := hw'.differentiableAt_one.hasDerivAt.tendsto_slope_zero_right
    have hkl := (hk.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero_right
    have hEq : (fun r : ℝ => r⁻¹ • (deriv w r - deriv w 0)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun r => r⁻¹ • (k r - k 0) :=
      hLaw.mono fun r hr => by
        change r⁻¹ • (deriv w r - deriv w 0) = r⁻¹ • (k r - k 0)
        rw [hr,hw₀,show k 0 = 0 from hK₀ u hu]
    simp only [zero_add] at hwl hkl
    exact (tendsto_nhds_unique hwl (hkl.congr' hEq.symm)).trans (hK₁ u hu)
  have hFactor {G : QuotientPoint → ℝ} (hG : ContDiffOn ℝ ∞ G (E.U ×ˢ E.S))
      (hG₀ : ∀ u ∈ E.U, G (u,0) = 0) :
      ContDiffOn ℝ ∞ (factor G) (E.U ×ˢ E.S) ∧
        ∀ p ∈ E.U ×ˢ E.S, G p = p.2 * factor G p := by
    refine ⟨seedFibreMean_smooth E.open_u E.open_s E.convex_s h0
      (seedFibreDerivative_smooth E.open_u E.open_s hG),?_⟩
    rintro ⟨u,r⟩ ⟨hu,hr⟩
    simpa only [hG₀ u hu,zero_add] using seedFibreTaylor_one E.open_u E.open_s E.convex_s h0 hG hu hr
  obtain ⟨hK₁C,hKEq⟩ := hFactor hK hK₀
  have hKFactor₀ (u : ℝ) (hu : u ∈ E.U) : factor K (u,0) = 0 :=
    (seedMasterSpeed_factorSliceJets E.open_u E.open_s h0 hK₁C hKEq hu).1.symm.trans (hK₁ u hu)
  obtain ⟨hK₂,hKFactorEq⟩ := hFactor hK₁C hKFactor₀
  obtain ⟨hW₁,hWEq⟩ := hFactor hW hW₀
  have hWFactorJets (u : ℝ) (hu : u ∈ E.U) :
      factor W (u,0) = 0 ∧ deriv (fun s => factor W (u,s)) 0 = 0 := by
    obtain ⟨h₁,h₂⟩ := seedMasterSpeed_factorSliceJets E.open_u E.open_s h0 hW₁ hWEq hu
    obtain ⟨hw₁,hw₂⟩ := hWJets u hu
    refine ⟨h₁.symm.trans hw₁,?_⟩
    linarith only [h₂,hw₂]
  obtain ⟨hW₂,hWFactorEq⟩ := hFactor hW₁ (fun u hu => (hWFactorJets u hu).1)
  have hWFactor₂₀ (u : ℝ) (hu : u ∈ E.U) : factor (factor W) (u,0) = 0 :=
    (seedMasterSpeed_factorSliceJets E.open_u E.open_s h0 hW₂ hWFactorEq hu).1.symm.trans
      (hWFactorJets u hu).2
  obtain ⟨hW₃,hWFactor₂Eq⟩ := hFactor hW₂ hWFactor₂₀
  obtain ⟨hF₁,hFEq⟩ := hFactor hF hF₀
  refine ⟨factor (factor K),factor (factor (factor W)),factor F,hK₂,hW₃,hF₁,?_⟩
  intro p hp
  refine ⟨?_,?_,hFEq p hp⟩
  · have hk := hKEq p hp
    rw [hKFactorEq p hp] at hk
    dsimp only [K] at hk
    linear_combination hk
  · have hV := hWEq p hp
    rw [hWFactorEq p hp,hWFactor₂Eq p hp] at hV
    dsimp only [W] at hV
    linear_combination hV

/-- The radial quotient in the odd potential has a signed smooth extension. -/
theorem SeedDiamondRawInputs.seedMaster_speedRemainder
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ R : QuotientPoint → ℝ, ContDiffOn ℝ ∞ R (E.U ×ˢ E.S) ∧
      ∀ p ∈ (E.realize hχ hz).patch, 3 * (E.fields.k p - monopoleD E p) / p.2^2 = R p := by
  obtain ⟨k₂,d₂,_,hk,hd,_,hEq⟩ := E.seedMaster_speedJets hχ hz
  refine ⟨fun p => 3 * (k₂ p - d₂ p),contDiffOn_const.mul (hk.sub hd),?_⟩
  intro p hp
  have hr : 0 < p.2 := hp.2.2
  obtain ⟨hk',hV',_⟩ := hEq p ⟨hp.1,hp.2.1⟩
  have hD : monopoleD E p = 1 + p.2^2 * d₂ p := by
    change E.fields.V p / p.2 = _
    rw [hV']
    field_simp [hr.ne']
  rw [hk',hD]
  field_simp [hr.ne']
  ring

end QG.Scalar.Laboratory
