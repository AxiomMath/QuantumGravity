import QG.Scalar.Measurements.NullFaces.Flux.StationProbeRegular
import QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-! The change from affine face time to marked radius, smooth through both endpoints. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

open private lowCut_integral_smooth from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra
open private seedDiamond_integralClock from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly
open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

private theorem signedInverse_contDiffAt {f : ℝ → ℝ} {U : Set ℝ} {r d : ℝ}
    (hU : IsOpen U) (hr : r ∈ U) (hm : StrictMonoOn f U)
    (hf : ContDiffAt ℝ 1 f r) (hd : HasDerivAt f d r) (hd₀ : d ≠ 0) :
    ContDiffAt ℝ 1 (Function.invFunOn f U) (f r) := by
  let B := (hf.hasStrictDerivAt' hd one_ne_zero).hasStrictFDerivAt_equiv hd₀
  have hLeft : LeftInvOn (Function.invFunOn f U) f U := hm.injOn.leftInvOn_invFunOn
  have hNear : ∀ᶠ s in 𝓝 r, Function.invFunOn f U (f s) = s :=
    (hU.eventually_mem hr).mono fun _ hs => hLeft hs
  have hSame : Function.invFunOn f U =ᶠ[𝓝 (f r)] hf.localInverse B.hasFDerivAt one_ne_zero :=
    B.localInverse_unique hNear
  exact (hf.to_localInverse B.hasFDerivAt one_ne_zero).congr_of_eventuallyEq hSame

theorem stationOpticalAffine (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {R : ℝ → ℝ} {I : Set ℝ}
    (hi : IsOpen I) (hc : Convex ℝ I) (hsub : Icc 0 b ⊆ I)
    (hR : ContDiffOn ℝ ∞ R I) (hD : ∀ x ∈ I, 0 < deriv R x)
    (h₀ : R 0 = 0) (hEnd : R b = P.rim) :
    let D := P.realize hχ hz
    ∃ X : ℝ → ℝ, StrictMonoOn X (Icc 0 D.B) ∧ (∀ s ∈ Icc 0 D.B, ContDiffAt ℝ 1 X s) ∧
      X 0 = 0 ∧ X D.B = b ∧
      (∀ r ∈ Icc 0 D.rim, X (D.affine r) ∈ Icc 0 b ∧ R (X (D.affine r)) = r) ∧
      (∀ x ∈ Icc 0 b, X (D.affine (R x)) = x) := by
  intro D
  obtain ⟨l,hl,u,hu,hStrip⟩ := seedUpper_signedInterval P.open_s P.rim_pos P.arc
  let J := Ioo l u
  have hCore : Icc 0 D.rim ⊆ J := fun _ hr => ⟨hl.trans_le hr.1,hr.2.trans_lt hu⟩
  have hK : ContDiffOn ℝ ∞ (fun r => D.k (0,r)) P.S :=
    P.fields.smooth.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨P.zero_u,hr⟩)
  have hAffDeriv (r : ℝ) (hr : r ∈ J) : HasDerivAt D.affine (D.k (0,r)) r :=
    (seedDiamond_integralClock P.open_s P.convex_s P.zero_u P.rim_pos P.arc
      P.fields.smooth.1 P.fields.k_pos).2.2.2 r (hStrip hr)
  have hKpos (r : ℝ) (hr : r ∈ J) : 0 < D.k (0,r) :=
    P.fields.k_pos (0,r) ⟨P.zero_u,hStrip hr⟩
  have hAff (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 1 D.affine r :=
    ((lowCut_integral_smooth P.rim_pos
      (fun s hs => hK.contDiffAt (P.open_s.mem_nhds (P.arc hs))) r hr).1).of_le (by simp)
  have hMonoAff : StrictMonoOn D.affine J := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo l u)
      (fun r hr => (hAffDeriv r hr).continuousAt.continuousWithinAt)
    intro r hr
    rw [(hAffDeriv r (interior_subset hr)).deriv]
    exact hKpos r (interior_subset hr)
  have hR₁ (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ 1 R t :=
    (hR.contDiffAt (hi.mem_nhds ht)).of_le (by simp)
  have hMonoR : StrictMonoOn R I := strictMonoOn_of_deriv_pos hc hR.continuousOn
    (fun t ht => hD t (interior_subset ht))
  let ρ := Function.invFunOn D.affine J
  let η := Function.invFunOn R I
  have hLeftAff : LeftInvOn ρ D.affine J := hMonoAff.injOn.leftInvOn_invFunOn
  have hLeftR : LeftInvOn η R I := hMonoR.injOn.leftInvOn_invFunOn
  have hImageR : R '' Icc 0 b = Icc 0 D.rim := by
    have hEnd' : R b = D.rim := hEnd
    rw [(hR.continuousOn.mono hsub).image_Icc_of_monotoneOn P.radius_pos.le
      (hMonoR.monotoneOn.mono hsub), h₀, hEnd']
  have hMemR : MapsTo R (Icc 0 b) (Icc 0 D.rim) :=
    fun t ht => hImageR ▸ mem_image_of_mem R ht
  let X := η ∘ ρ
  have hLeftX (t : ℝ) (ht : t ∈ Icc 0 b) : X (D.affine (R t)) = t := by
    change η (ρ (D.affine (R t))) = t
    rw [hLeftAff (hCore (hMemR ht)), hLeftR (hsub ht)]
  have hAtRadius (r : ℝ) (hr : r ∈ Icc 0 D.rim) :
      X (D.affine r) ∈ Icc 0 b ∧ R (X (D.affine r)) = r := by
    obtain ⟨t,ht,rfl⟩ := hImageR.symm ▸ hr
    rw [hLeftX t ht]
    exact ⟨ht,rfl⟩
  refine ⟨X, ?_, ?_, ?_, ?_, hAtRadius, hLeftX⟩
  · intro s hs t ht hst
    obtain ⟨r,hr,rfl⟩ := (faceAffine_image D).symm ▸ hs
    obtain ⟨q,hq,rfl⟩ := (faceAffine_image D).symm ▸ ht
    obtain ⟨hXr,hRr⟩ := hAtRadius r hr
    obtain ⟨hXq,hRq⟩ := hAtRadius q hq
    apply (hMonoR.lt_iff_lt (hsub hXr) (hsub hXq)).mp
    rw [hRr,hRq]
    exact (D.affineClock.2.1.lt_iff_lt hr hq).mp hst
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (faceAffine_image D).symm ▸ hs
    obtain ⟨t,ht,hrt⟩ := hImageR.symm ▸ hr
    have hρ : ContDiffAt ℝ 1 ρ (D.affine r) :=
      signedInverse_contDiffAt isOpen_Ioo (hCore hr) hMonoAff (hAff r hr)
        (hAffDeriv r (hCore hr)) (hKpos r (hCore hr)).ne'
    have hη : ContDiffAt ℝ 1 η (R t) :=
      signedInverse_contDiffAt hi (hsub ht) hMonoR (hR₁ t (hsub ht))
        ((hR₁ t (hsub ht)).differentiableAt one_ne_zero).hasDerivAt (hD t (hsub ht)).ne'
    refine ContDiffAt.comp (D.affine r) ?_ hρ
    rw [hLeftAff (hCore hr), ← hrt]
    exact hη
  · have h := hLeftX 0 ⟨le_rfl,P.radius_pos.le⟩
    rw [h₀, D.ends.1] at h
    exact h
  · have h := hLeftX b ⟨P.radius_pos.le,le_rfl⟩
    have hEnd' : R b = D.rim := hEnd
    rw [hEnd', D.ends.2.1] at h
    exact h

end QG.Scalar.Measurements.Stations
