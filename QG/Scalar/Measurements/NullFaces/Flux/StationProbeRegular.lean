import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
import QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterArealTarget
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The odd read has a regular affine representative through both endpoints. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (ModeIndex Harmonics Completion Seed Param angular)
open QG.Canonical.Null (oddProfile)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private oddEnergy_integrand oddEnergy_integrand_smooth
  from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private lowCut_integral_smooth from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra
open private seedDiamond_integralClock from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly
open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- A signed odd wave admits an affine representative smooth at either end. -/
theorem SeedDiamondRawInputs.stationProbeRegular
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (H : Harmonics) (m : ModeIndex), m.type = .odd →
        ∃ g : ℝ → ℝ, (∀ t ∈ Icc 0 D.B, ContDiffAt ℝ 1 g t) ∧
          ∀ r ∈ Ioc 0 D.rim, g (D.affine r) = oddProfile D H (A-R).1 m r := by
  intro D J R A hR hA H m hm
  obtain ⟨Z,hZ,_,hRead⟩ := P.signedGreen_oddEnergy_projection hχ hz hR hA
  let X (p : FlatFaceRayPoint) := Z (p.1.2,p.2)
  let k := Real.sqrt (angular m/(angular m-2)) / Real.sqrt (c.gamma*c.hbar) / angular m
  let y (r : ℝ) := k * ∫ n : Angle, oddEnergy_integrand H m X ((0,r),n.val) ∂solid
  have hy (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 1 y r := by
    have hX (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (fun p => X p i) ((0,r),n.val) :=
      ((contDiffAt_pi.mp (hZ r hr n 1)) i).comp ((0,r),n.val)
        ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hi := seedTrace_integral_smoothAt (a := (0,r)) 1
      (fun n => oddEnergy_integrand_smooth H hm n (hX n))
    exact contDiffAt_const.mul (hi.comp r (contDiffAt_const.prodMk contDiffAt_id))
  obtain ⟨l,hl,u,hu,hStrip⟩ := seedUpper_signedInterval P.open_s P.rim_pos P.arc
  let I := Ioo l u
  have hCore : Icc 0 D.rim ⊆ I := fun _ hr => ⟨hl.trans_le hr.1,hr.2.trans_lt hu⟩
  have hK : ContDiffOn ℝ ∞ (fun r => D.k (0,r)) P.S :=
    P.fields.smooth.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨P.zero_u,hr⟩)
  have hD (r : ℝ) (hr : r ∈ I) : HasDerivAt D.affine (D.k (0,r)) r :=
    (seedDiamond_integralClock P.open_s P.convex_s P.zero_u P.rim_pos P.arc
      P.fields.smooth.1 P.fields.k_pos).2.2.2 r (hStrip hr)
  have hKpos (r : ℝ) (hr : r ∈ I) : 0 < D.k (0,r) :=
    P.fields.k_pos (0,r) ⟨P.zero_u,hStrip hr⟩
  have hAff (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 1 D.affine r :=
    ((lowCut_integral_smooth P.rim_pos
      (fun s hs => hK.contDiffAt (P.open_s.mem_nhds (P.arc hs))) r hr).1).of_le (by simp)
  have hMono : StrictMonoOn D.affine I := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo l u)
      (fun r hr => (hD r hr).continuousAt.continuousWithinAt)
    intro r hr
    rw [(hD r (interior_subset hr)).deriv]
    exact hKpos r (interior_subset hr)
  let ρ := Function.invFunOn D.affine I
  have hLeft : LeftInvOn ρ D.affine I := hMono.injOn.leftInvOn_invFunOn
  have hInv (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 1 ρ (D.affine r) := by
    let B := ((hAff r hr).hasStrictDerivAt' (hD r (hCore hr)) one_ne_zero).hasStrictFDerivAt_equiv
      (hKpos r (hCore hr)).ne'
    have hNear : ∀ᶠ s in 𝓝 r, ρ (D.affine s) = s :=
      (isOpen_Ioo.eventually_mem (hCore hr)).mono fun _ hs => hLeft hs
    have hSame : ρ =ᶠ[𝓝 (D.affine r)] (hAff r hr).localInverse B.hasFDerivAt one_ne_zero :=
      B.localInverse_unique hNear
    exact ((hAff r hr).to_localInverse B.hasFDerivAt one_ne_zero).congr_of_eventuallyEq hSame
  refine ⟨y ∘ ρ, ?_, ?_⟩
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := (faceAffine_image D).symm ▸ ht
    refine ContDiffAt.comp (D.affine r) ?_ (hInv r hr)
    rw [hLeft (hCore hr)]
    exact hy r hr
  · intro r hr
    change y (ρ (D.affine r)) = _
    rw [hLeft (hCore (Ioc_subset_Icc_self hr))]
    exact (hRead H m hm r hr).symm

end QG.Scalar.Laboratory
