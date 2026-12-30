import QG.Scalar.Laboratory.Communication.Probes.ProfileKernel
import QG.Scalar.Laboratory.Communication.Probes.ProfilePair
import QG.Scalar.Laboratory.Communication.Probes.ProfileTensor
import QG.Scalar.Laboratory.Communication.Probes.ProfileWeights
import QG.Scalar.Fields.SplitStress.LabSplitFinite
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Differentiating the physical cut requires only undifferentiated
cuts at eight fixed positive profiles. All three occurrences of the
spatial profile move together. -/

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Fields Canonical.AppliedStress

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)
    (hd : Dense (fifth x : Set x.H.E))

include hf hx hY hV hPair hd

private theorem profile_cut_kernel (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ)
    {h : Mat3} (hp : h.PosDef) (n : ℕ) (r : Space3) (i j : Index) (v : fifth x) :
    ∃ L : Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] x.H.E,
      Continuous (fun q : Test × Test × Test => L q.1 q.2.1 q.2.2) ∧
      ∀ P : Smoothing, P.f = R.f → ∀ z : Space3, ‖z‖ ≤ 1 →
        let u := compSubConstCLM ℝ z P.u
        L u u u = labSplitCut V T hVc hTc P hρ hp n
          (r + (ρ + (n+1:ℝ)⁻¹) • z) i j v := by
  choose B hB using fun s => profileTensor_linear V T h i j v s
    (profile_pair_linear hf a S b hx Y V T hY hV hPair hd s v)
  have hc : Continuous (fun q : ℝ × Test × Test => B q.1 q.2.1 q.2.2) := by
    simp only [hB]
    exact profileTensor_continuous V T hp i j v hVc hTc
  obtain ⟨L,hL,hKernel⟩ := profile_kernel B R hρ n r hc
  refine ⟨L,hL,fun P hP z hz => ?_⟩
  refine Eq.trans (hKernel P hP z hz) ?_
  simp only [hB]
  rfl

/-- The coefficients and shapes are chosen before the width, frame,
input vector, tensor element, centre or the reciprocal probe scale. -/
theorem profile_cut (R : Smoothing) (e : Space3) :
    ∃ (d : Fin 8 → ℝ) (P : Fin 8 → Smoothing),
      ∀ {ρ : ℝ} (hρ : 0 < ρ) {h : Mat3} (hp : h.PosDef)
        (n : ℕ) (r : Space3) (i j : Index) (v : fifth x),
        (ρ + (n+1:ℝ)⁻¹) •
          fderiv ℝ (fun y => labSplitCut V T hVc hTc R hρ hp n y i j v) r e =
          ∑ k, d k • labSplitCut V T hVc hTc (P k) hρ hp n r i j v := by
  obtain ⟨d,P,hP,weights⟩ := profile_weights R e
  refine ⟨d,P,?_⟩
  intro ρ hρ h hp n r i j v
  obtain ⟨L,hL,hK⟩ :=
    profile_cut_kernel hf a S b hx Y V T hVc hY hV hTc hPair hd R hρ hp n r i j v
  have diag (U : Smoothing) (hu : U.f = R.f) :
      L U.u U.u U.u = labSplitCut V T hVc hTc U hρ hp n r i j v := by
    have hz : compSubConstCLM ℝ (0:Space3) U.u = U.u := by ext y; simp
    simpa only [hz, smul_zero, add_zero] using hK U hu 0 (by simp)
  have hEval : profileVariation L R.u (-(LineDeriv.lineDerivOp e R.u)) =
      ∑ k, d k • labSplitCut V T hVc hTc (P k) hρ hp n r i j v := by
    rw [weights]
    exact Finset.sum_congr rfl fun k _ => by rw [diag (P k) (hP k)]
  let δ := ρ + (n+1:ℝ)⁻¹
  let F := fun y => labSplitCut V T hVc hTc R hρ hp n y i j v
  have hs : ContDiff ℝ ∞ F := labSplitCut_smooth V T hVc hTc R hρ hp n i j v
  have hl := ((hs.differentiable (by simp) r).hasFDerivAt.hasLineDerivAt
    (δ • e)).tendsto_slope_zero
  rw [map_smul] at hl
  refine Eq.trans (tendsto_nhds_unique hl ?_) hEval
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t • e‖ < 1 := by
    have hc : Continuous (fun t : ℝ => ‖t • e‖) := by fun_prop
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simp))
  refine (profile_cubic_slope L hL R.u R.space.2.1 e).congr' ?_
  filter_upwards [hsmall] with t ht
  rw [hK R rfl (t • e) ht.le, diag R rfl, smul_comm δ t e]

end QG.Scalar.Measurements.Laboratory
