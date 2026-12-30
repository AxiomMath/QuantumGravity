import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceRegular
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearVelocity

/-! Closed-interval regularity of the polarized forward shear and its
corrected Hamiltonian representative. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_add x_add xNorm_add_le xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet
open private centre_orders from QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceRegular

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- On a closed interior interval the polarized forward shear is smooth in
energy, bounded at order six, and driven by the continuous corrected gradient. -/
theorem orbit_shear_path {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {r T τ : ℝ} {x : Amp} {y v : ℝ → Amp} (hτ : τ < T) (hr : r ≤ G.radius)
    (hy : solves r G.grad x y T) (hv : G.Tangent y v T) :
    let C := newtonStrongCentre c
    let z := fun s => C (y s + v s) - C (y s) - C (v s) + v s
    let A := trialEinsteinStrongAdjoint c
    (∀ s ∈ Icc (-τ) τ, SmoothEnergy (z s)) ∧
    (∃ K ≥ (0 : ℝ), ∀ s ∈ Icc (-τ) τ, xNorm 6 (z s) ≤ K) ∧
    ∃ D : ℝ → Amp, ContinuousOn (coordinates 2 ∘ D) (Icc (-τ) τ) ∧
      ∀ s ∈ Icc (-τ) τ,
        let g := G.grad (y s)
        let l := G.linearization (y s) (v s)
        X 2 (D s) ∧
        coordinates 2 (D s) = coordinates 2 l - A (coordinates 2 (y s)) (coordinates 2 l) -
          A (coordinates 2 (v s)) (coordinates 2 g) ∧
        X 2 (vectorField (D s)) ∧
        HasDerivAt (coordinates 2 ∘ z) (coordinates 2 (vectorField (D s))) s := by
  classical
  intro C z A
  let I := Icc (-τ) τ
  let J := Icc (-T) T
  let w (s : ℝ) := y s + v s
  let g (s : ℝ) := G.grad (y s)
  let l (s : ℝ) := G.linearization (y s) (v s)
  have hOpen : I ⊆ Ioo (-T) T := Icc_subset_Ioo (neg_lt_neg hτ) hτ
  have hSub : I ⊆ J := fun _ hs => Ioo_subset_Icc_self (hOpen hs)
  have hyB (s : ℝ) (hs : s ∈ J) : inBall G.radius (y s) ∧ SmoothEnergy (y s) :=
    ⟨⟨(hy.2 s hs).1.1, (hy.2 s hs).1.2.trans_le hr⟩, (hy.2 s hs).2.1⟩
  have hvS (s : ℝ) (hs : s ∈ J) : SmoothEnergy (v s) := (hv s (abs_le.mpr hs)).1
  have hyD (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ y) J :=
    contDiffOn_zero.mpr fun s hs =>
      (solves_coordinates_hasDerivAt hy m s hs).continuousAt.continuousWithinAt
  have hvD (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ v) J :=
    contDiffOn_zero.mpr fun s hs => ((hv s (abs_le.mpr hs)).2 m).continuousAt.continuousWithinAt
  have hyC (m : ℕ) : ContinuousOn (coordinates m ∘ y) I := (hyD m).continuousOn.mono hSub
  have hvC (m : ℕ) : ContinuousOn (coordinates m ∘ v) I := (hvD m).continuousOn.mono hSub
  have hwS (s : ℝ) (hs : s ∈ I) : SmoothEnergy (w s) :=
    fun m => x_add ((hyB s (hSub hs)).2 m) (hvS s (hSub hs) m)
  have hwC (m : ℕ) : ContinuousOn (coordinates m ∘ w) I :=
    ((hyC m).add (hvC m)).congr fun s hs =>
      coordinates_add ((hyB s (hSub hs)).2 m) (hvS s (hSub hs) m)
  have hCy (s : ℝ) (hs : s ∈ I) : SmoothEnergy (C (y s)) :=
    newton_centre_smooth c (hyB s (hSub hs)).2
  have hCv (s : ℝ) (hs : s ∈ I) : SmoothEnergy (C (v s)) :=
    newton_centre_smooth c (hvS s (hSub hs))
  have hCw (s : ℝ) (hs : s ∈ I) : SmoothEnergy (C (w s)) :=
    newton_centre_smooth c (hwS s hs)
  refine ⟨fun s hs m => x_add (x_sub (x_sub (hCw s hs m) (hCy s hs m)) (hCv s hs m))
    (hvS s (hSub hs) m), ?_, ?_⟩
  · obtain ⟨Ky, hKy, hBy⟩ := centre_orders c isCompact_Icc
      (fun s hs => (hyB s (hSub hs)).2) hyC 6
    obtain ⟨Kv, hKv, hBv⟩ := centre_orders c isCompact_Icc (fun s hs => hvS s (hSub hs)) hvC 6
    obtain ⟨Kw, hKw, hBw⟩ := centre_orders c isCompact_Icc hwS hwC 6
    obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (hvC 6)
    let M := Real.sqrt (Fintype.card Component) * max 0 N
    have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
    refine ⟨Kw + Ky + Kv + M, by positivity, ?_⟩
    intro s hs
    have hV : xNorm 6 (v s) ≤ M := (xNorm_le_coordinates (hvS s (hSub hs) 6)).trans
      (mul_le_mul_of_nonneg_left ((hN s hs).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    have h₁ := x_sub (hCw s hs 6) (hCy s hs 6)
    have h₂ := x_sub h₁ (hCv s hs 6)
    have hB₁ := (xNorm_sub_le_add (hCw s hs 6) (hCy s hs 6)).trans
      (add_le_add (hBw s hs) (hBy s hs))
    have hB₂ := (xNorm_sub_le_add h₁ (hCv s hs 6)).trans (add_le_add hB₁ (hBv s hs))
    exact (xNorm_add_le h₂ (hvS s (hSub hs) 6)).trans (add_le_add hB₂ hV)
  · have hCurves (s : ℝ) (hs : s ∈ I) :
        ∃ d : Amp, X 2 d ∧
          coordinates 2 d = coordinates 2 (l s) - A (coordinates 2 (y s)) (coordinates 2 (l s)) -
            A (coordinates 2 (v s)) (coordinates 2 (g s)) ∧
          X 2 (vectorField d) ∧ HasDerivAt (coordinates 2 ∘ z) (coordinates 2 (vectorField d)) s := by
      have hS := hSub hs
      have hgs : SmoothEnergy (g s) := G.grad_smoothEnergy (hyB s hS).1 (hyB s hS).2
      have hls : SmoothEnergy (l s) := G.linearization_smoothEnergy (hyB s hS).1 (hyB s hS).2 (hvS s hS)
      have hNear : ∀ᶠ t in 𝓝 s, X 2 (y t) ∧ X 2 (v t) := by
        have hJ : J ∈ 𝓝 s := Icc_mem_nhds (hOpen hs).1 (hOpen hs).2
        filter_upwards [hJ] with t ht
        exact ⟨(hyB t ht).2 2, hvS t ht 2⟩
      exact orbit_shear_velocity c hNear (hgs 2) (hls 2)
        (newton_vector_smooth hgs 2) (newton_vector_smooth hls 2)
        (solves_coordinates_hasDerivAt hy 2 s hS) ((hv s (abs_le.mpr hS)).2 2)
    let D (s : ℝ) := if hs : s ∈ I then (hCurves s hs).choose else 0
    have hD (s : ℝ) (hs : s ∈ I) : X 2 (D s) ∧
        coordinates 2 (D s) = coordinates 2 (l s) - A (coordinates 2 (y s)) (coordinates 2 (l s)) -
          A (coordinates 2 (v s)) (coordinates 2 (g s)) ∧
        X 2 (vectorField (D s)) ∧ HasDerivAt (coordinates 2 ∘ z) (coordinates 2 (vectorField (D s))) s := by
      simpa only [D, dite_eq_left hs] using (hCurves s hs).choose_spec
    refine ⟨D, ?_, hD⟩
    have hgC : ContinuousOn (coordinates 2 ∘ g) I :=
      (G.contDiffOn_grad hyB hyD 2).continuousOn.mono hSub
    have hlC : ContinuousOn (coordinates 2 ∘ l) I :=
      (G.contDiffOn_linearization hyB hvS hyD hvD 2).continuousOn.mono hSub
    have hAy : ContinuousOn (fun s => A (coordinates 2 (y s))) I :=
      A.continuous.comp_continuousOn (hyC 2)
    have hAv : ContinuousOn (fun s => A (coordinates 2 (v s))) I :=
      A.continuous.comp_continuousOn (hvC 2)
    exact ((hlC.sub (hAy.clm_apply hlC)).sub (hAv.clm_apply hgC)).congr
      fun s hs => (hD s hs).2.1

end QG.Scalar.Dynamics.Einstein
