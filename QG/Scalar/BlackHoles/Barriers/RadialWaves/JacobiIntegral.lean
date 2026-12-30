import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiLocalQuadratic
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiRegular
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The boundary divergence has zero integral for the canonical compact tests. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

theorem vacMetric_density_one {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5) (p : Plane) :
    density (vacMetric 1 b) p = 1 := by
  simp [density, vacMetric_det_one_negative hb]

private theorem tsupport_subset_of_vanishes {f : Radial} {K : Set Plane} (hK : IsClosed K)
    (hf : ∀ p ∉ K, f p = 0) : tsupport f ⊆ K := by
  refine closure_minimal (fun p hp => ?_) hK
  by_contra h
  exact hp (hf p h)

private theorem global_smooth_of_tsupport {f : Radial} {N : Set Plane} (hsub : tsupport f ⊆ N)
    (hf : ∀ p ∈ N, ContDiffAt ℝ ∞ f p) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ N
  · exact hf p hp
  · have hout : p ∉ tsupport f := fun h => hp (hsub h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hout)

theorem variationBoundary_tsupport (g : Base) (i : ModeIndex) (h : Radial)
    (V : Base) (u : Radial) (j : Idx) :
    tsupport (variationBoundary g i h V u j) ⊆ tsupport V ∪ tsupport u := by
  apply tsupport_subset_of_vanishes ((isClosed_tsupport V).union (isClosed_tsupport u))
  intro p hp
  have hv' : p ∉ tsupport V := fun hv => hp (Or.inl hv)
  have hu' : p ∉ tsupport u := fun hu => hp (Or.inr hu)
  have hv := image_eq_zero_of_notMem_tsupport hv'
  have hu := image_eq_zero_of_notMem_tsupport hu'
  have hdu (k : Idx) : part k u p = 0 := by
    simp only [part, fderiv_of_notMem_tsupport ℝ hu', zero_apply]
  simp [variationBoundary, volumeVariation, gradientVariation, contraction, raised, Matrix.mulVec,
    dotProduct, hv, hu, hdu]

private theorem integrable_part_of_compact {W : Radial} (hW : ContDiff ℝ ∞ W)
    (hK : HasCompactSupport W) (j : Idx) : Integrable (part j W) := by
  have hc : Continuous (part j W) := continuous_iff_continuousAt.mpr fun p =>
    (relative_fderiv_smoothAt hW.contDiffAt (planeUnit j)).continuousAt
  exact hc.integrable_of_hasCompactSupport (hK.fderiv_apply ℝ (planeUnit j))

private theorem integral_part_eq_zero {W : Radial} (hW : ContDiff ℝ ∞ W)
    (hK : HasCompactSupport W) (j : Idx) : (∫ p, part j W p) = 0 := by
  have h₁ : Integrable (fun p => fderiv ℝ (fun _ : Plane => (1 : ℝ)) p (planeUnit j) * W p) := by
    simp
  have h₂ : Integrable (fun p => (1 : ℝ) * fderiv ℝ W p (planeUnit j)) := by
    simp only [one_mul]
    exact integrable_part_of_compact hW hK j
  have h₃ : Integrable (fun p => (1 : ℝ) * W p) := by
    simpa only [one_mul] using hW.continuous.integrable_of_hasCompactSupport hK
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun _ _ => differentiableAt_const _) (fun p _ => hW.differentiable (by simp) p)
  simpa [part] using h

theorem integral_planeDivergence_eq_zero {W : Idx → Radial} {N : Set Plane}
    (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hK : ∀ j, HasCompactSupport (W j))
    (hsub : ∀ j, tsupport (W j) ⊆ N) :
    (∫ p in N, planeDivergence W p) = 0 := by
  simp only [planeDivergence]
  rw [integral_finsetSum _ (fun j _ => (integrable_part_of_compact (hW j) (hK j) j).integrableOn)]
  apply Finset.sum_eq_zero
  intro j _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := part j (W j))]
  · exact integral_part_eq_zero (hW j) (hK j) j
  · intro p hp
    have hout : p ∉ tsupport (W j) := fun h => hp (hsub j h)
    simp only [part, fderiv_of_notMem_tsupport ℝ hout, zero_apply]

/-- Compactly supported divergence terms in the first variation vanish
in a chart of unit volume density. -/
theorem jacobi_of_divergence_on {g : Base} {ζ : ℝ → ℝ} {s : Species} {l : ℕ}
    {N : Set Plane} {h : Radial} {A : Base} {B : Radial}
    (W : Base → Radial → Idx → Radial) (hN : IsOpen N) (hDensity : ∀ p ∈ N, density g p = 1)
    (hA : ContDiffOn ℝ ∞ A N) (hB : ContDiffOn ℝ ∞ B N)
    (hSupport : ∀ V u j, tsupport (W V u j) ⊆ tsupport V ∪ tsupport u)
    (hSmooth : ∀ V u, ContDiff ℝ ∞ V → ContDiff ℝ ∞ u →
      ∀ p ∈ N, ∀ j, ContDiffAt ℝ ∞ (W V u j) p)
    (hVar : ∀ (V : Base) (u : Radial), (∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u) →
      (∀ p, (V p).IsSymm) → ∀ p ∈ N,
      h p * deriv (fun t : ℝ => potential ζ s l (g + t • V) (Prod.snd + t • u) p) 0 =
        contraction (A p) (V p) + B p * u p + planeDivergence (W V u) p) :
    jacobi ζ s l g Prod.snd h N A B := by
  intro V u hTest hVcompact hucompact hsub hSymm
  let K := tsupport V ∪ tsupport u
  let f (p : Plane) := contraction (A p) (V p) + B p * u p
  have hV := contDiff_infty.mpr fun j => (hTest j).1
  have hu := contDiff_infty.mpr fun j => (hTest j).2
  have hK : IsCompact K := hVcompact.union hucompact
  have hWt (j : Idx) : tsupport (W V u j) ⊆ K := hSupport V u j
  have hW (j : Idx) : ContDiff ℝ ∞ (W V u j) := global_smooth_of_tsupport ((hWt j).trans hsub)
    fun p hP => hSmooth V u hV hu p hP j
  have hWc (j : Idx) : HasCompactSupport (W V u j) := hK.of_isClosed_subset (isClosed_tsupport _) (hWt j)
  have hzero := integral_planeDivergence_eq_zero hW hWc (fun j => (hWt j).trans hsub)
  have hD : IntegrableOn (planeDivergence (W V u)) N :=
    (integrable_finsetSum' Finset.univ (fun j _ => integrable_part_of_compact (hW j) (hWc j) j)).integrableOn
  have hft : tsupport f ⊆ K := by
    apply tsupport_subset_of_vanishes hK.isClosed
    intro p hp'
    have hv : V p = 0 := image_eq_zero_of_notMem_tsupport fun hv => hp' (Or.inl hv)
    have hu' : u p = 0 := image_eq_zero_of_notMem_tsupport fun hu' => hp' (Or.inr hu')
    simp [f, contraction, hv, hu']
  have hfs : ContDiff ℝ ∞ f := global_smooth_of_tsupport (hft.trans hsub) fun p hP => by
    have hNp := hN.mem_nhds hP
    exact (contraction_smoothAt (hA.contDiffAt hNp) hV.contDiffAt).add
      ((hB.contDiffAt hNp).mul hu.contDiffAt)
  have hf : IntegrableOn f N := (hfs.continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _) hft)).integrableOn
  calc
    _ = (∫ p in N, f p) := setIntegral_congr_fun hN.measurableSet fun p hp => by
      rw [hDensity p hp, mul_one]
    _ = (∫ p in N, f p + planeDivergence (W V u) p) := by
      rw [integral_add hf hD, hzero, add_zero]
    _ = _ := setIntegral_congr_fun hN.measurableSet fun p hp => by
      rw [hDensity p hp, mul_one, hVar V u hTest hSymm p hp]

/-- A pointwise first-variation identity with the canonical boundary term
implies the Jacobi identity for all allowed smooth compact test directions. -/
theorem jacobi_of_divergence {b : ℝ → ℝ} {i : ModeIndex} {N : Set Plane} {h : Radial}
    (hb : step (fun r => (1-b r)/2) 3 5) (hN : IsOpen N) (hp : ∀ p ∈ N, 0 < p.2)
    (hh : ContDiffOn ℝ ∞ h N) :
    let g := vacMetric 1 b
    (∀ (V : Base) (u : Radial), (∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u) →
      (∀ p, (V p).IsSymm) → ∀ p ∈ N,
      h p * deriv (fun t : ℝ => potential (fun _ => 1) i.type i.degree
        (g + t • V) (Prod.snd + t • u) p) 0 =
        contraction (jacobiMetric g i h p) (V p) + jacobiRadius g i h p * u p +
          planeDivergence (variationBoundary g i h V u) p) →
    jacobi (fun _ => 1) i.type i.degree g Prod.snd h N (jacobiMetric g i h) (jacobiRadius g i h) := by
  dsimp only
  intro hVar
  refine jacobi_of_divergence_on (variationBoundary (vacMetric 1 b) i h) hN
    (fun p _ => vacMetric_density_one hb p) (jacobiMetric_smooth hb i hN hp hh)
    (jacobiRadius_smooth hb i hN hp hh) (variationBoundary_tsupport _ _ _) ?_ hVar
  intro V u hV hu p hpN j
  exact variationBoundary_smoothAt hb i (hp p hpN) (hh.contDiffAt (hN.mem_nhds hpN))
    hV.contDiffAt hu.contDiffAt j

end QG.Scalar.Barriers
