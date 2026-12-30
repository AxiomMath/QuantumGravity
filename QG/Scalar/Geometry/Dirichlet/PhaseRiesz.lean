import QG.Scalar.Geometry.Dirichlet.FreeProjection
import QG.Scalar.Geometry.Normalization.EpochProjection
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Real Riesz representation of bounded phase loads by order-two free amplitudes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem coordinates_weighted_ae {y : Amp} (hy : X 2 y) :
    (fun k i => coordinates 2 y i k) =ᵐ[volume] xWeight 2 y := by
  have hi (i : Component) : ⇑(coordinates 2 y i) =ᵐ[volume] fun k => xWeight 2 y k i := by
    simp only [coordinates, dite_eq_left (hy.1 i)]
    exact (hy.1 i).coeFn_toLp
  filter_upwards [ae_all_iff.mpr hi] with k hk using funext hk

private def frameSingle (i : Component) : ℂ →L[ℂ] RealFrameFibre :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i 1)

private def frameCoordinates : Phase →L[ℂ] RealFrameAmbient :=
  ∑ i : Component, (frameSingle i).compLpL 2 (volume : Measure Space3) ∘L ContinuousLinearMap.proj i

private theorem frameCoordinates_ae (p : Phase) :
    frameRep (frameCoordinates p) =ᵐ[volume] fun k i => p i k := by
  let term (i : Component) := (frameSingle i).compLpL 2 (volume : Measure Space3) (p i)
  have hsum : frameCoordinates p = ∑ i, term i := by
    simp only [frameCoordinates, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, term]
  have hterm (i : Component) : ⇑(term i) =ᵐ[volume] fun k => frameSingle i (p i k) :=
    (frameSingle i).coeFn_compLpL (p i)
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, ae_all_iff.mpr hterm] with k hk hterms
  funext j
  change ((∑ i, term i) k) j = p j k
  rw [hk]
  change EuclideanSpace.proj j (∑ i, term i k) = p j k
  rw [map_sum]
  change (∑ i, (term i k) j) = p j k
  simp only [hterms, frameSingle, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.single_apply]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

private theorem freeSpace_screen {p : Phase} (hp : p ∈ freeSpace) :
    ∀ᵐ k ∂volume, Screen k (fun i => p i k) := by
  let screened := (amplitudeSpace.comap frameCoordinates.toLinearMap).restrictScalars ℝ
  have hc : IsClosed (amplitudeSpace : Set RealFrameAmbient) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace amplitudeSpace)).isClosed
  have hfree : freeSpace ≤ screened := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (hc.preimage frameCoordinates.continuous)
    rintro _ ⟨y, hy, rfl⟩
    change ∀ᵐ k ∂volume, Screen k (frameRep (frameCoordinates (coordinates 2 y)) k)
    filter_upwards [(hy 2).2, frameCoordinates_ae (coordinates 2 y),
      coordinates_weighted_ae (hy 2)] with k hs ha hb
    rw [ha, hb]
    exact hs
  have hs : ∀ᵐ k ∂volume, Screen k (frameRep (frameCoordinates p) k) := hfree hp
  filter_upwards [hs, frameCoordinates_ae p] with k hk he using he ▸ hk

theorem freeSpace_realize {p : Phase} (hp : p ∈ freeSpace) :
    ∃ y : Amp, X 2 y ∧ coordinates 2 y = p := by
  let y : Amp := fun k => (bracket k ^ 2)⁻¹ • (fun i => p i k)
  have hw : xWeight 2 y = fun k i => p i k := by
    funext k
    have hb : 0 < bracket k := by unfold bracket; positivity
    change bracket k ^ 2 • ((bracket k ^ 2)⁻¹ • (fun i => p i k)) = _
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_smul]
  have hy : X 2 y := by
    rw [X, hw]
    exact ⟨fun i => Lp.memLp (p i), freeSpace_screen hp⟩
  refine ⟨y, hy, funext fun i => Lp.ext ?_⟩
  have h := coordinates_weighted_ae hy
  rw [hw] at h
  filter_upwards [h] with k hk using congrFun hk i

private theorem phase_inner_pair {y v : Amp} (hy : X 2 y) (hv : X 2 v) :
    ⟪phaseEquiv.symm (coordinates 2 y), phaseEquiv.symm (coordinates 2 v)⟫_ℝ =
      (pairAmp (xWeight 2 y) (xWeight 2 v)).re := by
  let a := phaseEquiv.symm (coordinates 2 y)
  let b := phaseEquiv.symm (coordinates 2 v)
  let f (i : Component) (k : Space3) := ⟪a i k, b i k⟫_ℂ
  have hi (i : Component) : Integrable (f i) volume := L2.integrable_inner (a i) (b i)
  change ⟪a, b⟫_ℝ = _
  rw [PiLp.inner_apply]
  calc
    (∑ i, ⟪a i, b i⟫_ℝ) = ∑ i, (∫ k, f i k).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [L2.inner_def]
      exact integral_re (hi i)
    _ = (∫ k, ∑ i, f i k).re := by
      change (∑ i, Complex.reCLM (∫ k, f i k)) = Complex.reCLM (∫ k, ∑ i, f i k)
      rw [← map_sum Complex.reCLM, integral_finsetSum Finset.univ (fun i _ => hi i)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [coordinates_weighted_ae hy, coordinates_weighted_ae hv] with k hk hl
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f, a, b]
      change ⟪coordinates 2 y i k, coordinates 2 v i k⟫_ℂ = _
      rw [congrFun hk i, congrFun hl i, RCLike.inner_apply']

private def phaseRepresent : (Phase →L[ℝ] ℝ) →L[ℝ] HilbertPhase :=
  (InnerProductSpace.toDual ℝ HilbertPhase).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ HilbertPhase Phase ℝ).flip phaseEquiv.toContinuousLinearMap

/-- The Riesz representative on the closed free subspace, normalized for the physical pairing. -/
def phaseRiesz : (Phase →L[ℝ] ℝ) →L[ℝ] Phase :=
  (1 / 2 : ℝ) • (freeProjection ∘L phaseEquiv.toContinuousLinearMap ∘L phaseRepresent)

/-- Every bounded phase functional has an order-two energy gradient on free amplitudes. -/
theorem phaseRiesz_spec (l : Phase →L[ℝ] ℝ) :
    ∃ y : Amp, X 2 y ∧ coordinates 2 y = phaseRiesz l ∧
      ∀ v, X 2 v → l (coordinates 2 v) = 2 * (pairAmp (xWeight 2 y) (xWeight 2 v)).re := by
  have hp : phaseRiesz l ∈ freeSpace :=
    freeSpace.smul_mem _ (freeProjection_mem (phaseEquiv (phaseRepresent l)))
  obtain ⟨y, hy, hyc⟩ := freeSpace_realize hp
  refine ⟨y, hy, hyc, fun v hv => ?_⟩
  let w := phaseEquiv.symm (coordinates 2 v)
  have hw : w ∈ hilbertFreeSpace := by
    change phaseEquiv (phaseEquiv.symm (coordinates 2 v)) ∈ freeSpace
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using coordinates_mem_freeSpace hv
  have hrep : ⟪phaseRepresent l, w⟫_ℝ = l (coordinates 2 v) := by
    calc
      _ = l (phaseEquiv w) :=
        InnerProductSpace.toDual_symm_apply (x := w) (y := l.comp phaseEquiv.toContinuousLinearMap)
      _ = _ := congrArg l (phaseEquiv.apply_symm_apply (coordinates 2 v))
  rw [← phase_inner_pair hy hv, hyc]
  change l (coordinates 2 v) = 2 * ⟪phaseEquiv.symm
    ((1 / 2 : ℝ) • phaseEquiv (hilbertFreeSpace.starProjection
      (phaseEquiv.symm (phaseEquiv (phaseRepresent l))))), w⟫_ℝ
  rw [map_smul, phaseEquiv.symm_apply_apply, phaseEquiv.symm_apply_apply, real_inner_smul_left,
    hilbertFreeSpace.inner_starProjection_left_eq_right, hilbertFreeSpace.starProjection_eq_self_iff.mpr hw,
    hrep]
  ring

end QG.Scalar.Geometry.Dirichlet
