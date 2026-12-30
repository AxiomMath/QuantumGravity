import QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseChart
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! The closed complex one-body subspace supported on a momentum band. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Classical ComplexConjugate ENNReal Function InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson

/-- The full screened complex one-body space, restricted to the prescribed set of momenta. -/
def faceOneBodyBand (S : Set Space3) : Submodule ℂ RealFrameAmbient where
  carrier := {v | (∀ᵐ k ∂volume, Screen k (frameRep v k)) ∧
    (∀ᵐ k ∂volume, k ∉ S → frameRep v k = 0)}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · filter_upwards [realFrame_rep_zero] with k hk
      rw [hk]
      exact screen_zero k
    · filter_upwards [realFrame_rep_zero] with k hk
      exact fun _ => hk
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hv, hw, frameRep_add v w] with k hk hl he
      rw [he]
      exact screen_add hk hl
    · filter_upwards [hv', hw', frameRep_add v w] with k hk hl he h
      rw [he, Pi.add_apply, hk h, hl h, add_zero]
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hv, frameRep_smul c v] with k hk he
      rw [he]
      exact screen_smul c hk
    · filter_upwards [hv', frameRep_smul c v] with k hk he h
      rw [he, Pi.smul_apply, hk h, smul_zero]

theorem faceOneBodyBand_closed (S : Set Space3) :
    IsClosed (faceOneBodyBand S : Set RealFrameAmbient) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hs : ∀ᵐ k ∂volume, ∀ m, Screen k (frameRep (v (u m)) k) :=
    ae_all_iff.mpr fun m => (hv (u m)).1
  have hz : ∀ᵐ k ∂volume, ∀ m, k ∉ S → frameRep (v (u m)) k = 0 :=
    ae_all_iff.mpr fun m => (hv (u m)).2
  have hRep {k : Space3} (hk : Tendsto (fun m => v (u m) k) atTop (𝓝 (w k))) :
      Tendsto (fun m => frameRep (v (u m)) k) atTop (𝓝 (frameRep w k)) :=
    tendsto_pi_nhds.mpr fun i =>
      (PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp hk
  constructor
  · filter_upwards [hu, hs] with k hk hsk
    exact (frame_screen_closed k).mem_of_tendsto (hRep hk) (Eventually.of_forall hsk)
  · filter_upwards [hu, hz] with k hk hzk hOut
    exact isClosed_singleton.mem_of_tendsto (hRep hk) (Eventually.of_forall fun m => hzk m hOut)

instance (S : Set Space3) : CompleteSpace (faceOneBodyBand S) :=
  (faceOneBodyBand_closed S).completeSpace_coe

private instance : SecondCountableTopology RealFrameAmbient := by
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

instance (S : Set Space3) : SecondCountableTopology (faceOneBodyBand S) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Embed a supported physical amplitude as its Lebesgue L² class. -/
def faceAmpOfBand {S : Set Space3} (f : Amp) (hf : Amplitude f)
    (hS : ∀ᵐ k ∂volume, k ∉ S → f k = 0) : faceOneBodyBand S :=
  ⟨ampLp f, by
    constructor
    · filter_upwards [hf.2, frameRep_ampLp hf] with k hs he
      rwa [he]
    · filter_upwards [hS, frameRep_ampLp hf] with k hz he
      rwa [he]⟩

@[simp] theorem coe_faceAmpOfBand {S : Set Space3} (f : Amp) (hf : Amplitude f)
    (hS : ∀ᵐ k ∂volume, k ∉ S → f k = 0) :
    (faceAmpOfBand f hf hS : RealFrameAmbient) = ampLp f := rfl

theorem faceOneBodyBand_valid {S : Set Space3} (v : faceOneBodyBand S) :
    Amplitude (frameRep v) :=
  ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp
    (v : RealFrameAmbient), v.2.1⟩

theorem faceOneBodyBand_support {S : Set Space3} (v : faceOneBodyBand S) :
    ∀ᵐ k ∂volume, k ∉ S → frameRep v k = 0 := v.2.2

@[simp] theorem ampLp_faceOneBodyBand_rep {S : Set Space3} (v : faceOneBodyBand S) :
    ampLp (frameRep v) = (v : RealFrameAmbient) :=
  frameRep_ext (frameRep_ampLp (faceOneBodyBand_valid v))

private theorem faceOneBodyBand_countable_basis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [SecondCountableTopology E] (b : HilbertBasis ι ℂ E) :
    Countable ι := by
  let B (i : ι) := Metric.ball (b i) (1 / 2 : ℝ)
  have hDisj : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hInner : ⟪b i, b j⟫_ℂ = 0 := by
      rw [(orthonormal_iff_ite.mp b.orthonormal) i j, ite_eq_right hij]
    have hNorm : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, hInner]
      norm_num
    nlinarith [norm_nonneg (b i - b j)]
  exact hDisj.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

private theorem faceOneBodyBand_basis_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]
    (hInf : ¬ FiniteDimensional ℂ E) : Nonempty (HilbertBasis ℕ ℂ E) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  let : Countable ι := faceOneBodyBand_countable_basis b
  have : Infinite ι := by
    apply not_finite_iff_infinite.mp
    intro hFin
    let : Fintype ι := Fintype.ofFinite ι
    exact hInf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  obtain ⟨e⟩ := Function.Embedding.antisymm (Infinite.natEmbedding ι) ⟨g, hg⟩
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, b.dense_span]

/-- An infinite-dimensional closed subspace of the band has an orthonormal Hilbert basis
indexed by the natural numbers. -/
theorem faceOneBodyBand_basis {S : Set Space3} (V : Submodule ℂ (faceOneBodyBand S))
    [CompleteSpace V] (hInf : ¬ FiniteDimensional ℂ V) :
    Nonempty (HilbertBasis ℕ ℂ V) := by
  let : SecondCountableTopology V := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact faceOneBodyBand_basis_aux hInf

end QG.Scalar.Laboratory
