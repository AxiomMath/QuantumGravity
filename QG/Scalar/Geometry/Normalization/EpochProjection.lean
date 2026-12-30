import QG.ScalarModel.BlackHoles.Epoch
import QG.Boson.AmpSpace
import QG.Scalar.Geometry.Normalization.Blocks

/-! The complex L² limit of every real frame and equivariance of its
finite compressions on invariant blocks. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Scalar.Geometry
open ScalarModel hiding part
open ScalarModel.BH.Composite Boson

/-- The complex version of the screen subspace from Boson.LabelDensity. -/
def amplitudeSpace : Submodule ℂ RealFrameAmbient where
  carrier := {v | ∀ᵐ k ∂volume, Screen k (frameRep v k)}
  zero_mem' := by
    filter_upwards [realFrame_rep_zero] with k hk
    rw [hk]
    exact screen_zero k
  add_mem' := by
    intro v w hv hw
    filter_upwards [hv, hw, frameRep_add v w] with k hvk hwk hk
    rw [hk]
    exact screen_add hvk hwk
  smul_mem' := by
    intro c v hv
    filter_upwards [hv, frameRep_smul c v] with k hvk hk
    rw [hk]
    exact screen_smul c hvk

private theorem amplitudeSpace_closed : IsClosed (amplitudeSpace : Set RealFrameAmbient) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, _, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hvalid (m : ℕ) : ∀ᵐ k ∂volume, Screen k (frameRep (v (u m)) k) := hv (u m)
  change ∀ᵐ k ∂volume, Screen k (frameRep w k)
  filter_upwards [hu, ae_all_iff.2 hvalid] with k hk hsk
  change frameRep w k ∈ {v : Fibre | Screen k v}
  refine (frame_screen_closed k).mem_of_tendsto
    (b := atTop) (f := fun m => frameRep (v (u m)) k) ?_ (Eventually.of_forall hsk)
  exact tendsto_pi_nhds.mpr fun a =>
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).continuousAt.tendsto.comp hk

instance : CompleteSpace amplitudeSpace := amplitudeSpace_closed.completeSpace_coe

def amplitudePoint {f : Amp} (hf : Amplitude f) : amplitudeSpace :=
  ⟨ampLp f, by
    filter_upwards [hf.2, frameRep_ampLp hf] with k hsk hk
    exact hk ▸ hsk⟩

theorem amplitudePoint_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪amplitudePoint hf, amplitudePoint hg⟫_ℂ = pairAmp f g := ampLp_inner hf hg

private theorem point_repr (v : amplitudeSpace) :
    ∃ f, ∃ hf : Amplitude f, amplitudePoint hf = v := by
  let f := frameRep (v : RealFrameAmbient)
  have hf : Amplitude f := ⟨fun a =>
    (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp (v : RealFrameAmbient), v.2⟩
  exact ⟨f, hf, Subtype.ext (frameRep_ext (frameRep_ampLp hf))⟩

variable (p : Prior)

theorem priorBasis : ∃ b : HilbertBasis ℕ ℂ amplitudeSpace,
    ∀ i, b i = amplitudePoint (p.modes.2 i).1 := by
  let e := fun i => amplitudePoint (p.modes.2 i).1
  have he : Orthonormal ℂ e := orthonormal_iff_ite.mpr fun i j =>
    (amplitudePoint_inner _ _).trans (p.modes.1.2.1 i j)
  have hall : ⊤ ≤ (Submodule.span ℂ (range e)).topologicalClosure := by
    apply ge_of_eq
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨f, hf, rfl⟩ := point_repr v
    have h : ∀ i, pairAmp (p.e i) f = 0 := by
      intro i
      rw [← amplitudePoint_inner (p.modes.2 i).1 hf]
      exact (Submodule.mem_orthogonal _ _).mp hv (e i)
        (Submodule.subset_span (mem_range_self i))
    apply Subtype.ext
    change ampLp f = (0 : RealFrameAmbient)
    rw [ampLp_congr hf zero_amplitude (real_frame_complex_total p.modes.1 hf h), ampLp_zero]
  exact ⟨HilbertBasis.mk he hall, fun i => by simp [e]⟩

theorem part_amplitude {f : Amp} (n : ℕ) : Amplitude (part p n f) :=
  Finset.sum_induction _ Amplitude (fun _ _ => amplitude_add) zero_amplitude
    (fun i _ => amplitude_smul _ (p.modes.2 i).1)

private theorem ampLp_sum {ι : Type} (s : Finset ι) (v : ι → Amp)
    (h : ∀ i, Amplitude (v i)) :
    ampLp (∑ i ∈ s, v i) = ∑ i ∈ s, ampLp (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : Amplitude (∑ j ∈ s, v j) :=
      Finset.sum_induction _ Amplitude (fun _ _ => amplitude_add) zero_amplitude (fun j _ => h j)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ampLp_add (h i) hs, ih]

/-- Every supplied real frame is total for complex amplitudes. The increasing
counts allow a single subsequence of partial sums for every input. -/
theorem part_limit {f : Amp} (hf : Amplitude f) :
    L2Limit atTop (fun n => part p n f) f := by
  refine ⟨hf, Eventually.of_forall (part_amplitude p),
    (ampLp_tendsto (fun n => part_amplitude p n) hf).mp ?_⟩
  obtain ⟨b, hb⟩ := priorBasis p
  have h := (b.hasSum_repr (amplitudePoint hf)).tendsto_sum_nat.comp p.grows.tendsto_atTop
  apply ((amplitudeSpace.subtypeL.continuous.tendsto _).comp h).congr
  intro n
  simp only [Function.comp_apply, part, map_sum, map_smul, b.repr_apply_apply, hb,
    amplitudePoint_inner, ampLp_sum _ _ (fun i => amplitude_smul _ (p.modes.2 i).1),
    ampLp_smul _ (p.modes.2 _).1]
  rfl

/-- Actual function space of the admitted probes before passage to a.e. classes. -/
def probeSpan (n : ℕ) := Submodule.span ℂ (p.e '' Iio (p.count n))

theorem part_mem (n : ℕ) (f : Amp) : part p n f ∈ probeSpan p n :=
  Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)

private theorem pair_part {n : ℕ} {f v : Amp} (hf : Amplitude f)
    (hv : v ∈ probeSpan p n) : Amplitude v ∧ pairAmp v (part p n f) = pairAmp v f := by
  have hp := part_amplitude (f := f) p n
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    have he := (p.modes.2 i).1
    refine ⟨he, ?_⟩
    rw [← ampLp_inner he hp, part, ampLp_sum _ _ (fun j => amplitude_smul _ (p.modes.2 j).1),
      inner_sum]
    have hi' : i < p.count n := hi
    simp [ampLp_smul _ (p.modes.2 _).1, inner_smul_right, ampLp_inner he (p.modes.2 _).1,
      p.modes.1.2.1, hi']
  | zero => exact ⟨zero_amplitude, by simp [pairAmp]⟩
  | add u v _ _ hu hv =>
    refine ⟨amplitude_add hu.1 hv.1, ?_⟩
    rw [pair_add_left hu.1 hv.1 hp, pair_add_left hu.1 hv.1 hf, hu.2, hv.2]
  | smul c v _ hv =>
    exact ⟨amplitude_smul c hv.1, by rw [pair_smul_left, pair_smul_left, hv.2]⟩

private theorem part_unique {n : ℕ} {f v : Amp} (hf : Amplitude f)
    (hv : v ∈ probeSpan p n) (h : ∀ w ∈ probeSpan p n, pairAmp w v = pairAmp w f) :
    part p n f =ᵐ[volume] v := by
  have hp := part_amplitude (f := f) p n
  have hv' := (pair_part p hf hv).1
  have hm := (probeSpan p n).sub_mem (part_mem p n f) hv
  have hd := (pair_part p hf hm).1
  have hz : ampLp (part p n f - v) = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [ampLp_sub hp hv']
    conv_lhs => lhs; rw [← ampLp_sub hp hv']
    rw [inner_sub_right, ampLp_inner hd hp, ampLp_inner hd hv', (pair_part p hf hm).2,
      h _ hm, sub_self]
  have hrep := frameRep_ampLp hd
  rw [hz] at hrep
  filter_upwards [hrep.symm.trans realFrame_rep_zero] with k hk using sub_eq_zero.mp hk

/-- Stability is checked in the finite span of the original smooth
representatives. Projection identities on arbitrary input are a.e. -/
structure Invariant (V : Submodule ℂ Amp) : Prop where
  sign : ∀ f ∈ V, signAmp f ∈ V
  mate : ∀ f ∈ V, realMate f ∈ V
  rotations : ∀ A : Lorentz, A.L (1, 0) = (1, 0) → ∀ f ∈ V, transformAmp A f ∈ V

theorem complete_of_invariant (h : ∀ n, Invariant (probeSpan p n)) :
    ScalarModel.BH.Composite.complete p := by
  intro f hf
  refine ⟨part_limit p hf, fun n => ?_⟩
  have hm := part_mem p n f
  have hp := part_amplitude (f := f) p n
  refine ⟨part_unique p (sign_valid hf) ((h n).sign _ hm) ?_,
    part_unique p (mate_valid hf) ((h n).mate _ hm) ?_, fun A hA => ?_⟩
  · intro v hv
    have he := (pair_part p hf ((h n).sign _ hv)).2
    rw [← sign_pair v (signAmp _), ← sign_pair v (signAmp f),
      sign_involutive, sign_involutive, he]
  · intro v hv
    have he := (pair_part p hf ((h n).mate _ hv)).2
    apply (starRingEnd ℂ).injective
    rw [← mate_pair, ← mate_pair, mate_involutive, mate_involutive, he]
  · refine part_unique p (transform_valid A hf) ((h n).rotations A hA _ hm) ?_
    intro v hv
    have hv' := (pair_part p hf hv).1
    have hi : (inverseBoost A).L (1,0) = (1,0) :=
      A.L.symm_apply_eq.mpr hA.symm
    have he := (pair_part p hf ((h n).rotations _ hi _ hv)).2
    rw [← transform_pair (inverseBoost A) hv' (transform_valid A hp),
        ← transform_pair (inverseBoost A) hv' (transform_valid A hf),
        realFrame_pair_congr EventuallyEq.rfl (transform_inverse A hp),
        realFrame_pair_congr EventuallyEq.rfl (transform_inverse A hf), he]

end QG.Scalar.Geometry
