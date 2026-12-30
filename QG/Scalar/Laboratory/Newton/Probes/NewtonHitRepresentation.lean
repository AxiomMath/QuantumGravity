import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMatrixRows
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTransfer

/-! Every finite polynomial on a total count square has one supporting
orthonormal list and an occupation matrix for that list. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def hitSupportedModes (V : Set Space3) : Submodule ℂ RealFrameAmbient where
  carrier := {u | ∃ (f : Amp), Amplitude f ∧ (∀ᵐ k ∂volume, k ∉ V → f k = 0) ∧ ampLp f = u}
  zero_mem' := ⟨0,zero_amplitude,Eventually.of_forall fun _ _ => rfl,ampLp_zero⟩
  add_mem' := by
    rintro u v ⟨f,hf,hV,rfl⟩ ⟨g,hg,hV',rfl⟩
    refine ⟨f+g,amplitude_add hf hg,?_,ampLp_add hf hg⟩
    filter_upwards [hV,hV'] with k hk hk' h
    change f k + g k = 0
    rw [hk h,hk' h,add_zero]
  smul_mem' := by
    rintro z u ⟨f,hf,hV,rfl⟩
    refine ⟨z • f,amplitude_smul z hf,?_,ampLp_smul z hf⟩
    filter_upwards [hV] with k hk h
    change z • f k = 0
    rw [hk h,smul_zero]

private theorem hit_mode_union {s t : Finset RealFrameAmbient} :
    Submodule.span ℂ (s : Set RealFrameAmbient) ≤
      Submodule.span ℂ (↑(s ∪ t) : Set RealFrameAmbient) ∧
    Submodule.span ℂ (t : Set RealFrameAmbient) ≤
      Submodule.span ℂ (↑(s ∪ t) : Set RealFrameAmbient) := by
  constructor
  · apply Submodule.span_mono
    exact fun _ h => Finset.mem_union_left _ h
  · apply Submodule.span_mono
    exact fun _ h => Finset.mem_union_right _ h

private theorem hit_finite_modes {V : Set Space3} {A : ℕ → Op completedHilbert}
    (hA : A ∈ newtonHitAlgebra V) :
    ∃ s : Finset RealFrameAmbient, (↑s : Set RealFrameAmbient) ⊆ hitSupportedModes V ∧
      A ∈ newtonHitModeAlgebra (Submodule.span ℂ (↑s : Set RealFrameAmbient)) := by
  unfold newtonHitAlgebra at hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨f,hf,hV,hEq⟩ := hA
    refine ⟨{ampLp f},?_,Algebra.subset_adjoin ⟨f,hf,?_,hEq⟩⟩
    · intro x hx
      have hx' : x = ampLp f := Finset.mem_singleton.mp hx
      exact ⟨f,hf,hV,hx'.symm⟩
    · exact Submodule.subset_span (Finset.mem_singleton_self _)
  | algebraMap z =>
    refine ⟨∅,by simp,(newtonHitModeAlgebra _).algebraMap_mem z⟩
  | add A B _ _ hA hB =>
    obtain ⟨s,hs,ha⟩ := hA
    obtain ⟨t,ht,hb⟩ := hB
    obtain ⟨hs',ht'⟩ := hit_mode_union (s := s) (t := t)
    refine ⟨s ∪ t,?_,(newtonHitModeAlgebra _).add_mem
      (newtonHitModeAlgebra_mono hs' ha) (newtonHitModeAlgebra_mono ht' hb)⟩
    intro u hu
    exact (Finset.mem_union.mp hu).elim (@hs u) (@ht u)
  | mul A B _ _ hA hB =>
    obtain ⟨s,hs,ha⟩ := hA
    obtain ⟨t,ht,hb⟩ := hB
    obtain ⟨hs',ht'⟩ := hit_mode_union (s := s) (t := t)
    refine ⟨s ∪ t,?_,(newtonHitModeAlgebra _).mul_mem
      (newtonHitModeAlgebra_mono hs' ha) (newtonHitModeAlgebra_mono ht' hb)⟩
    intro u hu
    exact (Finset.mem_union.mp hu).elim (@hs u) (@ht u)

private theorem hit_orthonormal_modes {V : Set Space3} (s : Finset RealFrameAmbient)
    (hs : (↑s : Set RealFrameAmbient) ⊆ hitSupportedModes V) :
    ∃ (d : ℕ) (e : Fin d → Amp), (∀ i, Amplitude (e i)) ∧
      (∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) ∧
      Submodule.span ℂ (↑s : Set RealFrameAmbient) ≤
        Submodule.span ℂ (range fun i => ampLp (e i)) := by
  let K := Submodule.span ℂ (↑s : Set RealFrameAmbient)
  let : FiniteDimensional ℂ K := Module.Finite.span_of_finite _ s.finite_toSet
  let b := stdOrthonormalBasis ℂ K
  have hK : K ≤ hitSupportedModes V := Submodule.span_le.mpr hs
  have hb (i : Fin (Module.finrank ℂ K)) :
      ∃ (f : Amp), Amplitude f ∧ (∀ᵐ k ∂volume, k ∉ V → f k = 0) ∧ ampLp f = (b i : K) :=
    hK (b i).property
  choose e he hV heq using hb
  refine ⟨Module.finrank ℂ K,e,he,?_,hV,?_⟩
  · intro i j
    rw [← ampLp_inner (he i) (he j),heq i,heq j]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro v hv
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    let u : K := ⟨v,hv⟩
    refine ⟨fun i => b.repr u i,?_⟩
    simp_rw [heq]
    change (∑ i, b.repr u i • K.subtype (b i)) = K.subtype u
    simpa only [map_sum,map_smul] using congrArg K.subtype (b.sum_repr u)

/-- Every band-supported polynomial form has a representation on one finite
orthonormal mode list, with the sharp selected-output norm bound at every
lower total count. -/
theorem newton_hit_forms_representation {V : Set Space3} {n : ℕ} {X : Op completedHilbert}
    (hX : X ∈ newtonHitForms V n) :
    ∃ (d : ℕ) (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
      (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0),
      (∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) ∧
      (∃ B ∈ newtonHitMatrix e he ho, X = newtonHitQ n * B * newtonHitQ n) ∧
      ∀ k ≤ n, ‖newton_hit_occupation_cut completedSectors e he ho k * X‖ ≤ ‖newtonHitQ k * X‖ := by
  obtain ⟨A,hA,h⟩ := hX
  obtain ⟨s,hs,hAs⟩ := hit_finite_modes hA
  obtain ⟨d,e,he,ho,hV,hSpan⟩ := hit_orthonormal_modes s hs
  obtain ⟨B,hB,hRow⟩ := newton_hit_mode_matrix_rows e he ho (newtonHitModeAlgebra_mono hSpan hAs) n
  have hEq : X = newtonHitQ n * B * newtonHitQ n := by
    obtain ⟨m,hm,hr⟩ := (h.and hRow).exists
    rw [← hm,mul_assoc,hr,← mul_assoc]
  refine ⟨d,e,he,ho,hV,⟨B,hB,hEq⟩,?_⟩
  rw [hEq]
  exact fun k hk => newton_hit_matrix_transfer e he ho hB n k hk

end QG.Scalar.Laboratory
