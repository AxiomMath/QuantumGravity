import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Fields.Operators.ShiftPlane
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Compact finite box sums, saturated in the physical amplitude class. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open Geometry.DifferenceProof (amplitudeReal pairRealRight pairSumRight real_smul_amp)
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private ampLp_finite_sum from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false

/-- Finite real box sums give compact families in physical L² and preserve
vanishing of the pairing with each summand. -/
theorem flight_box_sum {ι : Type} [Fintype ι] (M : ℝ)
    {K : Set Amp} (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f) :
    ∃ D : Set Amp, IsCompact (ampLp '' D) ∧ (∀ f ∈ D, Amplitude f) ∧
      ∀ (c : ι → ℝ) (u : ι → Amp), (∀ i, |c i| ≤ M) → (∀ i, u i ∈ K) →
      ∀ f : Amp, f =ᵐ[volume] (∑ i, c i • u i) → f ∈ D ∧
        ∀ a : Amp, Amplitude a → (∀ i, pairAmp a (u i) = 0) → pairAmp a f = 0 := by
  let D : Set Amp := {f | ∃ (c : ι → ℝ) (u : ι → Amp),
    (∀ i, |c i| ≤ M) ∧ (∀ i, u i ∈ K) ∧ f =ᵐ[volume] (∑ i, c i • u i)}
  have hLift (c : ι → ℝ) (u : ι → Amp) (hu : ∀ i, u i ∈ K) {f : Amp}
      (he : f =ᵐ[volume] (∑ i, c i • u i)) :
      Amplitude f ∧ ampLp f = ∑ i, (c i : ℂ) • ampLp (u i) := by
    obtain ⟨hSum, hSumLp⟩ := ampLp_finite_sum Finset.univ (fun i => c i • u i)
      (fun i => amplitudeReal (c i) (hValid _ (hu i)))
    have hf := amplitude_of_ae_eq hSum he.symm
    refine ⟨hf, (ampLp_congr hf hSum he).trans (hSumLp.trans ?_)⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_smul_amp, ampLp_smul _ (hValid _ (hu i))]
  let C : Set (ι → ℝ) := {c | ∀ i, c i ∈ Icc (-M) M}
  let U : Set (ι → RealFrameAmbient) := {v | ∀ i, v i ∈ ampLp '' K}
  let P (p : (ι → ℝ) × (ι → RealFrameAmbient)) : RealFrameAmbient :=
    ∑ i, (p.1 i : ℂ) • p.2 i
  have hC : IsCompact C := isCompact_pi_infinite fun _ => isCompact_Icc
  have hU : IsCompact U := isCompact_pi_infinite fun _ => hK
  have hP : Continuous P :=
    continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).smul
        ((continuous_apply i).comp continuous_snd)
  have hImage : ampLp '' D = P '' (C ×ˢ U) := by
    ext v
    constructor
    · rintro ⟨f, ⟨c, u, hc, hu, he⟩, rfl⟩
      exact ⟨(c, fun i => ampLp (u i)),
        ⟨fun i => abs_le.mp (hc i), fun i => mem_image_of_mem ampLp (hu i)⟩,
        (hLift c u hu he).2.symm⟩
    · rintro ⟨⟨c, v⟩, ⟨hc, hv⟩, rfl⟩
      have hRep (i : ι) : ∃ a ∈ K, ampLp a = v i := hv i
      choose u hu hClass using hRep
      refine ⟨∑ i, c i • u i,
        ⟨c, u, (fun i => abs_le.mpr (hc i)), hu, EventuallyEq.rfl⟩, ?_⟩
      simpa only [P, hClass] using (hLift c u hu EventuallyEq.rfl).2
  refine ⟨D, hImage ▸ (hC.prod hU).image hP, ?_, ?_⟩
  · rintro f ⟨c, u, _, hu, he⟩
    exact (hLift c u hu he).1
  · intro c u hc hu f he
    refine ⟨⟨c, u, hc, hu, he⟩, ?_⟩
    intro a ha hZero
    rw [realFrame_pair_congr EventuallyEq.rfl he,
      pairSumRight Finset.univ (fun i _ => amplitudeReal (c i) (hValid _ (hu i))) ha]
    simp only [pairRealRight, hZero, mul_zero, Finset.sum_const_zero]

end QG.Scalar.Fields
