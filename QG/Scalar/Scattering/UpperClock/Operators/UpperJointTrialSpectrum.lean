import QG.Scalar.Scattering.UpperClock.Operators.UpperJointBoundedSpectrum
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! A joint trial resolution from the bounded shell trial and the physical
spatial momentum resolution. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical

open scoped Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum
  (boundedSpectrum boundedSpectrum_commutes boundedSpectrum_operator)
open QG.Scalar.Fields (bounded_commutes_of_events)

private def encodeMomentum (p : Space3) (i : Fin 3) : ℝ :=
  Real.arctan (p i)

private def decodeMomentum (p : Fin 3 → ℝ) : Space3 :=
  WithLp.toLp 2 (fun i => Real.tan (p i))

private theorem encodeMomentum_measurable : Measurable encodeMomentum :=
  Measurable.of_eval fun i => (Real.continuous_arctan.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)).measurable

private theorem decodeMomentum_measurable : Measurable decodeMomentum := by
  have htan : Measurable Real.tan := by
    rw [show Real.tan = Real.sin / Real.cos from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i => htan.comp (measurable_pi_apply i))

private theorem decode_encodeMomentum (p : Space3) : decodeMomentum (encodeMomentum p) = p := by
  apply PiLp.ext
  intro i
  exact Real.tan_arctan (p i)

private theorem arctanBorel : IsBoundedBorel (fun x : ℝ => (Real.arctan x : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp Real.continuous_arctan.measurable, Real.pi / 2, ?_⟩
  intro x
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

variable {H : Hilbert}

private theorem momentumCoord_measurable (i : Fin 3) : Measurable (fun p : Space3 => p i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

private def momentumCoord (P : Spectral H Space3) (i : Fin 3) : Spectrum H :=
  (marginal P (momentumCoord_measurable i)).spectral

private def boundedMomentum (P : Spectral H Space3) (i : Fin 3) : Op H :=
  (momentumCoord P i).bounded (fun e => (Real.arctan e : ℂ))

private theorem boundedMomentum_selfAdjoint (P : Spectral H Space3) (i : Fin 3) :
    IsSelfAdjoint (boundedMomentum P i) := by
  change (boundedMomentum P i).adjoint = boundedMomentum P i
  unfold boundedMomentum
  rw [boundedAdj _ arctanBorel]
  congr 1
  funext e
  exact Complex.conj_ofReal _

private theorem encodeMomentum_coordinate (P : Spectral H Space3) (i : Fin 3) :
    Spectrum.operator (marginal P ((measurable_pi_apply i).comp encodeMomentum_measurable)).spectral =
      everywhere (boundedMomentum P i) := by
  apply graphExt
  intro v w
  change Graph ((marginal P ((measurable_pi_apply i).comp encodeMomentum_measurable)).spectral.mult
    freq) v w ↔ _
  rw [marginalGraph _ ((measurable_pi_apply i).comp encodeMomentum_measurable) freqMeas]
  refine (marginalGraph P (momentumCoord_measurable i) arctanBorel.1 v w).symm.trans ?_
  change Graph ((momentumCoord P i).mult (fun e => (Real.arctan e : ℂ))) v w ↔ _
  rw [(momentumCoord P i).agrees _ arctanBorel]
  rfl

private theorem boundedMomentum_commutes (P : Spectral H Space3) (i j : Fin 3) :
    Commute (boundedMomentum P i) (boundedMomentum P j) := by
  refine bounded_commutes_of_events (momentumCoord P j) _ ?_ arctanBorel
  intro U hU
  apply Commute.symm
  refine bounded_commutes_of_events (momentumCoord P i) _ ?_ arctanBorel
  intro V hV
  exact projectionsCommute P (momentumCoord_measurable j hU) (momentumCoord_measurable i hV)

set_option maxHeartbeats 900000 in
/-- Bounded energy and an exactly conserved spatial resolution admit a
joint four-charge resolution. It retains every common reducing projection. -/
theorem exists_boundedEnergy_spatialJoint (E : Spectrum H) (T : Op H)
    (hT : IsSelfAdjoint T) (hE : E.operator = everywhere T)
    (P : Spectral H Space3)
    (hEP : ∀ U V, MeasurableSet U → MeasurableSet V → Commute (E.P U) (P.P V)) :
    ∃ J : Spectral H Four,
      (∀ U, MeasurableSet U → J.P (Prod.fst ⁻¹' U) = E.P U) ∧
      (∀ V, MeasurableSet V → J.P (Prod.snd ⁻¹' V) = P.P V) ∧
      (∀ Q : Op H, IsStarProjection Q →
        (∀ U, MeasurableSet U → Commute Q (E.P U)) →
        (∀ V, MeasurableSet V → Commute Q (P.P V)) →
        ∀ D, MeasurableSet D → Commute Q (J.P D)) := by
  let B : Option (Fin 3) → Op H := fun i => i.elim T (boundedMomentum P)
  have hB (i : Option (Fin 3)) : IsSelfAdjoint (B i) := by
    cases i with
    | none => exact hT
    | some i => exact boundedMomentum_selfAdjoint P i
  have commEnergy (Q : Op H)
      (hQe : ∀ U, MeasurableSet U → Commute Q (E.P U)) : Commute Q T := by
    have hLimit (v : H.E) : Tendsto (fun n : ℕ => E.bounded (cut freq n) v) atTop (𝓝 (T v)) := by
      apply (graphCuts E freqMeas v (T v)).mp
      change Graph E.operator v (T v)
      rw [hE, everywhereGraph]
    apply ContinuousLinearMap.ext
    intro v
    change Q (T v) = T (Q v)
    apply tendsto_nhds_unique _ (hLimit (Q v))
    apply ((Q.continuous.tendsto (T v)).comp (hLimit v)).congr
    intro n
    exact DFunLike.congr_fun (bounded_commutes_of_events E Q hQe (cutBB freqMeas n)).eq v
  have hTP (V : Set Space3) (hV : MeasurableSet V) : Commute T (P.P V) :=
    (commEnergy _ (fun U hU => (hEP U V hU hV).symm)).symm
  have hTB (i : Fin 3) : Commute T (boundedMomentum P i) :=
    bounded_commutes_of_events (momentumCoord P i) T
      (fun U hU => hTP _ (momentumCoord_measurable i hU)) arctanBorel
  have hBB (i j : Option (Fin 3)) : Commute (B i) (B j) := by
    cases i <;> cases j
    · exact Commute.refl T
    · exact hTB _
    · exact (hTB _).symm
    · exact boundedMomentum_commutes P _ _
  obtain ⟨S, hS⟩ := exists_jointBoundedSpectrum B hB hBB
  let spatial : (Option (Fin 3) → ℝ) → (Fin 3 → ℝ) := fun p i => p (some i)
  have hSpatial : Measurable spatial :=
    Measurable.of_eval fun i => measurable_pi_apply (some i)
  let decode : (Option (Fin 3) → ℝ) → Four := fun p => (p none, decodeMomentum (spatial p))
  have hDecode : Measurable decode :=
    (measurable_pi_apply none).prodMk (decodeMomentum_measurable.comp hSpatial)
  let J := (marginal S hDecode).spectral
  refine ⟨J, ?_, ?_, ?_⟩
  · intro U hU
    exact boundedCoordinate_cut_eq (hS none) hE hU
  · intro V hV
    let Sₚ := (marginal S hSpatial).spectral
    let Pₚ := (marginal P encodeMomentum_measurable).spectral
    have hV' : MeasurableSet (decodeMomentum ⁻¹' V) := decodeMomentum_measurable hV
    have h := jointEvent_intertwine_of_coordinates Sₚ Pₚ (1 : Op H) (fun i U hU => by
      rw [mul_one, one_mul]
      exact boundedCoordinate_cut_eq (hS (some i)) (encodeMomentum_coordinate P i) hU) hV'
    have hp : encodeMomentum ⁻¹' (decodeMomentum ⁻¹' V) = V := by
      ext p
      simp only [mem_preimage, decode_encodeMomentum]
    rw [mul_one, one_mul] at h
    change S.P (spatial ⁻¹' (decodeMomentum ⁻¹' V)) =
      P.P (encodeMomentum ⁻¹' (decodeMomentum ⁻¹' V)) at h
    rw [hp] at h
    exact h
  · intro Q hQ hQe hQp D hD
    have hQB (i : Option (Fin 3)) : Commute (B i) Q := by
      cases i with
      | none => exact (commEnergy Q hQe).symm
      | some i =>
        exact (bounded_commutes_of_events (momentumCoord P i) Q
          (fun V hV => hQp _ (momentumCoord_measurable i hV)) arctanBorel).symm
    have h := jointEvent_intertwine_of_coordinates S S Q (fun i U hU => by
      change Commute ((marginal S (measurable_pi_apply i)).spectral.P U) Q
      rw [boundedCoordinate_cut_eq (hS i) (boundedSpectrum_operator _ (hB i)) hU]
      exact boundedSpectrum_commutes _ (hB i) Q hQ (hQB i) hU) (hDecode hD)
    exact h.symm

end QG.Scalar.Scattering
