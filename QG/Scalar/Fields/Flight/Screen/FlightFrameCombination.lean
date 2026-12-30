import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume in
theorem flight_frame_combination {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (n : ℕ) (C : ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ (N q : ℕ) (K : ℝ) (y p : Space3) (v : Fin n → amplitudeSpace),
    (∀ j, ∃ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s a b, H s a b ∈ U) ∧
      let m := fun s => pilotGrazingSpectrum N q K y p (H s)
      frameRep (v j).val =ᵐ[volume] m false + realMate (m true)) →
    ∀ (b : Fin n → ℝ), (∀ j, |b j| ≤ C) →
    ∃ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s a d, H s a d ∈ V) ∧
      let m := fun s => pilotGrazingSpectrum N q K y p (H s)
      frameRep (∑ j, b j • v j).val =ᵐ[volume] m false + realMate (m true) := by
  classical
  let B : Set (Fin n → ℝ) := {b | ∀ j, b j ∈ Set.Icc (-C) C}
  let E : Set (Fin n → 𝓢(Space3, ℂ)) := {f | ∀ j, f j ∈ U}
  let T (z : (Fin n → ℝ) × (Fin n → 𝓢(Space3, ℂ))) : 𝓢(Space3, ℂ) :=
    ∑ j, (z.1 j : ℂ) • z.2 j
  have hB : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc
  have hE : IsCompact E := isCompact_pi_infinite fun _ => hU
  have hT : Continuous T := continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).smul
      ((continuous_apply j).comp continuous_snd)
  refine ⟨T '' (B ×ˢ E),(hB.prod hE).image hT,?_⟩
  intro N q K y p v hv b hb
  choose W hW hRead using hv
  let H (s : Bool) (a d : Axis) := ∑ j, (b j : ℂ) • W j s a d
  let m (s : Bool) := pilotGrazingSpectrum N q K y p (H s)
  let mJ (j : Fin n) (s : Bool) := pilotGrazingSpectrum N q K y p (W j s)
  refine ⟨H,?_,?_⟩
  · intro s a d
    exact ⟨(b,fun j => W j s a d),⟨fun j => abs_le.mp (hb j),fun j => hW j s a d⟩,rfl⟩
  have hSpec (s : Bool) : m s = ∑ j, (b j : ℂ) • mJ j s := by
    funext k c
    rcases c with ⟨a,d⟩ | ⟨⟩
    · simp only [m,mJ,pilotGrazingSpectrum,Sum.elim_inl,H,← grazingComplexFourier_eq_faceFlat,
        map_sum,map_smul,sum_apply,smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · simp only [m,mJ,pilotGrazingSpectrum,Sum.elim_inr,Finset.sum_apply,Pi.smul_apply,
        smul_zero,Finset.sum_const_zero]
  have hMate : realMate (∑ j, (b j : ℂ) • mJ j true) =
      ∑ j, (b j : ℂ) • realMate (mJ j true) := by
    funext k c
    simp only [realMate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Complex.conj_ofReal]
  have hRep (S : Finset (Fin n)) :
      frameRep (∑ j ∈ S, b j • v j).val =ᵐ[volume]
        ∑ j ∈ S, (b j : ℂ) • (mJ j false + realMate (mJ j true)) := by
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty,Submodule.coe_zero] using realFrame_rep_zero
    | insert j S hj ih =>
      simp only [Finset.sum_insert hj,Submodule.coe_add]
      exact (frameRep_add _ _).trans
        (((frameRep_smul (b j : ℂ) (v j).val).trans ((hRead j).const_smul _)).add ih)
  have hCombined : (∑ j, (b j : ℂ) • (mJ j false + realMate (mJ j true))) =
      m false + realMate (m true) := by
    rw [hSpec false,hSpec true,hMate]
    simp only [smul_add,Finset.sum_add_distrib]
  exact (hRep Finset.univ).trans hCombined.eventuallyEq

end QG.Scalar.Fields
