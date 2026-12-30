import QG.Scalar.Fields.Flight.Screen.FlightFrameCombination

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private ordinarySlots_spectrum_linear from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots in
theorem flight_frame_collect {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (n : ℕ) (C : ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ (N : ℕ) (l : ℝ) (y p : Space3) (F : ℕ → Axis → Axis → 𝓢(Space3, ℂ)),
    (∀ j < n, ∀ i d, F j i d ∈ U) →
    let z := fun j => pilotGrazingSpectrum N 4 (l^2) y p (F j)
    (∀ j < n, ∀ k, z j k ≠ 0 → 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4) →
    ∀ (u v : ℕ → amplitudeSpace),
    (∀ j < n, frameRep (u j).val =ᵐ[volume] z j ∧ frameRep (v j).val =ᵐ[volume] realMate (z j)) →
    ∀ (b d : Fin n → ℝ), (∀ j, |b j| ≤ C ∧ |d j| ≤ C) →
    ∃ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s a i, H s a i ∈ V) ∧
      let m := fun s => pilotGrazingSpectrum N 4 (l^2) y p (H s)
      let w := ∑ j, (b j • u j.val + d j • v j.val)
      ({k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator (frameRep w.val)) =ᵐ[volume]
        m false + realMate (m true) := by
  classical
  let T (r : ℝ × 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) := (r.1 : ℂ) • r.2
  let D := T '' (Icc (-C) C ×ˢ U)
  have hT : Continuous T := (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  have hD : IsCompact D := (isCompact_Icc.prod hU).image hT
  obtain ⟨V,hV,combine⟩ := flight_frame_combination hD n 1
  refine ⟨V,hV,?_⟩
  intro N l y p F hF z hSupport u v hu b d hb
  let w (j : Fin n) := b j • u j.val + d j • v j.val
  have hw (j : Fin n) : frameRep (w j).val =ᵐ[volume]
      (b j : ℂ) • z j.val + (d j : ℂ) • realMate (z j.val) := by
    exact (frameRep_add _ _).trans
      (((frameRep_smul (b j : ℂ) (u j.val).val).trans ((hu j.val j.isLt).1.const_smul _)).add
        ((frameRep_smul (d j : ℂ) (v j.val).val).trans ((hu j.val j.isLt).2.const_smul _)))
  have hSpectrum (r : ℂ) (j : Fin n) :
      pilotGrazingSpectrum N 4 (l^2) y p (fun i a => r • F j.val i a) = r • z j.val := by
    funext k c
    rcases c with ⟨i,a⟩ | ⟨⟩
    · simpa only [zero_smul,add_zero,zero_mul,z,Pi.smul_apply,smul_eq_mul,tt] using
        ordinarySlots_spectrum_linear N 4 (l^2) y p r 0 (F j.val) (F j.val) k i a
    · simp only [pilotGrazingSpectrum,z,Sum.elim_inr,Pi.smul_apply,smul_zero]
  have hWitness (j : Fin n) : ∃ L : Bool → Axis → Axis → 𝓢(Space3, ℂ),
      (∀ s i a, L s i a ∈ D) ∧
      let m := fun s => pilotGrazingSpectrum N 4 (l^2) y p (L s)
      frameRep (w j).val =ᵐ[volume] m false + realMate (m true) := by
    refine ⟨fun s i a => (if s then (d j : ℂ) else (b j : ℂ)) • F j.val i a,?_,?_⟩
    · intro s i a
      cases s
      · exact ⟨(b j,F j.val i a),⟨abs_le.mp (hb j).1,hF j.val j.isLt i a⟩,rfl⟩
      · exact ⟨(d j,F j.val i a),⟨abs_le.mp (hb j).2,hF j.val j.isLt i a⟩,rfl⟩
    · change frameRep (w j).val =ᵐ[volume]
        pilotGrazingSpectrum N 4 (l^2) y p (fun i a => (b j : ℂ) • F j.val i a) +
          realMate (pilotGrazingSpectrum N 4 (l^2) y p (fun i a => (d j : ℂ) • F j.val i a))
      rw [hSpectrum,hSpectrum,mate_smul_apply,Complex.conj_ofReal]
      exact hw j
  obtain ⟨H,hH,hRead⟩ := combine N 4 (l^2) y p w hWitness (fun _ => 1)
    (fun _ => by rw [abs_one])
  let A : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hz (j : Fin n) (k : Space3) (hk : k ∉ A) : z j.val k = 0 := by
    by_contra h
    exact hk (hSupport j.val j.isLt k h)
  have hMate (j : Fin n) (k : Space3) (hk : k ∉ A) : realMate (z j.val) k = 0 := by
    have hk' : -k ∉ A := by simpa only [A,mem_ofPred_eq,norm_neg] using hk
    funext a
    simp only [realMate,hz j (-k) hk',Pi.zero_apply,map_zero]
  have hFinite (E : Finset (Fin n)) :
      frameRep (∑ j ∈ E, w j).val =ᵐ[volume]
        ∑ j ∈ E, ((b j : ℂ) • z j.val + (d j : ℂ) • realMate (z j.val)) := by
    induction E using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty,Submodule.coe_zero] using realFrame_rep_zero
    | insert j E hj ih =>
      simp only [Finset.sum_insert hj,Submodule.coe_add]
      exact (frameRep_add _ _).trans ((hw j).add ih)
  have hCut : A.indicator (frameRep (∑ j, w j).val) =ᵐ[volume] frameRep (∑ j, w j).val := by
    filter_upwards [hFinite Finset.univ] with k hk
    by_cases hA : k ∈ A
    · exact indicator_of_mem hA _
    · rw [indicator_of_notMem hA,hk,Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro j _
      simp only [Pi.add_apply,Pi.smul_apply,hz j k hA,hMate j k hA,smul_zero,add_zero]
  refine ⟨H,hH,hCut.trans ?_⟩
  simpa only [one_smul] using hRead

end QG.Scalar.Fields
