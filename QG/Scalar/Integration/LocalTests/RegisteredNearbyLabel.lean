import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProduct

/-! The normalized coherent label on an active-first band pattern. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering
open private fieldJoin_normalization from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

set_option autoImplicit false

/-- The normalized coherent wave on the labelled pattern factors into
one-leg band labels followed by their complement labels. -/
theorem nearbyLabel (V : Set Space3) {p q : ℕ} (s : Spins p) (t : Spins q)
    (f : Amp) (k : Shell (p+q)) :
    (Real.sqrt ((p+q).choose p : ℝ) : ℂ) *
        (trialActivePattern V (trialAnnularPattern p q)).indicator
          (fun l => exponentialSector f (p+q) l (Fin.append s t)) k =
      ((Real.sqrt p.factorial : ℂ)⁻¹ * (Real.sqrt q.factorial : ℂ)⁻¹) *
        ∏ i : Fin (p+q), (Fin.append (fun a z => V.indicator f z (s a))
          (fun b z => Vᶜ.indicator f z (t b))) i (k i) := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (trialAnnularAppend p q).surjective k
  have hPattern : trialAnnularAppend p q (u, v) ∈
      trialActivePattern V (trialAnnularPattern p q) ↔
      (∀ i, u i ∈ V) ∧ (∀ i, v i ∈ Vᶜ) :=
    Set.ext_iff.mp (trialAnnularAppend_preimage V p q) (u, v)
  rw [trialAnnularAppend_apply] at hPattern ⊢
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  by_cases h : Fin.append u v ∈ trialActivePattern V (trialAnnularPattern p q)
  · obtain ⟨hu, hv⟩ := hPattern.mp h
    have hActive (i : Fin p) : V.indicator f (u i) = f (u i) :=
      indicator_of_mem (hu i) _
    have hSpectator (i : Fin q) : Vᶜ.indicator f (v i) = f (v i) :=
      indicator_of_mem (hv i) _
    rw [indicator_of_mem h]
    simp only [exponentialSector, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      hActive, hSpectator, div_eq_inv_mul]
    rw [← mul_assoc, fieldJoin_normalization]
  · rw [indicator_of_notMem h, mul_zero]
    have hOutside : (∃ i, u i ∉ V) ∨ ∃ i, v i ∉ Vᶜ := by
      simpa only [hPattern, not_and_or, not_forall] using h
    rcases hOutside with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hZero : (∏ j : Fin p, V.indicator f (u j) (s j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [indicator_of_notMem hi, Pi.zero_apply])
      rw [hZero, zero_mul, mul_zero]
    · have hZero : (∏ j : Fin q, Vᶜ.indicator f (v j) (t j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [indicator_of_notMem hi, Pi.zero_apply])
      rw [hZero, mul_zero, mul_zero]

end QG.Scalar.Integration.RegisteredNearby
