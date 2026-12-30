import QG.Scalar.Integration.Propagation.RegisteredQuietProjection
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! Volume V · Positive end. Split the active error into the off-aperture energy tail and a
single additive high-frequency tail. On the latter the entire low-frequency displacement
disappears in law. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open Boson Recognition QG.Spectral Scattering
open Fields (sharpAdditiveObservable sharpAdditiveObservable_displacement_law)
open QG.Scalar.Binding.HardLarge (frequency_nonneg)
open private mass_pos freeTotal_eq_mass_mul projection_add_compl
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {c : Constants} {x : Realized c}

def bandWeight (c : Constants) (R : ℝ) (k : Space3) : ℝ :=
  if frequency c k ∈ Ici (R ^ (-2/3:ℝ)) then frequency c k else 0

theorem bandWeight_measurable (c : Constants) (R : ℝ) : Measurable (bandWeight c R) := by
  have h : Measurable (frequency c) := (continuous_const.mul continuous_norm).measurable
  exact h.ite (h measurableSet_Ici) measurable_const

def bandCut (c : Constants) (S : Sectors H) (R : ℝ) : Op H :=
  ((sharpAdditiveObservable _ (bandWeight_measurable c R)).spectral S).P (Ici (R ^ (1/3:ℝ)))

theorem bandCut_norm (c : Constants) (S : Sectors H) (R : ℝ) {f : Amp} (hf : Amplitude f)
    (hzero : ∀ᵐ k ∂volume, bandWeight c R k ≠ 0 → f k = 0) (v : H.E) :
    ‖bandCut c S R (S.displacement f v)‖ = ‖bandCut c S R v‖ := by
  let A := (sharpAdditiveObservable _ (bandWeight_measurable c R)).spectral S
  have hr : MeasurableSet (Ici (R ^ (1/3:ℝ))) := measurableSet_Ici
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold bandCut
  rw [← A.mass _ _ hr, ← A.mass _ _ hr]
  exact congrArg (fun μ : Measure ℝ => μ.real (Ici (R ^ (1/3:ℝ))))
    (sharpAdditiveObservable_displacement_law S (bandWeight_measurable c R) hf hzero v)

def aperture (c : Constants) (a b R : ℝ) : Set ℝ := Icc (c.mass * (a*R)) (c.mass * (b*R))

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar)

include hF

private theorem energy_wave {I : Set ℝ} (hI : MeasurableSet I) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, S.wave n (x.F.energy.P I v) k =
      if c.mass * Body.energy c k ∈ I then S.wave n v k else 0 := by
  have hw : x.F.wave = S.wave := by rw [hF]; rfl
  rw [← hw, x.F.totalEnergy I hI]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' I) (measurable_fst hI) n v] with k hk
  simpa only [mem_preimage, freeTotal_eq_mass_mul] using hk

theorem split (a b R : ℝ) (v : x.H.E) :
    ‖activePart x a b R v‖ ≤ ‖x.F.energy.P (aperture c a b R)ᶜ v‖ + ‖bandCut c S R v‖ := by
  let A := (sharpAdditiveObservable _ (bandWeight_measurable c R)).spectral S
  let U := Ici (R ^ (1/3:ℝ))
  let I := aperture c a b R
  let E := x.F.energy
  have hi : MeasurableSet I := measurableSet_Icc
  have hu : MeasurableSet U := measurableSet_Ici
  have he : keep x a b R v = E.P I (A.P Uᶜ v) := by
    apply S.ext
    intro n
    have hw : x.F.wave = S.wave := by rw [hF]; rfl
    have hkeep := keep_wave x a b R n v
    rw [hw] at hkeep
    filter_upwards [hkeep, energy_wave S hF hi n (A.P Uᶜ v),
      (sharpAdditiveObservable _ (bandWeight_measurable c R)).spectral_event S Uᶜ hu.compl n v]
      with k hk hE hB
    have h₁ : c.mass * Body.energy c k ∈ I ↔ Body.energy c k ∈ Icc (a*R) (b*R) :=
      and_congr (mul_le_mul_iff_right₀ mass_pos) (mul_le_mul_iff_right₀ mass_pos)
    have h₂ : (sharpAdditiveObservable _ (bandWeight_measurable c R)).value n k ∈ Uᶜ ↔
        Body.bandSum c k (Ici (R ^ (-2/3:ℝ))) < R ^ (1/3:ℝ) := by
      change (¬ R ^ (1/3:ℝ) ≤ Body.bandSum c k (Ici (R ^ (-2/3:ℝ)))) ↔ _
      exact not_le
    exact hk.trans (by
      change _ = S.wave n (x.F.energy.P I (A.P Uᶜ v)) k
      rw [hE]
      change _ = if _ then S.wave n (((sharpAdditiveObservable _
        (bandWeight_measurable c R)).spectral S).P Uᶜ v) k else _
      simp only [hB, h₁, h₂, quiet, mem_ofPred_eq]
      by_cases h : Body.energy c k ∈ Icc (a*R) (b*R)
      · simp only [h, true_and, ite_true]
      · simp only [h, false_and, ite_false])
  have hsub : A.P Uᶜ v = v - bandCut c S R v :=
    eq_sub_of_add_eq' (projection_add_compl (x := x) A hu v)
  have heq : activePart x a b R v = E.P Iᶜ v + E.P I (bandCut c S R v) := by
    rw [activePart, sub_apply, one_apply_eq_self, he, hsub, map_sub]
    have h := projection_add_compl (x := x) E hi v
    rw [eq_sub_of_add_eq' h]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((fromSpectral E).contract hi _))

theorem high (R : ℝ) (v : x.H.E) :
    ‖bandCut c S R v‖ ≤ ‖x.F.energy.P (Ici (c.mass * R ^ (1/3:ℝ))) v‖ := by
  let U := Ici (R ^ (1/3:ℝ))
  let I := Ici (c.mass * R ^ (1/3:ℝ))
  let A := sharpAdditiveObservable _ (bandWeight_measurable c R)
  have he : bandCut c S R v = (A.spectral S).P U (x.F.energy.P I v) := by
    apply S.ext
    intro n
    have hw := A.spectral_event S U measurableSet_Ici n
    filter_upwards [hw v, hw (x.F.energy.P I v), energy_wave S hF
      (show MeasurableSet I from measurableSet_Ici) n v] with k h₁ h₂ h₃
    change S.wave n ((A.spectral S).P U v) k = _
    rw [h₁, h₂, h₃]
    split_ifs with h₀ hI
    · rfl
    · apply (hI (mul_le_mul_of_nonneg_left (le_trans h₀ ?_) mass_pos.le)).elim
      change (∑ i, bandWeight c R (k i)) ≤ ∑ i, frequency c (k i)
      exact Finset.sum_le_sum fun i _ => by
        unfold bandWeight
        split_ifs
        · exact le_rfl
        · exact frequency_nonneg c _
    all_goals rfl
  rw [he]
  exact (fromSpectral (A.spectral S)).contract measurableSet_Ici _

end QG.Scalar.Integration.RegisteredQuiet
