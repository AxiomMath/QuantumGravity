import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorColumnSymmetryAmplitude

/-! Physical form covariance is preserved by the projections used in the
installed paired Taylor polarization. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedTaylorWickSymmetry

open QG.Scalar.Binding BH.RegularFlow ContinuousMultilinearMap
open QG.Scalar.Geometry (transformAmpLinear signAmpLinear realMateSemilinear)
open private trialSlotSign trialSlotProject trialSlotProject_apply
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

private theorem coordinates_zero_smul (z : ℂ) (hz : z ≠ 0) (y : Amp) :
    coordinates 0 (z • y) = z • coordinates 0 y := by
  funext a
  let f := fun k : Space3 => y k a
  simp only [coordinates, xWeight, weightedAmp, pow_zero, one_smul, Pi.smul_apply]
  change (if h : MemLp (z • f) 2 volume then h.toLp _ else 0) =
    z • (if h : MemLp f 2 volume then h.toLp _ else 0)
  by_cases hf : MemLp f 2 volume
  · rw [dite_eq_left hf, dite_eq_left (hf.const_smul z), MemLp.toLp_const_smul]
  · have hzf : ¬ MemLp (z • f) 2 volume := by
      intro h
      apply hf
      simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using h.const_smul z⁻¹
    rw [dite_eq_right hzf, dite_eq_right hf, smul_zero]

private theorem x_complex_smul {m : ℕ} {y : Amp} (hy : X m y) (z : ℂ) : X m (z • y) := by
  have hw : xWeight m (z • y) = z • xWeight m y := by
    funext p a
    simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  unfold X
  rw [hw]
  exact amplitude_smul z hy

private theorem twist_admissible {n : ℕ} {R : ℝ} (y : Fin n → Amp)
    (hy : ∀ j, X 2 (y j))
    (hS : ∀ j, ∀ᵐ p ∂(volume : Measure Space3), p ∉ Metric.closedBall (0 : Space3) R → y j p = 0)
    (i : Fin n) :
    (∀ j, X 2 (Function.update y i (Complex.I • y i) j)) ∧
    ∀ j, ∀ᵐ p ∂(volume : Measure Space3),
      p ∉ Metric.closedBall (0 : Space3) R → Function.update y i (Complex.I • y i) j p = 0 := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact x_complex_smul (hy i) Complex.I
    · rw [Function.update_of_ne hj]
      exact hy j
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      filter_upwards [hS i] with p hp
      intro hout
      simp only [Pi.smul_apply, hp hout, smul_zero]
    · rw [Function.update_of_ne hj]
      exact hS j

private theorem coordinates_twist {n : ℕ} (U : Amp → Amp) (z : ℂ) (hz : z ≠ 0)
    (hU : ∀ f, U (Complex.I • f) = z • U f) (y : Fin n → Amp) (i : Fin n) :
    (fun j => coordinates 0 (U (Function.update y i (Complex.I • y i) j))) =
      Function.update (fun j => coordinates 0 (U (y j))) i (z • coordinates 0 (U (y i))) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, hU, coordinates_zero_smul z hz]
  · simp only [Function.update_of_ne hj]

private theorem coordinates_plain_twist {n : ℕ} (y : Fin n → Amp) (i : Fin n) :
    (fun j => coordinates 0 (Function.update y i (Complex.I • y i) j)) =
      Function.update (fun j => coordinates 0 (y j)) i (Complex.I • coordinates 0 (y i)) :=
  coordinates_twist id Complex.I Complex.I_ne_zero (fun _ => rfl) y i

private theorem formLaws_project {n : ℕ} {R : ℝ} {A : TrialTaylorForm n} (hA : FormLaws R A)
    (i : Fin n) (b : Bool) : FormLaws R (trialSlotProject i b A) := by
  constructor
  · intro y hy hS G
    obtain ⟨hXI, hSI⟩ := twist_admissible y hy hS i
    let U := transformAmp (physicalRotationLorentz G)
    have hU : ∀ f, U (Complex.I • f) = Complex.I • U f :=
      fun f => (transformAmpLinear (physicalRotationLorentz G)).map_smul Complex.I f
    have hTwist := hA.rotation _ hXI hSI G
    change A (fun j => coordinates 0 (U (Function.update y i (Complex.I • y i) j))) =
      A (fun j => coordinates 0 (Function.update y i (Complex.I • y i) j)) at hTwist
    rw [coordinates_twist U Complex.I Complex.I_ne_zero hU y i, coordinates_plain_twist y i] at hTwist
    change trialSlotProject i b A (fun j => coordinates 0 (U (y j))) =
      trialSlotProject i b A (fun j => coordinates 0 (y j))
    rw [trialSlotProject_apply, trialSlotProject_apply, hTwist, hA.rotation y hy hS G]
  · intro y hy hS
    obtain ⟨hXI, hSI⟩ := twist_admissible y hy hS i
    have hTwist := hA.sign _ hXI hSI
    have hSign : ∀ f, signAmp (Complex.I • f) = Complex.I • signAmp f :=
      fun f => signAmpLinear.map_smul Complex.I f
    rw [coordinates_twist signAmp Complex.I Complex.I_ne_zero hSign y i, coordinates_plain_twist y i] at hTwist
    rw [trialSlotProject_apply, trialSlotProject_apply, hTwist, hA.sign y hy hS]
  · intro y hy hS
    obtain ⟨hXI, hSI⟩ := twist_admissible y hy hS i
    have hTwist := hA.mate _ hXI hSI
    have hMate : ∀ f, realMate (Complex.I • f) = (-Complex.I) • realMate f := by
      intro f
      have hm := realMateSemilinear.map_smulₛₗ Complex.I f
      rwa [Complex.conj_I] at hm
    rw [coordinates_twist realMate (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) hMate y i,
      coordinates_plain_twist y i] at hTwist
    let v := fun j => coordinates 0 (realMate (y j))
    have hNeg : A (Function.update v i ((-Complex.I) • v i)) =
        -A (Function.update v i (Complex.I • v i)) := by
      rw [neg_smul]
      simpa only [neg_one_smul] using A.map_update_smul v i (-1 : ℝ) (Complex.I • v i)
    change A (Function.update v i ((-Complex.I) • v i)) = _ at hTwist
    rw [hNeg] at hTwist
    have hSlot : conj (trialSlotSign b) = -trialSlotSign b := by
      cases b <;> simp [trialSlotSign]
    simp only [trialSlotProject_apply, hA.mate y hy hS, map_div₀, map_sub, map_mul, hSlot, map_ofNat]
    rw [neg_eq_iff_eq_neg.mp hTwist]
    ring

private theorem formLaws_half {n : ℕ} {R : ℝ} {A : TrialTaylorForm n} (hA : FormLaws R A) :
    FormLaws R ((1/2 : ℝ) • A) := by
  constructor
  · intro y hy hs G
    simp only [smul_apply, hA.rotation y hy hs G]
  · intro y hy hs
    simp only [smul_apply, hA.sign y hy hs]
  · intro y hy hs
    simp only [smul_apply, hA.mate y hy hs, Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem FormLaws.of_polarizationClosure {n : ℕ} {R : ℝ} {A B : TrialTaylorForm n}
    (hA : FormLaws R A) (hB : TrialPolarizationClosure A B) : FormLaws R B := by
  induction hB with
  | base => exact hA
  | project i b h ih => exact formLaws_project ih i b
  | half h ih => exact formLaws_half ih

end FittedTaylorWickSymmetry

/-- Each summand of the installed paired polarization retains all three
physical form laws on the same compact Fourier support. -/
theorem TrialRealTaylorTerm.polarization_formLaws (p : TrialRealTaylorTerm) {R : ℝ}
    (h : FittedTaylorWickSymmetry.FormLaws R p.form) :
    ∀ t ∈ p.polarization, FittedTaylorWickSymmetry.FormLaws R t.2 :=
  fun t ht => h.of_polarizationClosure (p.polarization_closure t ht)

end QG.Scalar.Scattering
