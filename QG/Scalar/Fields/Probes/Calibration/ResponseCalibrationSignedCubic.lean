import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicReflection
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFieldPlane
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicExpansion
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledSignature

/-! Identify one complete scattering signature with one complex Fourier branch. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private trialSlotProject trialSlotProject_apply trialSlotSign from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private coordinates_zero_smul from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorPolarization
open private cubicValue_smul from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel
open private dyadicRho_le_one from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli

private theorem calibrationRho_measurable : Measurable (dyadicCut 0).rho :=
  ((dyadicCut 0).smooth 0).1.continuous.measurable

private theorem calibrationStep_measurable : Measurable step := (step_smooth 0).continuous.measurable

private theorem calibrationRho_bound (a : ℝ) : |(dyadicCut 0).rho a| ≤ 1 := by
  rw [abs_of_nonneg ((dyadicCut 0).positive a)]
  exact dyadicRho_le_one a

private theorem calibrationStep_bound (a : ℝ) : |step a| ≤ 1 := by
  have ha : 0 ≤ step a := Real.smoothTransition.nonneg _
  rw [abs_of_nonneg ha]
  exact Real.smoothTransition.le_one _

/-- The scattering unpolarized Taylor term is the real part of the sum of the eight
explicit branch coefficients, with the exact $1/(2\sqrt{2})$ normalization already included
in those branches. -/
private theorem assignedMask_commuting_expansion (c : Constants)
    {L₀ H₀ : ℝ} (hL : 0 < L₀) (hH : 0 ≤ H₀) {j : ℕ} (s : Fin 3 → Index j)
    (h₀ : L₀ ≤ radius (s 0)) (h₀H : 2 * radius (s 0) ≤ H₀)
    (h₁ : L₀ ≤ radius (s 1)) (h₁H : 2 * radius (s 1) ≤ H₀) (h₂H : radius (s 2) ≤ H₀)
    (y : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) :
    ((assignedMask s).term c).form (fun i => coordinates 0 (y i)) =
      ((∑ u : Bool, ∑ v : Bool, ∑ w : Bool,
        responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
          (responseCalibrationCommutingBranch u (y 0)) (responseCalibrationCommutingBranch v (y 1))
          (responseCalibrationCommutingBranch w (y 2))).re : ℂ) := by
  let V := responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
  have hRep : V (frameRep (shift (y 0))) (frameRep (shift (y 1))) (frameRep (shift (y 2))) =
      V (shiftAmp (y 0)) (shiftAmp (y 1)) (shiftAmp (y 2)) := by
    unfold V responseCalibrationCubicValue
    apply Finset.sum_congr rfl
    intro a _
    exact integral_congr_ae (spinTriple_congr_ae (a 0) (a 1) (a 2) _
      (shift_rep (hy 0)) (shift_rep (hy 1)) (shift_rep (hy 2)))
  have hExpand := responseCalibration_cubicValue_commuting_expansion c hL hH j
    calibrationRho_measurable calibrationStep_measurable calibrationRho_bound calibrationStep_bound
    (radius ∘ s) h₀ h₀H h₁ h₁H (radius_pos _) h₂H (hy 0) (hy 1) (hy 2)
  rw [assignedMask_term s c y hy]
  change ((1 / (2 * Real.sqrt 2) * (V (frameRep (shift (y 0))) (frameRep (shift (y 1)))
    (frameRep (shift (y 2)))).re : ℝ) : ℂ) = _
  rw [hRep, ← hExpand, cubicValue_smul]
  have hR : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / (2 * Real.sqrt 2) := by
    have hSquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [hSquare]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hR, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem commutingBranch_mate (b : Bool) (f : Amp) :
    realMate (responseCalibrationCommutingBranch b f) =
      responseCalibrationCommutingBranch (!b) f := by
  funext p a
  cases b <;> simp [responseCalibrationCommutingBranch, realMate, Pi.smul_apply, smul_eq_mul]

private def signedCubic (c : Constants) {j : ℕ} (s : Fin 3 → Index j)
    (ε : Fin 3 → Bool) (y : Fin 3 → Amp) : ℂ :=
  responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
    (responseCalibrationCommutingBranch (!ε 0) (y 0))
    (responseCalibrationCommutingBranch (!ε 1) (y 1))
    (responseCalibrationCommutingBranch (!ε 2) (y 2))

private theorem signedCubic_conj (c : Constants) {j : ℕ} (s : Fin 3 → Index j)
    (ε : Fin 3 → Bool) (y : Fin 3 → Amp) :
    conj (signedCubic c s ε y) = signedCubic c s (fun i => !ε i) y := by
  unfold signedCubic
  rw [← responseCalibration_cubicValue_mate]
  simp only [commutingBranch_mate]

private theorem signedCubic_twist (c : Constants) {j : ℕ} (s : Fin 3 → Index j)
    (ε : Fin 3 → Bool) (y : Fin 3 → Amp) (i : Fin 3) :
    signedCubic c s ε (Function.update y i (Complex.I • y i)) =
      trialSlotSign (ε i) * signedCubic c s ε y := by
  let V := responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
  have hfactor (b : Bool) : (if !b then conj Complex.I else Complex.I) = trialSlotSign b := by
    cases b <;> simp [trialSlotSign]
  have h₀ (z : ℂ) (f g h : Amp) : V (z • f) g h = z * V f g h := by
    simpa only [V, one_smul, mul_one] using
      cubicValue_smul c j (dyadicCut 0).rho step (radius ∘ s) z 1 1 f g h
  have h₁ (z : ℂ) (f g h : Amp) : V f (z • g) h = z * V f g h := by
    simpa only [V, one_smul, mul_one, one_mul] using
      cubicValue_smul c j (dyadicCut 0).rho step (radius ∘ s) 1 z 1 f g h
  have h₂ (z : ℂ) (f g h : Amp) : V f g (z • h) = z * V f g h := by
    simpa only [V, one_smul, one_mul] using
      cubicValue_smul c j (dyadicCut 0).rho step (radius ∘ s) 1 1 z f g h
  have hbranch (b : Bool) (f : Amp) :
      responseCalibrationCommutingBranch (!b) (Complex.I • f) =
        trialSlotSign b • responseCalibrationCommutingBranch (!b) f := by
    rw [responseCalibration_commutingBranch_smul, hfactor]
  fin_cases i <;> simp [signedCubic, hbranch]
  · exact h₀ _ _ _ _
  · exact h₁ _ _ _ _
  · exact h₂ _ _ _ _

private def boolTriple : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun ε := (!ε 0, !ε 1, !ε 2)
  invFun b := ![!b.1, !b.2.1, !b.2.2]
  left_inv ε := by funext i; fin_cases i <;> simp
  right_inv b := by ext <;> simp

private theorem assignedMask_unprojected_sum (c : Constants) {j : ℕ} (s : Fin 3 → Index j)
    {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (h₀ : L ≤ radius (s 0)) (h₀H : 2 * radius (s 0) ≤ H)
    (h₁ : L ≤ radius (s 1)) (h₁H : 2 * radius (s 1) ≤ H) (h₂H : radius (s 2) ≤ H)
    (y : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) :
    ((assignedMask s).term c).form (fun i => coordinates 0 (y i)) =
      ∑ ε : Fin 3 → Bool, signedCubic c s ε y := by
  let V (u v w : Bool) := responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
    (responseCalibrationCommutingBranch u (y 0))
    (responseCalibrationCommutingBranch v (y 1))
    (responseCalibrationCommutingBranch w (y 2))
  have hsum : (∑ ε : Fin 3 → Bool, signedCubic c s ε y) = ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, V u v w := by
    calc
      _ = ∑ p : Bool × Bool × Bool, V p.1 p.2.1 p.2.2 :=
        Fintype.sum_equiv boolTriple _ _ (fun _ => rfl)
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hconj : conj (∑ ε : Fin 3 → Bool, signedCubic c s ε y) = ∑ ε : Fin 3 → Bool, signedCubic c s ε y := by
    rw [map_sum]
    simp_rw [signedCubic_conj]
    let E : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      ⟨(fun ε i => !ε i), (fun ε i => !ε i),
        (fun ε => funext fun i => Bool.not_not _), (fun ε => funext fun i => Bool.not_not _)⟩
    exact E.sum_comp (fun ε => signedCubic c s ε y)
  rw [assignedMask_commuting_expansion c hL hH s h₀ h₀H h₁ h₁H h₂H y hy]
  change ((∑ u : Bool, ∑ v : Bool, ∑ w : Bool, V u v w).re : ℂ) = _
  rw [← hsum]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hconj
    rw [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private theorem assignedMask_projected_sum (c : Constants) {j : ℕ} (s : Fin 3 → Index j)
    {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (h₀ : L ≤ radius (s 0)) (h₀H : 2 * radius (s 0) ≤ H)
    (h₁ : L ≤ radius (s 1)) (h₁H : 2 * radius (s 1) ≤ H) (h₂H : radius (s 2) ≤ H)
    (ε : Fin 3 → Bool) (slots : List (Fin 3)) (y : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) :
    trialSignatureProject slots ε ((assignedMask s).term c).form (fun i => coordinates 0 (y i)) =
      ∑ η : Fin 3 → Bool, if ∀ i ∈ slots, ε i = η i then signedCubic c s η y else 0 := by
  induction slots generalizing y with
  | nil =>
    have hnil : trialSignatureProject ([] : List (Fin 3)) ε ((assignedMask s).term c).form =
        ((assignedMask s).term c).form := rfl
    rw [hnil]
    trans ∑ η : Fin 3 → Bool, signedCubic c s η y
    · exact assignedMask_unprojected_sum c s hL hH h₀ h₀H h₁ h₁H h₂H y hy
    · exact Finset.sum_congr rfl fun η _ => by simp
  | cons i slots ih =>
    let yI := Function.update y i (Complex.I • y i)
    have hyI (q : Fin 3) : Amplitude (yI q) := by
      by_cases hq : q = i
      · subst q
        simpa only [yI, Function.update_self] using amplitude_smul Complex.I (hy i)
      · simpa only [yI, Function.update_of_ne hq] using hy q
    have hcoords : (fun q => coordinates 0 (yI q)) =
        Function.update (fun q => coordinates 0 (y q)) i (Complex.I • coordinates 0 (y i)) := by
      funext q
      by_cases hq : q = i
      · subst q
        simp only [yI, Function.update_self, coordinates_zero_smul Complex.I Complex.I_ne_zero]
      · simp only [yI, Function.update_of_ne hq]
    change trialSlotProject i (ε i) (trialSignatureProject slots ε ((assignedMask s).term c).form)
      (fun q => coordinates 0 (y q)) = _
    rw [trialSlotProject_apply, ← hcoords, ih y hy, ih yI hyI]
    simp only [yI, signedCubic_twist, Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro η _
    by_cases hm : ∀ q ∈ slots, ε q = η q
    · have he : (∀ q ∈ i :: slots, ε q = η q) ↔ ε i = η i := by
        exact ⟨fun h => h i List.mem_cons_self, fun h q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact h
          · exact hm q hq⟩
      simp only [ite_eq_left hm, he]
      cases ε i <;> cases η i <;>
        simp [trialSlotSign, ← mul_assoc, Complex.I_mul_I] <;> ring
    · have hn : ¬ ∀ q ∈ i :: slots, ε q = η q :=
        fun h => hm fun q hq => h q (List.mem_cons_of_mem i hq)
      simp only [ite_eq_right hm, ite_eq_right hn, mul_zero, sub_zero, zero_mul]

/-- The complete signature projection is the single field branch with reversed Boolean
convention, on every admissible triple of amplitude inputs. -/
theorem responseCalibration_installedCubic_signature (c : Constants) {j : ℕ} (s : Fin 3 → Index j)
    {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (h₀ : L ≤ radius (s 0)) (h₀H : 2 * radius (s 0) ≤ H)
    (h₁ : L ≤ radius (s 1)) (h₁H : 2 * radius (s 1) ≤ H) (h₂H : radius (s 2) ≤ H)
    (ε : Fin 3 → Bool) (y : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) :
    trialSignatureProject (List.finRange 3) ε ((assignedMask s).term c).form
      (fun i => coordinates 0 (y i)) =
      responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
        (responseCalibrationCommutingBranch (!ε 0) (y 0))
        (responseCalibrationCommutingBranch (!ε 1) (y 1))
        (responseCalibrationCommutingBranch (!ε 2) (y 2)) := by
  rw [assignedMask_projected_sum c s hL hH h₀ h₀H h₁ h₁H h₂H ε _ y hy]
  have hmem (η : Fin 3 → Bool) : (∀ i ∈ List.finRange 3, ε i = η i) ↔ η = ε :=
    ⟨fun h => (funext fun i => h i (by simp)).symm, fun h i _ => congrFun h.symm i⟩
  simp only [hmem, Finset.sum_ite_eq', Finset.mem_univ, ite_true, signedCubic]

/-- Summing the original paired table at one signature yields its single
complex branch, with every occurrence of the original list counted. -/
theorem responseCalibration_installedCubic_pairedList (c : Constants) {j : ℕ} (B : Assignment j)
    {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (h₀ : L ≤ radius (B.2.2 0)) (h₀H : 2 * radius (B.2.2 0) ≤ H)
    (h₁ : L ≤ radius (B.2.2 1)) (h₁H : 2 * radius (B.2.2 1) ≤ H)
    (h₂H : radius (B.2.2 2) ≤ H)
    (ε : Fin 3 → Bool) (y : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) :
    ((terms c B).map fun e =>
      (if ε = e.1 then e.2 (fun i => coordinates 0 (y i)) else 0) +
      (if ε = (fun i => !e.1 i) then trialConjugateForm e.2 (fun i => coordinates 0 (y i))
        else 0)).sum =
      responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ B.2.2)
        (responseCalibrationCommutingBranch (!ε 0) (y 0))
        (responseCalibrationCommutingBranch (!ε 1) (y 1))
        (responseCalibrationCommutingBranch (!ε 2) (y 2)) := by
  rw [← responseCalibration_installedCubic_signature c B.2.2 hL hH h₀ h₀H h₁ h₁H h₂H ε y hy,
    installedPairedSignature_sum]
  induction terms c B with
  | nil => simp
  | cons e ls ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, ← ih]
    by_cases h : ε = e.1 <;> by_cases h' : ε = (fun i => !e.1 i)
    · simp only [ite_eq_left h, ite_eq_left h']
    · simp only [ite_eq_left h, ite_eq_right h', zero_apply]
    · simp only [ite_eq_right h, ite_eq_left h', zero_apply]
    · simp only [ite_eq_right h, ite_eq_right h', zero_apply]

end QG.Scalar.Fields
