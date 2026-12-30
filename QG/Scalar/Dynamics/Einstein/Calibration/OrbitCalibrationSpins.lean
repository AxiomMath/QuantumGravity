import QG.Scalar.Fields.Newton.Spin.NewtonSpinSum
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationEinstein
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMass

/-! Spin contractions and paired Taylor terms in the calibration density. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Scattering.ParticleCalibration
open private spinDelta from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The two exterior spin sums separate while the signed Taylor slots
each retain their own summed column. -/
theorem orbit_calibration_spin_sum {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)
    (U V : Component → Component → ℂ) (W : Fin n → Component → TrialColumnSpace) :
    (∑ d : Spins (Fintype.card (TrialNegativeSlots ε) + 2),
      ∑ e : Spins (Fintype.card (TrialPositiveSlots ε) + 2),
        U (d 0) (e 0) * V (d 1) (e 1) * A (fun j => W j (trialSignedTail ε d e j))) =
      (∑ a, ∑ b, U a b) * (∑ a, ∑ b, V a b) * A (fun j => ∑ a, W j a) := by
  classical
  let o := Fintype.card (TrialNegativeSlots ε)
  let i := Fintype.card (TrialPositiveSlots ε)
  let split (m : ℕ) : Spins (m + 2) ≃ Component × (Component × Spins m) :=
    (Fin.consEquiv (fun _ : Fin (m + 2) => Component)).symm.trans
      ((Equiv.refl Component).prodCongr (Fin.consEquiv (fun _ : Fin (m + 1) => Component)).symm)
  let merge : Spins o × Spins i ≃ Spins n :=
    (Equiv.sumPiEquivProdPi (fun _ : Fin o ⊕ Fin i => Component)).symm.trans
      (Equiv.piCongrLeft (fun _ => Component) (trialSignedSlots ε))
  let rearrange : Spins (o + 2) × Spins (i + 2) ≃
      (Component × Component) × ((Component × Component) × Spins n) :=
    ((split o).prodCongr (split i)).trans <|
      (Equiv.prodProdProdComm _ _ _ _).trans <|
        (Equiv.refl _).prodCongr <|
          (Equiv.prodProdProdComm _ _ _ _).trans ((Equiv.refl _).prodCongr merge)
  have hTail (d : Spins (o + 2)) (e : Spins (i + 2)) :
      merge ((fun j => d j.succ.succ), (fun j => e j.succ.succ)) = trialSignedTail ε d e := by
    funext j
    obtain ⟨k, rfl⟩ := (trialSignedSlots ε).surjective j
    simp only [merge, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply, trialSignedTail,
      Equiv.symm_apply_apply]
    cases k <;> rfl
  have hRearrange (d : Spins (o + 2)) (e : Spins (i + 2)) :
      rearrange (d, e) = ((d 0, e 0), ((d 1, e 1), trialSignedTail ε d e)) := by
    change ((d 0, e 0), ((d 1, e 1), merge ((fun j => d j.succ.succ), (fun j => e j.succ.succ)))) = _
    rw [hTail]
  have hForm : (∑ v : Spins n, A (fun j => W j (v j))) = A (fun j => ∑ a, W j a) :=
    (A.toMultilinearMap.map_sum W).symm
  calc
    _ = ∑ z : Spins (o + 2) × Spins (i + 2),
        U (z.1 0) (z.2 0) * V (z.1 1) (z.2 1) * A (fun j => W j (trialSignedTail ε z.1 z.2 j)) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ z : (Component × Component) × ((Component × Component) × Spins n),
        U z.1.1 z.1.2 * V z.2.1.1 z.2.1.2 * A (fun j => W j (z.2.2 j)) := by
      apply Fintype.sum_equiv rearrange
      rintro ⟨d, e⟩
      rw [hRearrange]
    _ = (∑ a : Component × Component, U a.1 a.2) *
        (∑ b : Component × Component, V b.1 b.2) * (∑ v : Spins n, A (fun j => W j (v j))) := by
      simp only [Fintype.sum_prod_type (α₁ := Component × Component), ← Finset.mul_sum,
        ← Finset.sum_mul]
    _ = _ := by rw [hForm, Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Evaluating the paired polarization doubles the real part of each selected term. -/
theorem orbit_calibration_terms (c : Constants) {j : ℕ} (B : Assignment j)
    (v : Fin 3 → TrialColumnSpace) :
    ((terms c B).attach.map (fun e => 2 * (e.val.2 v).re)).sum =
      (((assignedMask B.2.2).term c).form v).re := by
  have hEval (ts : List ((Fin 3 → Bool) × TrialTaylorForm 3)) :
      (ts.map (fun e => 2 * (e.2 v).re)).sum =
        ((ts.map (fun e => e.2 + trialConjugateForm e.2)).sum v).re := by
    induction ts with
    | nil => simp only [List.map_nil, List.sum_nil, zero_apply, Complex.zero_re]
    | cons a ts ih =>
      simp only [List.map_cons, List.sum_cons, add_apply,
        Complex.add_re, trialConjugateForm_apply, Complex.conj_re]
      rw [← ih]
      ring
  rw [List.attach_map_val (l := terms c B) (f := fun e => 2 * (e.2 v).re), ← (terms_spec c B).2]
  exact hEval (terms c B)

/-- The diagonal exterior spin contraction is the squared Fourier intensity. -/
theorem orbit_calibration_delta (c : Constants) {j : ℕ} (t : Index j) (f : Amp) (p : Space3) :
    let F (s : Component) := responseCalibrationInstalledInverseFourier
      (fun k => (einsteinOutsideWeight c t k : ℂ) * f k s) p
    (∑ a : Component, ∑ b : Component, conj (F a) * F b * spinDelta a b) =
      (orbitCalibrationIntensity c t f p : ℂ) := by
  classical
  intro F
  simp only [spinDelta, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq, Complex.conj_mul',
    Complex.ofReal_pow, orbitCalibrationIntensity, Complex.ofReal_sum, F]

end QG.Scalar.Dynamics.Einstein
