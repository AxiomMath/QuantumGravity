import QG.Scalar.Fields.Newton.Cubic.NewtonArcSupport

/-! The weighted Newton speed is uniformly small on bounded input balls. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_budget labelWeight_nonneg labelWeight_mono from
  QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem normAmp_finset_le (s : Finset ℕ) (u : ℕ → Amp)
    (hu : ∀ i ∈ s, Amplitude (u i)) :
    normAmp (∑ i ∈ s, u i) ≤ ∑ i ∈ s, normAmp (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs (k : ℕ) (hk : k ∈ s) := hu k (Finset.mem_insert_of_mem hk)
    exact (normAmp_add_bound (hu i (Finset.mem_insert_self ..)) (amplitude_sum u s hs)).trans
      (add_le_add le_rfl (ih hs))

/-- On an order-zero bounded input ball, the order-`n` speed has an
arbitrarily small bound relative to the scale times the order-`n` input
norm, uniformly over meetings and finite subsets of active shells. -/
theorem newton_arc_speed {N j₀ : ℕ} {c : Constants} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    {δ D ε : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (z : Bool) (s : Finset ℕ),
      (∀ i ∈ s, newtonProfileRegion w z L i) →
      ∀ (j : ℕ) {f : Amp} (hf : Amplitude f),
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 0) f) ≤ D →
        normAmp (weightAmp (labelWeight n) (newtonCubicSpeed C w δ j s hL hf)) ≤
          L * ε * normAmp (weightAmp (labelWeight n) f) := by
  obtain ⟨A, hA, scalar⟩ := newton_cubic_scalar C w
  obtain ⟨K, hK, velocity⟩ := newton_cubic_linear_core C w
  obtain ⟨E, hE, profile⟩ := newtonColourFactor_jet_bound hδ (a := 1) one_pos 2
  let radial := (2/c.hbar) * E^2 * A * D^3
  let cubic := E^2 * K n * D
  let T := 1 + radial + cubic
  have hRadial : 0 ≤ radial := by dsimp only [radial]; positivity [c.quantum]
  have hCubic : 0 ≤ cubic := by dsimp only [cubic]; positivity [hK n]
  have hT : 0 < T := by dsimp only [T]; positivity
  filter_upwards [newton_cubic_gain hw (div_pos hε hT)] with L hGain
  intro hL z s hs j f hf hfW hfBound
  let M := normAmp (weightAmp (labelWeight 0) f)
  let P := normAmp (weightAmp (labelWeight n) f)
  let gain (i : ℕ) := (L / idealColourCutRadius w i) * (w.J i)^4
  let u (i : ℕ) := weightAmp (labelWeight n) (newtonCubicDrift C w δ j i hL hf)
  have hL₀ := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hMono : M ≤ P := by
    have h := weightAmp_budget hf (LabelBounds.measurable_labelWeight 0) (hfW n) zero_le_one
      (fun k => by
        rw [one_mul, abs_of_nonneg (labelWeight_nonneg 0 k), abs_of_nonneg (labelWeight_nonneg n k)]
        exact labelWeight_mono (Nat.zero_le n) k)
    simpa only [one_mul] using h.2
  have hEach (i : ℕ) (hi : i ∈ s) : normAmp (u i) ≤ (T * L * P) * gain i := by
    have hActive := hs i hi
    let ρ := L / idealColourCutRadius w i
    let J := w.J i
    let t := J^32 / r (w.d+i)
    let ψ := newtonColourAffineFactor δ J
    let x := newtonProfileCentre c L (r j) t f
    let α := newtonCubicScalar C w i L f / L^2
    let a := Complex.I • weightAmp (newtonChargeWeight c L (r j) t) f
    let g := newtonCubicVelocity C w i hL hf
    let b := -(L*(2*ψ x*α*deriv ψ x))/c.hbar
    have hRadius : 0 < r (w.d+i) := zero_lt_one.trans_le (idealColourCut_radius_one w i)
    have hρ : 0 ≤ ρ := div_nonneg hL₀.le hRadius.le
    have hJ : 2 ≤ J := (by norm_num : (2 : ℝ) ≤ 3).trans (w.stage i).1
    have ht : |L*t| ≤ 1 := by
      dsimp only [t, J]
      rw [← mul_div_assoc, abs_of_nonneg (div_nonneg
        (mul_nonneg hL₀.le (by positivity)) hRadius.le), div_le_one hRadius]
      exact hActive.2.1
    obtain ⟨_, haW⟩ := newton_cubic_charge_label (c := c) (B := r j) ht hf hfW
    obtain ⟨_, hgW, _⟩ := velocity hL hActive hf (hfW 0)
    have hα : |α| ≤ A * ρ * D^3 := by
      dsimp only [α]
      rw [abs_div, abs_of_nonneg (sq_nonneg L)]
      apply (div_le_iff₀ (sq_pos_of_ne_zero hL₀.ne')).mpr
      calc
        _ ≤ A * ρ * L^2 * M^3 := scalar hL hActive hf (hfW 0)
        _ ≤ A * ρ * L^2 * D^3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hM hfBound 3) (by positivity)
        _ = _ := by ring
    have hφ : |ψ x| ≤ E * J^2 := by
      simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using (profile J hJ 0 (by norm_num) x).2
    have hDer : |deriv ψ x| ≤ E * J^2 := by
      simpa only [iteratedDeriv_one, Real.norm_eq_abs] using (profile J hJ 1 (by norm_num) x).2
    have hProduct : |ψ x| * |deriv ψ x| ≤ (E * J^2)^2 := by
      rw [pow_two]
      exact mul_le_mul hφ hDer (abs_nonneg _) (by positivity)
    have hSquare : (ψ x)^2 ≤ (E * J^2)^2 := by
      rw [← sq_abs (ψ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hφ 2
    have hAbs : |b| = ((2/c.hbar) * L) * (|ψ x| * |deriv ψ x|) * |α| := by
      simp only [b, abs_div, abs_neg, abs_mul, abs_of_nonneg hL₀.le,
        abs_of_nonneg c.quantum.le, show |(2 : ℝ)| = 2 by norm_num]
      ring
    let an := weightAmp (labelWeight n) a
    let gn := weightAmp (labelWeight n) g
    have hAn : Amplitude an := (haW n).1
    have hGn : Amplitude gn := (hgW n).1
    have hFirst : |b| * normAmp an ≤ radial * L * gain i * P := calc
      _ = ((2/c.hbar) * L) * (|ψ x| * |deriv ψ x|) * |α| * normAmp an := by rw [hAbs]
      _ ≤ ((2/c.hbar) * L) * (E * J^2)^2 * (A * ρ * D^3) * P :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hProduct (by positivity [c.quantum]))
          hα (abs_nonneg _) (by positivity [c.quantum])) (haW n).2 (Real.sqrt_nonneg _)
          (by positivity [c.quantum])
      _ = _ := by dsimp only [radial, gain, J, ρ]; ring
    have hSquaredInput : M^2 ≤ D * P := by
      rw [pow_two]
      exact mul_le_mul hfBound hMono hM hD.le
    have hVelocity : normAmp gn ≤ K n * (ρ * L * (D * P)) :=
      (hgW n).2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSquaredInput (mul_nonneg hρ hL₀.le)) (hK n))
    have hSecond : (ψ x)^2 * normAmp gn ≤ cubic * L * gain i * P := calc
      _ ≤ (E * J^2)^2 * (K n * (ρ * L * (D * P))) :=
        mul_le_mul hSquare hVelocity (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by dsimp only [cubic, gain, J, ρ]; ring
    have hu : u i = b • an + (ψ x)^2 • gn := by
      change weightAmp (labelWeight n) (b • a + (ψ x)^2 • g) = _
      simp only [weighted_amp_add, weightAmp_real_smul, an, gn]
    rw [hu]
    calc
      _ ≤ normAmp (b • an) + normAmp ((ψ x)^2 • gn) :=
        normAmp_add_bound (line_valid hAn _) (line_valid hGn _)
      _ = |b| * normAmp an + (ψ x)^2 * normAmp gn := by
        rw [normAmp_real_smul _ hAn, normAmp_real_smul _ hGn, abs_of_nonneg (sq_nonneg (ψ x))]
      _ ≤ radial * L * gain i * P + cubic * L * gain i * P := add_le_add hFirst hSecond
      _ = (radial + cubic) * (L * P * gain i) := by ring
      _ ≤ T * (L * P * gain i) := mul_le_mul_of_nonneg_right
        (by dsimp only [T]; linarith only) (by dsimp only [gain]; positivity [hρ])
      _ = _ := by ring
  have hWeight : weightAmp (labelWeight n) (newtonCubicSpeed C w δ j s hL hf) = ∑ i ∈ s, u i := by
    unfold newtonCubicSpeed u
    funext k
    simp only [weightAmp, Finset.sum_apply, Finset.smul_sum]
  rw [hWeight]
  calc
    _ ≤ ∑ i ∈ s, normAmp (u i) := normAmp_finset_le s u fun i hi =>
      (newton_arc_drift_support C w δ j hL (hs i hi) hf hfW).2.1 n
    _ ≤ ∑ i ∈ s, (T * L * P) * gain i := Finset.sum_le_sum hEach
    _ = (T * L * P) * (∑ i ∈ s, gain i) := (Finset.mul_sum ..).symm
    _ ≤ (T * L * P) * (ε/T) := mul_le_mul_of_nonneg_left (hGain z s hs) (by positivity)
    _ = L * ε * P := by field_simp

end QG.Scalar.Fields
