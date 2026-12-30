import QG.Scalar.Fields.Transfers.MovingAdditiveWeights
import QG.Scalar.Fields.Transfers.MovingEnergyCoreColumns
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Positive polynomial weights for the broad additive Stone column. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Removal Fields QG.Spectral

open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem broad_radial_weight_le (r : ℝ) (hr : 0 ≤ r) :
    r * (1 + r ^ (-3 / 4 : ℝ)) ≤ 2 * (1 + r) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp
  have hQuarter : r ^ (1 / 4 : ℝ) ≤ 1 + r := by
    by_cases h : r ≤ 1
    · exact (Real.rpow_le_one hr h (by norm_num)).trans (le_add_of_nonneg_right hr)
    · calc
        _ ≤ r ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) (by norm_num)
        _ ≤ _ := by rw [Real.rpow_one]; linarith
  have hProduct : r * r ^ (-3 / 4 : ℝ) = r ^ (1 / 4 : ℝ) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (-3 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (1 + (-3 / 4) : ℝ) := (Real.rpow_add hrpos _ _).symm
      _ = _ := by norm_num
  rw [mul_add, mul_one, hProduct]
  linarith

/-- A positive weight of order one supplies the free-energy label. -/
theorem broad_additive_free (c : Constants) {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (fun k => (1 + ‖k‖)^1) f)) :
    Amplitude (weightAmp (fun k => c.hbar * ‖k‖) f) :=
  (weightAmp_budget hf (measurable_const.mul measurable_norm) hw c.quantum.le fun k => by
    change |c.hbar * ‖k‖| ≤ c.hbar * |(1 + ‖k‖)^1|
    rw [pow_one, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k)),
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖k‖)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) c.quantum.le).1

/-- The energy multiplier absorbs the infrared weight at zero momentum
and costs one positive polynomial order. -/
theorem broad_additive_weight {c : Constants} {w : Space3 → ℝ} (hw : Measurable w)
    {κ : ℝ} (hκ : 0 ≤ κ) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {f : Amp} (hf : Amplitude f) {j m : ℕ} (hjm : j + 1 ≤ m)
    (hfm : Amplitude (weightAmp (fun k => (1 + ‖k‖)^m) f)) :
    Amplitude (weightAmp w (weightAmp (labelWeight j) f)) ∧
      normAmp (weightAmp w (weightAmp (labelWeight j) f)) ≤
        (2 * (κ * c.hbar)) * normAmp (weightAmp (fun k => (1 + ‖k‖)^m) f) := by
  have hEq : weightAmp w (weightAmp (labelWeight j) f) =
      weightAmp (fun k => w k * labelWeight j k) f := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  have hκh : 0 ≤ κ * c.hbar := mul_nonneg hκ c.quantum.le
  rw [hEq]
  apply weightAmp_budget hf (hw.mul (LabelBounds.measurable_labelWeight j)) hfm
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκh)
  intro k
  change |w k * labelWeight j k| ≤ (2 * (κ * c.hbar)) * |(1 + ‖k‖)^m|
  rw [abs_mul, abs_of_nonneg (labelWeight_nonneg j k),
    abs_of_nonneg (show 0 ≤ (1 + ‖k‖)^m by positivity)]
  have hLabel : ‖k‖ * labelWeight j k ≤ 2 * (1 + ‖k‖)^m := by
    calc
      _ = (‖k‖ * (1 + ‖k‖ ^ (-3 / 4 : ℝ))) * (1 + ‖k‖)^j := by
        rw [labelWeight]
        ring
      _ ≤ (2 * (1 + ‖k‖)) * (1 + ‖k‖)^j :=
        mul_le_mul_of_nonneg_right (broad_radial_weight_le _ (norm_nonneg k)) (by positivity)
      _ = 2 * (1 + ‖k‖)^(j+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hjm) (by norm_num)
  calc
    _ ≤ (κ * (c.hbar * ‖k‖)) * labelWeight j k :=
      mul_le_mul_of_nonneg_right (hW k) (labelWeight_nonneg j k)
    _ = (κ * c.hbar) * (‖k‖ * labelWeight j k) := by ring
    _ ≤ (κ * c.hbar) * (2 * (1 + ‖k‖)^m) := mul_le_mul_of_nonneg_left hLabel hκh
    _ = _ := by ring

private theorem broad_additive_linear_budget {c : Constants} {w : Space3 → ℝ} (hw : Measurable w)
    {κ : ℝ} (hκ : 0 ≤ κ) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {f : Amp} (hf : Amplitude f) {j m : ℕ} (hjm : j + 1 ≤ m)
    (hfm : Amplitude (weightAmp (fun k => (1 + ‖k‖)^m) f)) :
    Amplitude (weightAmp (labelWeight j) (Complex.I • weightAmp w f)) ∧
      normAmp (weightAmp (labelWeight j) (Complex.I • weightAmp w f)) ≤
        (2 * (κ * c.hbar)) * normAmp (weightAmp (fun k => (1 + ‖k‖)^m) f) := by
  obtain ⟨hg, hN⟩ := broad_additive_weight hw hκ hW hf hjm hfm
  have hEq : weightAmp (labelWeight j) (Complex.I • weightAmp w f) =
      Complex.I • weightAmp w (weightAmp (labelWeight j) f) := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq]
  have hi := amplitude_smul Complex.I hg
  refine ⟨hi, ?_⟩
  rw [← ampLp_norm hi, ampLp_smul _ hg, norm_smul, Complex.norm_I, one_mul, ampLp_norm hg]
  exact hN

/-- The actual weighted velocity has an ordinary Stone realization on the
common energy core, with a uniform price from the positive input weight. -/
theorem broad_additive_stone {c : Constants} {H : Hilbert} (S : Sectors H)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space3 → ℝ}, Measurable w →
      (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ l : ℕ, Amplitude (weightAmp (fun k => (1 + ‖k‖)^l) f)) →
      let u := Complex.I • weightAmp w f
      let E := (S.fock c.hbar).energy
      ∃ (X : Spectrum H) (B : Module.End ℂ (movingEnergyCore E)),
        Stone X (fun t => S.displacement (t • u)) ∧
        (∀ v, Graph X.operator v.1 (B v).1) ∧
        ∀ m < n, movingCoreBound B m (m+1) (C * normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f)) := by
  choose C hC hReal using fun m => ordinary_linear_energy_graph S c.quantum m
  let K := ∑ m ∈ Finset.range n, C m
  have hK : 0 ≤ K := Finset.sum_nonneg fun m _ => (hC m).le
  let D := 2 * (κ * c.hbar)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (mul_nonneg hκ c.quantum.le)
  refine ⟨K * D, mul_nonneg hK hD, ?_⟩
  intro w hw hW f hf hfW u E
  have hfw := (moving_amplitude_energy_domination hw hκ hW hf (broad_additive_free c hf (hfW 1))).1
  have hu : Amplitude u := amplitude_smul _ hfw
  have huW (m : ℕ) : Amplitude (weightAmp (labelWeight (m+1)) u) :=
    (broad_additive_linear_budget hw hκ hW hf (Nat.le_refl ((m+1)+1)) (hfW ((m+1)+1))).1
  obtain ⟨X, B, _, hX, hB, _, _⟩ := movingCore_ordinaryStone S c.quantum hu huW
  refine ⟨X, B, hX, hB, ?_⟩
  intro m hm v
  obtain ⟨P, Y, _, _, hY, _, hP, hComm, _⟩ := hReal m hu (huW m) hX
  let z := movingCorePower E (m+1) v
  have hE := (S.energyScale c.quantum).nonnegative
  have hv : v.1 = graphInverse E 1 (graphInverse E m z) := by
    rw [← graphInverse_add hE, Nat.add_comm 1 m]
    exact (graphInverse_iff hE (m+1) _ _).mp (movingCorePower_graph E (m+1) v)
  have hv' : (B v).1 = P (graphInverse E m z) :=
    graphUnique (hB v) (hv ▸ hP (graphInverse E m z))
  have hGraph : Graph (E.power m) (B v).1 (Y z) := by
    rw [hv']
    exact (graphInverse_iff hE m _ _).mpr (hComm z)
  rw [graphUnique (movingCorePower_graph E m (B v)) hGraph]
  have hLabel := (broad_additive_linear_budget hw hκ hW hf
    (by omega : (m+1)+1 ≤ n+1) (hfW (n+1))).2
  have hCK : C m ≤ K := Finset.single_le_sum (f := C) (fun i _ => (hC i).le)
    (Finset.mem_range.mpr hm)
  let M := normAmp (weightAmp (fun k => (1 + ‖k‖)^(n+1)) f)
  have hYN : ‖Y‖ ≤ (K * D) * M := by
    calc
      _ ≤ C m * normAmp (weightAmp (labelWeight (m+1)) u) := hY
      _ ≤ C m * (D * M) := mul_le_mul_of_nonneg_left hLabel (hC m).le
      _ ≤ K * (D * M) := mul_le_mul_of_nonneg_right hCK (mul_nonneg hD (Real.sqrt_nonneg _))
      _ = _ := (mul_assoc _ _ _).symm
  exact (Y.le_opNorm z).trans (mul_le_mul_of_nonneg_right hYN (norm_nonneg z))

end QG.Scalar.Dynamics.Radiation
