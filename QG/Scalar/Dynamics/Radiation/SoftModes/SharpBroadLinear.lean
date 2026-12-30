import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSpectral
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquareWeights

/-! A half-order energy price for the actual Newton profile insertion. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private softSquare_linear_weight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquareWeights
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem broad_linear_weight_smul (m : ℕ) (w : Space3 → ℝ) (f : Amp) :
    weightAmp (labelWeight m) (Complex.I • weightAmp w f) =
      Complex.I • weightAmp (fun k => labelWeight m k * w k) f := by
  funext k i
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem broad_charge_label (c : Constants) (m : ℕ)
    {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) (L B t : ℝ) :
    let g := Complex.I • weightAmp (newtonChargeWeight c L B t) (toAmp c y)
    Amplitude g ∧ Amplitude (weightAmp (labelWeight m) g) ∧
      normAmp (weightAmp (labelWeight m) g) ≤
        (c.length^2 * (2/Real.sqrt c.hbar) * 2^(m+2)) * xNorm (m+2) y := by
  dsimp only
  let K := c.length^2 * (2/Real.sqrt c.hbar) * 2^(m+2)
  let f := toAmp c y
  let w := newtonChargeWeight c L B t
  let W (k : Space3) := ‖k‖^(2 : ℕ)
  let g := Complex.I • weightAmp w f
  obtain ⟨hSoft, hSoftNorm⟩ := softLabel_unscaled c hy (m+2)
  obtain ⟨_, hSquare, hSquareLinear, hSquareNorm⟩ := softSquare_linear_weight c m hf hSoft
  have hWeight (k : Space3) : |w k| ≤ c.length^2 * |W k| := by
    have hw₀ : 0 ≤ w k := by dsimp only [w, newtonChargeWeight]; split <;> positivity
    rw [abs_of_nonneg hw₀, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact newtonChargeWeight_le_square c L B t k
  have hwMeas : Measurable w := newtonChargeWeight_measurable c L B t
  have hwAmp : Amplitude (weightAmp w f) :=
    (weightAmp_budget hf hwMeas hSquare (sq_nonneg _) hWeight).1
  have hg : Amplitude g := amplitude_smul _ hwAmp
  have hSquareEq : weightAmp (labelWeight m) (responseSquareLinearLabel f) =
      Complex.I • weightAmp (fun k => labelWeight m k * W k) f :=
    broad_linear_weight_smul m W f
  have hSquareAmp : Amplitude (weightAmp (fun k => labelWeight m k * W k) f) := by
    have hUndo := amplitude_smul (-Complex.I) hSquareLinear
    rwa [hSquareEq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hUndo
  have hSquareBudget : normAmp (weightAmp (fun k => labelWeight m k * W k) f) ≤
      (2/Real.sqrt c.hbar) * normAmp (weightAmp (softConcentrationWeight c (m+2)) f) := by
    rwa [hSquareEq, normAmp_smul_eq hSquareAmp, Complex.norm_I, one_mul] at hSquareNorm
  have hDom (k : Space3) : |labelWeight m k * w k| ≤ c.length^2 * |labelWeight m k * W k| := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |labelWeight m k| * (c.length^2 * |W k|) :=
        mul_le_mul_of_nonneg_left (hWeight k) (abs_nonneg _)
      _ = _ := by ring
  obtain ⟨hWeighted, hWeightedNorm⟩ := weightAmp_budget (g := f)
    (w := fun k => labelWeight m k * w k) hf
    ((LabelBounds.measurable_labelWeight m).mul hwMeas) hSquareAmp (sq_nonneg _) hDom
  have hgEq : weightAmp (labelWeight m) g =
      Complex.I • weightAmp (fun k => labelWeight m k * w k) f :=
    broad_linear_weight_smul m w f
  have hgWeighted : Amplitude (weightAmp (labelWeight m) g) :=
    hgEq.symm ▸ amplitude_smul _ hWeighted
  have hNorm : normAmp (weightAmp (labelWeight m) g) ≤ K * xNorm (m+2) y := by
    rw [hgEq, normAmp_smul_eq hWeighted, Complex.norm_I, one_mul]
    refine hWeightedNorm.trans ?_
    calc
      _ ≤ c.length^2 * ((2/Real.sqrt c.hbar) *
          normAmp (weightAmp (softConcentrationWeight c (m+2)) f)) :=
        mul_le_mul_of_nonneg_left hSquareBudget (sq_nonneg _)
      _ ≤ c.length^2 * ((2/Real.sqrt c.hbar) * (2^(m+2) * xNorm (m+2) y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSoftNorm (by positivity)) (sq_nonneg _)
      _ = _ := by unfold K; ring
  exact ⟨hg, hgWeighted, hNorm⟩

/-- The linear Newton profile costs half an incident energy order and two
positive momentum orders of the physical centre. -/
theorem broad_profile_linear {H : Hilbert} (S : Sectors H) (c : Constants) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {y : Amp}, SmoothEnergy y → Amplitude (toAmp c y) →
      ∀ {L B t : ℝ} (T : NewtonProfileInsertion S c L B t (toAmp c y)),
        let E := (S.fock c.hbar).energy
        ∀ v : movingEnergyCore E, ∀ {z}, Graph (E.power ((m : ℝ)+1/2)) v.1 z →
          ‖movingCorePower E m (T.linear v)‖ ≤ C*xNorm (m+2) y*‖z‖ := by
  obtain ⟨A, hA, hLinear⟩ := response_ordinary_half_energy_lift (c := c) S m
  let K := c.length^2 * (2/Real.sqrt c.hbar) * 2^(m+2)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨A*K, mul_nonneg hA.le hK, ?_⟩
  intro y hy hf L B t T E v z hz
  obtain ⟨hg,hgWeighted,hNorm⟩ := broad_charge_label c m hy hf L B t
  obtain ⟨u, hu, p, hp, hpNorm⟩ :=
    hLinear (m : ℝ) (Nat.cast_nonneg m) le_rfl hg hgWeighted T.stone hz
  rw [graphUnique hu (T.linear_graph v)] at hp
  rw [graphUnique (movingCorePower_graph E m (T.linear v)) hp]
  refine hpNorm.trans ?_
  calc
    _ ≤ (A*(K*xNorm (m+2) y))*‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hA.le) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
