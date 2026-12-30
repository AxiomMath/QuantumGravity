import QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
import QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered

/-! Endpoint energy and joint mean for the two reverse Newton colour paths. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

set_option autoImplicit false

/-- The two reverse colours preserve the energy floor. Their relative margins
give a common upper bound in terms of the initial energy and final ordinary norm. -/
theorem newton_turn_terminal {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {b L p A D : ℝ} {x y : Amp} {R U : ℝ}
    (hL : 0 < L) (pair : NewtonColourPair c s visible stage K H near true b L p A D x y)
    (hStart : normAmp (toEnergy c x)^2 ≤ U) (hEnd : normAmp y ≤ R) :
    Amplitude y ∧ (∀ j, Amplitude (weightAmp (labelWeight j) y)) ∧
      Amplitude (toEnergy c y) ∧ b ≤ normAmp (toEnergy c y)^2 ∧
      normAmp (weightAmp (labelWeight 17) y) ≤ L^(1/4:ℝ) ∧
      normAmp (toEnergy c y)^2 ≤ 4*U ∧
      (pairAmp y (weightAmp (fun k => c.hbar * ‖k‖ + 1) y)).re + 1 ≤ 4*U + R^2 + 1 := by
  have energy_step {a z : Amp}
      (h : |L * normAmp (toEnergy c z)^2 - L * normAmp (toEnergy c a)^2| ≤
        L * normAmp (toEnergy c a)^2 / 1000) :
      normAmp (toEnergy c z)^2 ≤ 2 * normAmp (toEnergy c a)^2 := by
    apply (mul_le_mul_iff_right₀ hL).mp
    nlinarith only [(le_abs_self _).trans h,
      mul_nonneg hL.le (sq_nonneg (normAmp (toEnergy c a)))]
  obtain ⟨f, g, _, _, hx, hJoin, hy, _, _, _, hf, hg⟩ := pair
  change f (-1) = g 0 at hJoin
  change g (-1) = y at hy
  obtain ⟨_, _, hFirst⟩ := hf
  obtain ⟨hgAmp, _, hLast⟩ := hg
  have hAt : (-1 : ℝ) ∈ uIcc 0 (-1) := right_mem_uIcc
  obtain ⟨_, _, _, _, hFirstMargin, _⟩ := hFirst (-1) hAt
  obtain ⟨hyWeight, hyEnergy, hFloor, hOrder, hLastMargin, _⟩ := hLast (-1) hAt
  have hFirstBound := energy_step hFirstMargin
  have hLastBound := energy_step hLastMargin
  rw [hx, hJoin] at hFirstBound
  rw [hy] at hyWeight hyEnergy hFloor hOrder hLastBound
  have hyAmp : Amplitude y := hy ▸ hgAmp (-1)
  have hUpper : normAmp (toEnergy c y)^2 ≤ 4*U := by
    linarith only [hFirstBound, hLastBound, hStart]
  refine ⟨hyAmp, hyWeight, hyEnergy, hFloor, hOrder, hUpper, ?_⟩
  have hFree := selectedReceiver_freeLabel (c := c) hyAmp (hyWeight 1)
  have hSplit : weightAmp (fun k => c.hbar * ‖k‖ + 1) y =
      weightAmp (fun k => c.hbar * ‖k‖) y + y := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
  rw [hSplit, pair_add_right hFree hyAmp hyAmp, Complex.add_re, free_center_energy c y hyEnergy,
    pair_norm_sq hyAmp, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact add_le_add (add_le_add hUpper (pow_le_pow_left₀ (Real.sqrt_nonneg _) hEnd 2)) le_rfl

end QG.Scalar.Laboratory
