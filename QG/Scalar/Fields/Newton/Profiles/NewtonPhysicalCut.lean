import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
import QG.Scalar.Fields.Newton.Profiles.NewtonNearShell

/-! The tail at the original physical mass cut on a displaced column. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- On the support of the mass profile, the upper physical cut is above
twice the incident energy centre. The sixteenth centred moment controls
the discarded part uniformly over all radii on that support. -/
theorem newton_physical_cut {c : Constants} {H : Hilbert} (S : Sectors H)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let e := normAmp (toEnergy c f)^2
      b ≤ e → ∀ {r : ℝ}, 0 < r → movingOrderedWaitTaylorMassProfile c a (L/r*e) ≠ 0 →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).energy.P (Iic (c.mass*(4*a*r))) u‖ ≤ (L^10)⁻¹ * ‖z‖ := by
  obtain ⟨C, hC, hMoment⟩ := newton_free_moment (c := c) S 16
  filter_upwards [eventually_ge_atTop (1 : ℝ), carrier_rate hb zero_le_one hC zero_le_one]
    with L hL hRate
  intro f hf hfW hEnergy hWeight e he r hr hSupport v z hz u
  have hLpos := zero_lt_one.trans_le hL
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hProfile := (movingOrderedWaitTaylorMassProfile_support c ha hSupport).2
  have hCentre : L * e < (7/4) * (c.mass*a) * r :=
    (div_lt_iff₀ hr).mp (by simpa only [div_mul_eq_mul_div] using hProfile)
  have hCut : 2 * (L * e) ≤ c.mass * (4*a*r) := by
    nlinarith only [hCentre, mul_nonneg (mul_nonneg hMass.le ha.le) hr.le]
  let E := (S.fock c.hbar).energy
  let B := Iic (c.mass*(4*a*r))
  let moment (s : ℝ) : ℂ := ((s - L * e : ℝ) : ℂ)^16
  have hB : MeasurableSet B := measurableSet_Iic
  have hMeas : Measurable moment := by unfold moment; fun_prop
  have hGapPos : 0 < (L*b)^16 := pow_pos (mul_pos hLpos hb) _
  have hInv : 0 ≤ ((L*b)^16)⁻¹ := inv_nonneg.mpr hGapPos.le
  obtain ⟨y, hy, hyN⟩ := hMoment hL hf hfW (by simpa only [Nat.cast_ofNat] using hz)
  rw [free_center_energy c f hEnergy] at hy
  change Graph (E.mult moment) u y at hy
  have hDomination (s : ℝ) : ‖(1 - ind B) s‖ ≤ ((L*b)^16)⁻¹ * ‖moment s‖ := by
    by_cases hs : s ∈ B
    · rw [show (1 - ind B) s = 0 by simp [ind, hs], norm_zero]
      exact mul_nonneg hInv (norm_nonneg _)
    · have hOutside : c.mass * (4*a*r) < s := lt_of_not_ge hs
      have hGap : L*b ≤ s - L*e := by
        linarith only [hOutside, hCut, mul_le_mul_of_nonneg_left he hLpos.le]
      simp only [show (1 - ind B) s = 1 by simp [ind, hs], norm_one, moment,
        norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc
        1 = ((L*b)^16)⁻¹ * (L*b)^16 := (inv_mul_cancel₀ hGapPos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hLpos.le hb.le) (hGap.trans (le_abs_self _)) 16) hInv
  have hIndicator := bbSub (X := ℝ) bbOne (indBB hB)
  obtain ⟨w, hw, hwN⟩ := graphOfDomination hIndicator.1 hMeas hy hInv
    (Eventually.of_forall hDomination)
  rw [graphUnique hw (graphBounded E hIndicator u), boundedSub E bbOne (indBB hB),
    boundedOne, boundedInd E hB] at hwN
  change ‖u - E.P B u‖ ≤ _
  have hBudget := hRate (normAmp (weightAmp (labelWeight 17) f)) (Real.sqrt_nonneg _)
    hWeight ‖z‖ (norm_nonneg z)
  rw [one_mul] at hBudget
  exact hwN.trans ((mul_le_mul_of_nonneg_left hyN hInv).trans hBudget)

end QG.Scalar.Fields
