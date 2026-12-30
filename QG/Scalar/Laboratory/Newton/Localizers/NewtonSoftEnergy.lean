import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
import QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
import QG.Scalar.Fields.Newton.Profiles.NewtonNearShell

/-! Total-energy truncation of an actual scaled and displaced column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields QG.Spectral
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
open private newton_projection_compl from QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell

set_option autoImplicit false

/-- The centered order-16 moment controls the norm discarded above the
quadratic energy cutoff uniformly on the stated amplitude and graph bounds. -/
theorem newton_soft_energy {c : Constants} {H : Hilbert} (S : Sectors H) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      normAmp (toEnergy c f) ^ 2 ≤ B →
      normAmp (weightAmp (labelWeight 17) f) ≤ L ^ (1 / 4 : ℝ) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).energy.P (Iic (c.mass * L ^ 2 / 4)) u‖ ≤
          (L ^ 10)⁻¹ * ‖z‖ := by
  obtain ⟨C, hC, hMoment⟩ := newton_free_moment (c := c) S 16
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((B + 1) * 4 / c.mass),
    carrier_rate (b := 1) (κ := 1) (N := 1) zero_lt_one zero_le_one hC zero_le_one]
    with L hL hLarge hRate
  intro f hf hfW hE hB h17 v z hz u
  let E := (S.fock c.hbar).energy
  let e := normAmp (toEnergy c f) ^ 2
  let A := Iic (c.mass * L ^ 2 / 4)
  let g (x : ℝ) : ℂ := ((x - L * e : ℝ) : ℂ) ^ 16
  change e ≤ B at hB
  change ‖u - E.P A u‖ ≤ _
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨y, hy, hyN⟩ := hMoment hL hf hfW (by simpa only [Nat.cast_ofNat] using hz)
  rw [free_center_energy c f hE] at hy
  change Graph (E.mult g) u y at hy
  have hA : MeasurableSet A := measurableSet_Iic
  have hg : Measurable g := ((measurable_id.sub_const _).complex_ofReal.pow_const 16)
  have hCutoff : L * (B + 1) ≤ c.mass * L ^ 2 / 4 := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hMass).mp hLarge) hL₀.le
    nlinarith only [h]
  have hInv : 0 ≤ (L ^ 16)⁻¹ := by positivity
  have hDom (x : ℝ) : ‖ind Aᶜ x‖ ≤ (L ^ 16)⁻¹ * ‖g x‖ := by
    by_cases hx : x ∈ A
    · rw [show ind Aᶜ x = 0 by simp [ind, hx], norm_zero]
      exact mul_nonneg hInv (norm_nonneg _)
    · have hAbove : c.mass * L ^ 2 / 4 < x := lt_of_not_ge hx
      have hGap : L ≤ x - L * e := by
        linarith only [hAbove, hCutoff, mul_le_mul_of_nonneg_left hB hL₀.le]
      dsimp only [g]
      rw [show ind Aᶜ x = 1 by simp [ind, hx], norm_one, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hL₀.le.trans hGap)]
      calc
        1 = (L ^ 16)⁻¹ * L ^ 16 := (inv_mul_cancel₀ (pow_ne_zero _ hL₀.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hGap 16) hInv
  obtain ⟨q, hq, hqN⟩ :=
    graphOfDomination (indBB hA.compl).1 hg hy hInv (Eventually.of_forall hDom)
  have hProj : E.P Aᶜ u = q := by
    rw [← boundedInd E hA.compl]
    exact graphUnique (graphBounded E (indBB hA.compl) u) hq
  have hDiff : u - E.P A u = q := sub_eq_iff_eq_add.mpr (by
    rw [← hProj, add_comm, newton_projection_compl E hA])
  rw [hDiff]
  refine hqN.trans ((mul_le_mul_of_nonneg_left hyN hInv).trans ?_)
  have hRate' := hRate (normAmp (weightAmp (labelWeight 17) f)) (Real.sqrt_nonneg _) h17
    ‖z‖ (norm_nonneg z)
  rw [mul_one, one_mul] at hRate'
  exact hRate'

end QG.Scalar.Laboratory
