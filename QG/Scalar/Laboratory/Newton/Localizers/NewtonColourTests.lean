import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourGuards
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRestoration
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

/-! The three error tests in the local and global restoration argument.
Only the guard on the incident column pays a linear count loss. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- On each active window require the right guard to accuracy L⁻⁶,
the local row and the left guard to accuracy L⁻¹. -/
def NewtonColourTests (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (d L : ℝ) (v : completedHilbert.E) (F : Op completedHilbert) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P (newtonColourBand d 10)
  let T := newtonColourVisible c visible stage K d ⌈L^4⌉₊
  ∀ j ≥ first, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
    let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
    let G := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    let M := middle c visible stage j
    (∃ x, N (P x) ≠ 0) → ∀ x, x = v ∨ x = N v →
      let y := (F - T) x
      ‖M (near j (G x)) - x‖ ≤ (L^6)⁻¹ ∧
      ‖H ⌈L^4⌉₊ j x - F x‖ ≤ L⁻¹ ∧ ‖G (near j (M y)) - y‖ ≤ L⁻¹

/-- The count loss is absorbed uniformly before the partition and
the signed transport. The same scale threshold serves every target. -/
theorem newton_colour_tests {c : Constants} (s : Schedule) {visible first : ℕ}
    {stage : ℕ → ℕ} {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {C b : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hidden : Hidden c visible K C)
    (pos : Position c first near) (raw : Raw c visible first stage K H C) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d → ∀ {v F}, finiteCount (base c) ⌈L^4⌉₊ v →
      NewtonColourTests c s visible first stage K H near d L v F →
      NewtonColourCorrection c s visible stage K H near d ⌈L^4⌉₊ v F (L^(-31/32:ℝ)/8) := by
  obtain ⟨d₀,windows⟩ := eventually_atTop.mp (newton_colour_windows c s first)
  have rate := tendsto_rpow_atTop (show 0 < (1/32:ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (d₀/b),
    eventually_ge_atTop (6*C),rate.eventually_ge_atTop 24] with L hL hd₀ hCost hRate
  intro d hd v F hv test
  unfold NewtonColourCorrection
  intro E P T R j hj N hN x hx
  obtain ⟨I,_,hi,hFirst,_⟩ := windows d (((div_le_iff₀ hb).mp hd₀).trans
    ((mul_comm L b).trans_le hd))
  have hFirst' := hFirst j ((hi j).mpr hj)
  obtain ⟨right,row,left⟩ := test j hFirst' hj hN x hx
  have hCount : finiteCount (base c) ⌈L^4⌉₊ x := by
    rcases hx with rfl | rfl
    · exact hv
    · exact outer_energy_multiplier_finiteCount (x := base c) (narrowSquare_borel c s j) hv
  have hL₀ := zero_lt_one.trans_le hL
  have price : 2*C*((⌈L^4⌉₊ : ℝ)+1) * (L^6)⁻¹ ≤ L⁻¹ := by
    calc
      _ ≤ 2*C*(3*L^4) * (L^6)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ceil_price (one_le_pow₀ hL))
          (by positivity)) (by positivity)
      _ = 6*C * (L^2)⁻¹ := by field_simp; ring
      _ ≤ L * (L^2)⁻¹ := mul_le_mul_of_nonneg_right hCost (by positivity)
      _ = L⁻¹ := by field_simp
  have hP := (fromSpectral E).toEvents.contract
    (show MeasurableSet (newtonColourBand d 10) from measurableSet_Icc)
  refine (hP _).trans ((newton_colour_guards hC hidden pos raw hFirst' d _ F hCount).trans
    ((add_le_add (add_le_add ((mul_le_mul_of_nonneg_left right (by positivity)).trans price)
      row) left).trans ?_))
  calc
    L⁻¹ + L⁻¹ + L⁻¹ = 24 * L⁻¹ / 8 := by ring
    _ ≤ L^(1/32:ℝ) * L⁻¹ / 8 := by gcongr
    _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Laboratory
