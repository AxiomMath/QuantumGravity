import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInstalled

/-! The interval comparison for a local entrance with small joint tails. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private colour_replace from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInverse

set_option autoImplicit false

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- For each eligible centre, one installed interval works for all unit-ball
entrance vectors with the specified energy and number tails. -/
theorem newton_local_slab (installed : Installed c s visible first stage K near T C B V)
    (hC : 0 ≤ C) (hB : 0 < B)
    (rows : ∀ᶠ d : ℝ in atTop, NewtonColourRows c s visible first stage K near T d)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b * L ≤ d →
      ∃ (A : Set ℝ) (F : Interval c s visible first stage K near T C A),
        MeasurableSet A ∧ newtonColourBand d 4 ⊆ A ∧
        NewtonColourForm c F.generator d ∧
        let E : Spectrum completedHilbert := (base c).F.energy
        let N : Spectrum completedHilbert := (base c).F.number
        ∀ v : completedHilbert.E, ‖v‖ ≤ 1 →
          ‖v - E.P (newtonColourBand d 1) v‖ ≤ 3 * (L^8)⁻¹ →
          ‖v - N.P (Iic (⌈d^4⌉₊ : ℝ)) v‖ ≤ (L^8)⁻¹ →
          ‖V v - F.flow (-1/c.hbar) v‖ ≤ L⁻¹ := by
  obtain ⟨d₀, hThreshold⟩ := eventually_atTop.mp
    ((newton_colour_installed installed hC hB).and rows)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (d₀/b),
    eventually_ge_atTop (8 + 4 * (b^8)⁻¹)] with L hL hLarge hRate
  intro d hd
  have hL₀ := zero_lt_one.trans_le hL
  have hbL := mul_pos hb hL₀
  have hd₀ := hbL.trans_le hd
  have hCentre : d₀ ≤ d := ((div_le_iff₀ hb).mp hLarge).trans ((mul_comm L b).trans_le hd)
  obtain ⟨select, form⟩ := hThreshold d hCentre
  obtain ⟨A, F, hA, hInside, hRange, test⟩ := select form
  refine ⟨A, F, hA, hInside, form.form hd₀ F hA hRange, ?_⟩
  intro E N v hv hEnergy hNumber
  let w := E.P (newtonColourBand d 1) (N.P (Iic (⌈d^4⌉₊ : ℝ)) v)
  obtain ⟨-, hn, hFix, hw, hLoss⟩ :=
    newton_colour_cut c (d - 1 * (d/1000)) (d + 1 * (d/1000)) ⌈d^4⌉₊ v
  have hErr : ‖v - w‖ ≤ 4 * (L^8)⁻¹ := by
    calc
      _ ≤ 3 * (L^8)⁻¹ + (L^8)⁻¹ := hLoss.trans (add_le_add hEnergy hNumber)
      _ = _ := by ring
  have hδ : (d^8)⁻¹ ≤ ((b*L)^8)⁻¹ :=
    inv_anti₀ (pow_pos hbL 8) (pow_le_pow_left₀ hbL.le hd 8)
  have hDirect : ‖V w - F.flow (-1/c.hbar) w‖ ≤ 4 * ((b*L)^8)⁻¹ := calc
    _ ≤ 4 * (d^8)⁻¹ * ‖w‖ := (test w hFix hn).1
    _ ≤ 4 * (d^8)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hw.trans hv) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hδ (by norm_num)
  calc
    ‖V v - F.flow (-1/c.hbar) v‖ ≤ 2 * ‖v - w‖ + ‖V w - F.flow (-1/c.hbar) w‖ :=
      colour_replace V (F.flow (-1/c.hbar)) v w
    _ ≤ 2 * (4 * (L^8)⁻¹) + 4 * ((b*L)^8)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left hErr (by norm_num)) hDirect
    _ = (8 + 4 * (b^8)⁻¹) * (L^8)⁻¹ := by field_simp [hb.ne', hL₀.ne']; ring
    _ ≤ L^7 * (L^8)⁻¹ :=
      mul_le_mul_of_nonneg_right (hRate.trans (le_self_pow₀ hL (by decide))) (by positivity)
    _ = L⁻¹ := by field_simp [hL₀.ne']

end QG.Scalar.Laboratory
