import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInstalled
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad

/-! Both orientations of the actual registered colour on the displaced
Newton columns. Only a row estimate before interval compression is used. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private colour_replace from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInverse

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- At positive compact energies the same interval works for every
incident vector on the order-16 joint ball, with inverse sixth-power
error in the laboratory scale. -/
theorem newton_colour_physical (installed : Installed c s visible first stage K near T C B V)
    (hC : 0 ≤ C) (hB : 0 < B)
    (rows : ∀ᶠ d : ℝ in atTop, NewtonColourRows c s visible first stage K near T d)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → b ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let d := L * normAmp (toEnergy c f)^2
      ∃ (A : Set ℝ) (F : Interval c s visible first stage K near T C A),
        MeasurableSet A ∧ newtonColourBand d 4 ⊆ A ∧ A ⊆ Icc (d/4) (4*d) ∧
        ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        let t := -1 / c.hbar
        ‖V u - F.flow t u‖ ≤ (L^6)⁻¹ ∧ ‖V.symm u - F.flow (-t) u‖ ≤ (L^6)⁻¹ := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp ((newton_colour_installed installed hC hB).and rows)
  filter_upwards [newton_colour_load (c := c) hb, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (d₀/b), eventually_ge_atTop (4 + 4 * (b^8)⁻¹)]
    with L load hL hLarge hRate
  intro f hf hW hE he h₁₇ d
  have hL₀ := zero_lt_one.trans_le hL
  have hd : b * L ≤ d := (mul_comm b L).trans_le (mul_le_mul_of_nonneg_left he hL₀.le)
  have hd₁ : d₀ ≤ d := ((div_le_iff₀ hb).mp hLarge).trans ((mul_comm L b).trans_le hd)
  obtain ⟨select, form⟩ := hd₀ d hd₁
  obtain ⟨A,F,hA,inside,hRange,test⟩ := select form
  refine ⟨A,F,hA,inside,hRange,?_⟩
  intro v hv u t
  obtain ⟨w,hw,hn,hwN,hErr⟩ := load hf hW hE he h₁₇ hv
  have hFix : (base c).F.energy.P (newtonColourBand d 1) w = w := by
    simpa only [newtonColourBand, one_mul, d] using hw
  obtain ⟨direct, inverse⟩ := test w hFix hn
  obtain ⟨y,hy,hyN⟩ := hv
  obtain ⟨z,hz,hzN⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 16) hy
  rw [← (powerZero _ _ _).mp hz] at hzN
  have hwL : ‖w‖ ≤ L := hwN.trans (hzN.trans (hyN.trans
    ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one L))))
  have hδ : (d^8)⁻¹ ≤ ((b*L)^8)⁻¹ := by
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd 8)
  have cost : 2 * ‖u - w‖ + 4 * (d^8)⁻¹ * ‖w‖ ≤ (L^6)⁻¹ := by
    have hd₀' := (mul_pos hb hL₀).trans_le hd
    calc
      _ ≤ 2 * (2 * (L^8)⁻¹) + 4 * ((b*L)^8)⁻¹ * L := by gcongr
      _ = (4 * L⁻¹ + 4 * (b^8)⁻¹) * (L^7)⁻¹ := by field_simp; ring
      _ ≤ L * (L^7)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (add_le_add (mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hL))
          le_rfl).trans hRate
      _ = _ := by field_simp
  exact ⟨(colour_replace V (F.flow t) u w).trans ((add_le_add le_rfl direct).trans cost),
    (colour_replace V.symm (F.flow (-t)) u w).trans ((add_le_add le_rfl inverse).trans cost)⟩

end QG.Scalar.Laboratory
