import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourDriftEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInput
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLeak
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRaw
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRecover

/-! The generator graph on an uncut moving column from one finite
count evaluation of the actual rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem colour_recovery_cost {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hLarge : 240 * C ≤ L) :
    40 * C * ((⌈L^4⌉₊ : ℝ) + 1) * (2 * (L^8)⁻¹) ≤ L⁻¹ := by
  have hL₀ := zero_lt_one.trans_le hL
  calc
    _ ≤ 40 * C * (3 * L^4) * (2 * (L^8)⁻¹) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ceil_price (one_le_pow₀ hL)) (by positivity)) (by positivity)
    _ = 240 * C * (L^4)⁻¹ := by field_simp; ring
    _ ≤ L^3 * (L^4)⁻¹ :=
      mul_le_mul_of_nonneg_right (hLarge.trans (le_self_pow₀ hL (by decide))) (by positivity)
    _ = _ := by field_simp

private theorem moving_count_budget {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b * L ≤ d →
      (⌈L^4⌉₊ : ℝ) ≤ d^5 ∧ (d^4)⁻¹ * L ≤ L⁻¹ := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (3 / b^5),
    eventually_ge_atTop ((b^4)⁻¹)] with L hL h₅ h₄
  intro d hd
  have hL₀ := zero_lt_one.trans_le hL
  constructor
  · calc
      _ ≤ 3 * L^4 := (le_add_of_nonneg_right zero_le_one).trans (ceil_price (one_le_pow₀ hL))
      _ ≤ (L * b^5) * L^4 :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hb 5)).mp h₅) (by positivity)
      _ = (b*L)^5 := by ring
      _ ≤ d^5 := pow_le_pow_left₀ (by positivity) hd 5
  · calc
      _ ≤ ((b*L)^4)⁻¹ * L := mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd 4)) hL₀.le
      _ = (b^4)⁻¹ * (L^3)⁻¹ := by field_simp
      _ ≤ L^2 * (L^3)⁻¹ :=
        mul_le_mul_of_nonneg_right (h₄.trans (le_self_pow₀ hL (by decide))) (by positivity)
      _ = _ := by field_simp

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}

/-- The entire displaced load belongs to the interval generator domain.
Only the residual over the central energy band of the raw rows enters
the estimate. Removing the input count, the generator tail and the
output energy cut costs at most 1/L each. -/
theorem newton_colour_graph (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → b ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {d : ℝ}, b * L ≤ d → |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
      ∀ {A : Set ℝ}, MeasurableSet A → newtonColourBand d 4 ⊆ A →
      ∀ {i : Bool} (D : Interval c s visible first stage (K i) near (T i) (2*C) A),
      NewtonColourForm c D.generator d → ∀ {v a : completedHilbert.E},
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      (completedSectors.fock c.hbar).energy.graphBound 16 a (L^7 * L^(1/4 : ℝ)) →
      let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      let w := newtonColourInput c L f v
      let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      P w = w ∧ ∃ y, Graph D.generator.operator (U v) (U y) ∧
        ‖y - a‖ ≤ ‖P (newtonColourRaw c s visible first stage (K i) (H i) near ⌈L^4⌉₊ w - U a)‖ +
          3 * L⁻¹ := by
  have hC' : 0 ≤ 2*C := by positivity
  obtain ⟨start,leak⟩ := eventually_atTop.mp (newton_colour_leak c hC')
  filter_upwards [newton_colour_input (c := c) hb, newton_colour_drift_energy (c := c) hb,
    moving_count_budget hb, eventually_ge_atTop (start/b), eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (240 * (2*C))] with L cut energy budget hStart hL hCost
  intro f hf hW hE he h₁₇ d hLower hd A hA hInside i D form v a hv ha U w P
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ := (mul_pos hb hL₀).trans_le hLower
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q := E.P (newtonColourBand d 4)
  let R := newtonColourRaw c s visible first stage (K i) (H i) near ⌈L^4⌉₊ w
  obtain ⟨hFixed,hCount,hNorm,hErr,hTail⟩ := cut hf hW hE he h₁₇ hv
  have hSub : newtonColourBand (L * normAmp (toEnergy c f)^2) 1 ⊆ newtonColourBand d 3 := by
    obtain ⟨lo,hi⟩ := abs_le.mp hd
    exact Icc_subset_Icc (by linarith only [lo,hd₀]) (by linarith only [hi,hd₀])
  have hw₃ : E.P (newtonColourBand d 3) w = w := (congrArg (E.P (newtonColourBand d 3)) hFixed.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub w).trans hFixed)
  have hw : E.P A w = w := (congrArg (E.P A) hw₃.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc hA
      ((newton_colour_mono hd₀ (by norm_num : (3:ℝ) ≤ 4)).trans hInside) w).trans hw₃)
  obtain ⟨m,hm,_⟩ := D.cutoffs
  obtain ⟨z,hz,hzErr⟩ := newton_colour_recover D hC' hA hm (by positivity : 0 ≤ 2 * (L^8)⁻¹)
    (U v) w hw hCount hErr hTail
  rw [newton_colour_read installed pos i hCount] at hzErr
  have hRec : ‖z - E.P A R‖ ≤ L⁻¹ := hzErr.trans (colour_recovery_cost hC' hL hCost)
  have hwEnergy : boundedEnergy (base c) m w := (congrArg (E.P (Iic m)) hw.symm).trans
    ((outer_projection_of_subset E hA measurableSet_Iic hm w).trans hw)
  have hRow : Graph D.generator.operator w (E.P A R) := by
    have h := D.series ⌈m⌉₊ ⌈L^4⌉₊ w (boundedEnergy_mono (Nat.le_ceil m) hwEnergy) hCount
    change Graph D.generator.operator w (E.P A
      (newtonColourSeries c s visible first stage (K i) near (T i) ⌈L^4⌉₊ (E.P A w))) at h
    rw [hw,newton_colour_read installed pos i hCount] at h
    exact h
  have hwN : ‖w‖ ≤ L := by
    obtain ⟨z₀,hz₀,hz₀N⟩ := hv
    obtain ⟨y,hy,hyN⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
      (by norm_num : (0:ℝ) ≤ 16) hz₀
    rw [← (powerZero _ _ _).mp hy] at hyN
    exact hNorm.trans (hyN.trans (hz₀N.trans
      ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one L))))
  have hLarge := ((div_le_iff₀ hb).mp hStart).trans ((mul_comm L b).trans_le hLower)
  have hOff : ‖E.P A R - Q (E.P A R)‖ ≤ L⁻¹ :=
    (leak d hLarge D hA form (budget hLower).1 hw₃ hCount hRow).trans
      ((mul_le_mul_of_nonneg_left hwN (by positivity)).trans (budget hLower).2)
  have hOut : ‖Q (U a) - U a‖ ≤ L⁻¹ := by
    rw [norm_sub_rev]
    exact ((energy hf hW hE he h₁₇ hd (A := newtonColourBand d 4)
      measurableSet_Icc Subset.rfl).2 (one_le_pow₀ hL) ha).trans_eq (by field_simp)
  have hSmall (v : completedHilbert.E) {X : Set ℝ} (hX : MeasurableSet X)
      (hs : newtonColourBand d 4 ⊆ X) : Q (E.P X v) = Q v := by
    change (Q * E.P X) v = _
    dsimp only [Q]
    have hBand : MeasurableSet (newtonColourBand d 4) := measurableSet_Icc
    rw [← E.inter _ _ hBand hX, inter_eq_left.mpr hs]
  have hMid : ‖Q (E.P A R) - Q (U a)‖ ≤ ‖P (R - U a)‖ := by
    rw [hSmall R hA hInside, ← map_sub,
      ← hSmall (R - U a) measurableSet_Icc (newton_colour_mono hd₀ (by norm_num : (4:ℝ) ≤ 10))]
    exact (fromSpectral E).toEvents.contract measurableSet_Icc _
  have hw₁₀ : P w = w := (congrArg P hw₃.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
      (newton_colour_mono hd₀ (by norm_num : (3:ℝ) ≤ 10)) w).trans hw₃)
  refine ⟨hw₁₀,U.symm z,by rw [U.apply_symm_apply]; exact hz,?_⟩
  rw [← U.norm_map (U.symm z - a), map_sub, U.apply_symm_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub z (E.P A R) (U a)).trans ?_
  refine (add_le_add hRec ((norm_sub_le_norm_sub_add_norm_sub _ (Q (E.P A R)) _).trans
    (add_le_add hOff ((norm_sub_le_norm_sub_add_norm_sub _ (Q (U a)) _).trans
      (add_le_add hMid hOut))))).trans_eq ?_
  ring

end QG.Scalar.Laboratory
