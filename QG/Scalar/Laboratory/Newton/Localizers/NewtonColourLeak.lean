import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! Generator leakage on the incident band after one energy enlargement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C d : ℝ} {A : Set ℝ}

private theorem second_generator_bound (D : Interval c s visible first stage K near T C A)
    (hA : MeasurableSet A) (hC : 0 ≤ C) (hd : 1 ≤ d)
    {n : ℕ} (hn : (n : ℝ) ≤ d^5) {v y : completedHilbert.E}
    (hv : (base c).F.energy.P (newtonColourBand d 3) v = v)
    (hN : finiteCount (base c) n v) (hy : Graph D.generator.operator v y) :
    ∃ z, Graph D.generator.operator y z ∧ ‖z‖ ≤ 225 * C^2 * d^10 * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let b := d + 3 * (d/1000)
  have hvb : boundedEnergy (base c) b v := by
    have h := outer_projection_of_subset E measurableSet_Icc measurableSet_Iic
      (Icc_subset_Iic_self (a := d - 3 * (d/1000)) (b := b)) v
    rwa [show E.P (Icc (d - 3 * (d/1000)) b) v = v from hv] at h
  obtain ⟨y',hy',hyN,hyNorm⟩ := D.step n v ⟨n,b,hvb,hN⟩ hN
  rw [graphUnique hy' hy] at hyN hyNorm
  have hvNat : boundedEnergy (base c) (⌈b⌉₊ : ℝ) v :=
    boundedEnergy_mono (Nat.le_ceil b) hvb
  obtain ⟨a,ha,_⟩ := D.cutoffs
  have hySupport : ∃ w : completedHilbert.E, y = E.P A w :=
    ⟨_, graphUnique hy (D.series ⌈b⌉₊ n v hvNat hN)⟩
  obtain ⟨w,rfl⟩ := hySupport
  have hyE : boundedEnergy (base c) a (E.P A w) :=
    outer_projection_of_subset E hA measurableSet_Iic ha w
  obtain ⟨z,hz,_,hzNorm⟩ := D.step (n+1) (E.P A w) ⟨n+1,a,hyE,hyN⟩ hyN
  have hPow : 1 ≤ d^5 := one_le_pow₀ hd
  have hPrice (m : ℕ) (hm : (m : ℝ) + 1 ≤ 3 * d^5) :
      5 * C * ((m : ℝ) + 1) ≤ 5 * C * (3 * d^5) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have hyPrice := hPrice n (by linarith)
  have hzPrice := hPrice (n+1) (by push_cast; linarith)
  refine ⟨z,hz,hzNorm.trans ?_⟩
  calc
    _ ≤ (5 * C * (3 * d^5)) * ((5 * C * (3 * d^5)) * ‖v‖) :=
      mul_le_mul hzPrice (hyNorm.trans (mul_le_mul_of_nonneg_right hyPrice (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem finite_difference_rate (c : Constants) (C : ℝ) :
    ∀ᶠ d : ℝ in atTop, 1 ≤ d ∧ |(d^16)⁻¹| ≤ c.hbar⁻¹ ∧
      2 * Real.exp (-d/2000) + ((d^16)⁻¹)^2 / 2 * (225 * C^2 * d^10) ≤
        (d^16)⁻¹ * (d^4)⁻¹ := by
  have hExp : Tendsto (fun d : ℝ => d^22 * Real.exp (-d/2000)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((22 : ℕ) : ℝ) (1/2000)
      (by norm_num)).congr fun d => ?_
    rw [Real.rpow_natCast, show -(1/2000 : ℝ) * d = -d/2000 by ring]
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (225 * C^2),
    eventually_ge_atTop c.hbar, hExp.eventually_le_const zero_lt_one] with d hd hCost hTime hExp
  have hd₁ : 1 ≤ d := by linarith
  have hd₀ : 0 < d := by linarith
  have hSq : 225 * C^2 ≤ d^2 := hCost.trans (le_self_pow₀ hd₁ (by decide))
  refine ⟨hd₁, ?_, ?_⟩
  · rw [abs_of_pos (by positivity : 0 < (d^16)⁻¹)]
    exact inv_anti₀ c.quantum (hTime.trans (le_self_pow₀ hd₁ (by decide)))
  · have hE : Real.exp (-d/2000) ≤ 1 / d^22 :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hExp)
    have hSq₄ : 4 ≤ d^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hd 2
      norm_num at h ⊢
      exact h
    have hNum : 2 + 225 * C^2 / 2 ≤ d^2 := by linarith
    calc
      _ ≤ 2 * (1 / d^22) + ((d^16)⁻¹)^2 / 2 * (225 * C^2 * d^10) :=
        add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      _ = (2 + 225 * C^2 / 2) / d^22 := by field_simp
      _ ≤ d^2 / d^22 := div_le_div_of_nonneg_right hNum (by positivity)
      _ = _ := by field_simp

/-- The interval generator sends every incident column of count at most
`d^5` into the enlarged energy band, up to the stated Hilbert-norm error. -/
theorem newton_colour_leak (c : Constants) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ d : ℝ in atTop, ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {A : Set ℝ}
      (D : Interval c s visible first stage K near T C A), MeasurableSet A →
      NewtonColourForm c D.generator d → ∀ {n : ℕ}, (n : ℝ) ≤ d^5 →
      ∀ {v y : completedHilbert.E}, (base c).F.energy.P (newtonColourBand d 3) v = v →
      finiteCount (base c) n v → Graph D.generator.operator v y →
        let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 4)
        ‖y - P y‖ ≤ (d^4)⁻¹ * ‖v‖ := by
  filter_upwards [finite_difference_rate c C] with d rate
  obtain ⟨hd,ht,hrate⟩ := rate
  intro s visible first stage K near T A D hA form n hn v y hv hN hy
  let h : ℝ := (d^16)⁻¹
  have hd₀ := zero_lt_one.trans_le hd
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨z,hz,hzNorm⟩ := second_generator_bound D hA hC hd hn hv hN hy
  let a := d - 3 * (d/1000)
  let b := d + 3 * (d/1000)
  have hTail := newton_colour_energy D hd₀ (t := h) ht form (a := a) (b := b)
    (by unfold a; linarith) (by unfold a b; linarith) (by unfold b; linarith) hv
  have hBand : Icc (a - d/1000) (b + d/1000) = newtonColourBand d 4 := by
    unfold newtonColourBand a b
    congr 1 <;> ring
  dsimp only at hTail
  rw [hBand] at hTail
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P (newtonColourBand d 4)
  let Q := E.P ((newtonColourBand d 4)ᶜ)
  have hMeas : MeasurableSet (newtonColourBand d 4) := measurableSet_Icc
  have hComp (u : completedHilbert.E) : u - P u = Q u :=
    (eq_sub_of_add_eq' (outer_projection_compl E hMeas u)).symm
  have hvP : P v = v := by
    have hSub : newtonColourBand d 3 ⊆ newtonColourBand d 4 :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hp := outer_projection_of_subset E (I := newtonColourBand d 3)
      measurableSet_Icc hMeas hSub v
    rwa [show E.P (newtonColourBand d 3) v = v from hv] at hp
  have hvQ : Q v = 0 := by rw [← hComp, hvP, sub_self]
  let q : ℂ := (h : ℂ) * Complex.I
  let w := D.flow h v
  let e := w - v - q • y
  have hTaylor : ‖e‖ ≤ h^2 / 2 * ‖z‖ := Fields.rareReturn_stone_taylor D.stone hy hz h
  have hQnorm (u : completedHilbert.E) : ‖Q u‖ ≤ ‖u‖ :=
    (fromSpectral E).contract hMeas.compl u
  have hDiff : q • Q y = Q w - Q e := by
    simp only [e, map_sub, map_smul, hvQ, sub_zero, sub_sub_cancel]
  have hq : ‖q‖ = h := by
    simp [q, Real.norm_eq_abs, abs_of_pos hh]
  change ‖y - P y‖ ≤ (d^4)⁻¹ * ‖v‖
  rw [hComp]
  refine le_of_mul_le_mul_left ?_ hh
  calc
    h * ‖Q y‖ = ‖q • Q y‖ := by rw [norm_smul, hq]
    _ = ‖Q w - Q e‖ := by rw [hDiff]
    _ ≤ ‖Q w‖ + ‖Q e‖ := norm_sub_le _ _
    _ ≤ 2 * Real.exp (-d/2000) * ‖v‖ + h^2 / 2 * ‖z‖ :=
      add_le_add (by rw [← hComp]; exact hTail) ((hQnorm _).trans hTaylor)
    _ ≤ 2 * Real.exp (-d/2000) * ‖v‖ + h^2 / 2 * (225 * C^2 * d^10 * ‖v‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hzNorm (by positivity : 0 ≤ h^2 / 2))
    _ = (2 * Real.exp (-d/2000) + h^2 / 2 * (225 * C^2 * d^10)) * ‖v‖ := by ring
    _ ≤ (h * (d^4)⁻¹) * ‖v‖ := mul_le_mul_of_nonneg_right hrate (norm_nonneg _)
    _ = _ := mul_assoc ..

end QG.Scalar.Laboratory
