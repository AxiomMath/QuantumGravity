import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPrices
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadPowers

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private stone_graph_unique from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUnique
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {N : ℕ} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

/-- The additive and Stone terms of the fitted charge preserve joint columns
under the fixed-order prices of the selected dates. -/
theorem broad_charge_control {L B t : ℕ → ℝ} {y : ℕ → Amp} {A R : ℕ → EndJ}
    (hL : Tendsto L atTop atTop) (hp : BroadPrices w L y)
    (h : ∀ᶠ n in atTop, BroadCharge c (L n) (B n) (t n) (toAmp c (y n)) (A n) (R n)) :
    BroadControlled Jc L A ∧ BroadControlled Jc L R := by
  have hConst (D : ℝ) : subpower atTop L (fun _ => D) 0 := by
    intro ε hε
    simpa only [Function.comp_apply, zero_add] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |D|
  constructor
  · apply BroadControlled.of_bounds hL
    intro m
    refine ⟨m + 2, fun _ => (c.length / c.hbar) ^ 2, hConst _, ?_⟩
    filter_upwards [h] with n hn
    obtain ⟨A', hGraph, hBound, _, _⟩ := broad_additive_joint c (L n) (B n) (t n)
    have hA : A n = A' := LinearMap.ext fun v => Subtype.ext (graphUnique (hn.graph v) (hGraph v))
    rw [hA]
    exact hBound m
  · obtain ⟨C, hC, hLift⟩ := newton_joint_stone completedSectors c
    apply BroadControlled.of_bounds hL
    intro m
    obtain ⟨D, hD, hPrices⟩ := hp m
    refine ⟨m + 1, fun n => C m * D n, closing_pair_subpower_mul hL (hConst (C m)) hD, ?_⟩
    filter_upwards [h, hPrices] with n hn hPrice
    obtain ⟨X, R', hX, hGraph, hBound⟩ := hLift hn.line.amplitude hn.line.weighted
    obtain ⟨Y, hY, hR⟩ := hn.line.action
    have hEq : R n = R' :=
      LinearMap.ext fun v => Subtype.ext (stone_graph_unique hY hX (hR v) (hGraph v))
    rw [hEq]
    exact movingCoreBound_mono
      (mul_le_mul_of_nonneg_left (hPrice.charge (B n) (t n)) (hC m)) (hBound m)

variable (c) in
/-- Each centered spectral power is realized by the same ordered power of
the scaled joint-core charge. -/
theorem broad_charge_joint_powers (L B t : ℝ) (hL : 1 ≤ L)
    {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y))
    {A R : EndJ} (h : BroadCharge c L B t (toAmp c y) A R) :
    let S := completedSectors
    let f := toAmp c y
    let a := newtonProfileCentre c L B t f
    let U := (S.displacement (L • f)).trans (S.scaling L)
    let d (q : ℝ) := ((q - a : ℝ) : ℂ)
    let K := (L : ℂ)⁻¹ • R + ((L : ℂ)⁻¹) ^ 2 • A
    ∀ (n : ℕ) (v : CoreJ),
      Graph (((newtonColourCharge c B t).spectral S).mult (d ^ n)) (U v.1) (U ((K ^ n) v).1) := by
  intro S f a U d K
  obtain ⟨P⟩ := broad_insertion c hL B t hy hf
  let K' := ((L⁻¹ : ℝ) : ℂ) • P.linear + ((L⁻¹ : ℝ) : ℂ) ^ 2 • P.additive
  obtain ⟨hAdd, hLin⟩ := h.restrict P
  have hRes : BroadRestriction c K K' := by
    simpa only [K, K', Complex.ofReal_inv] using
      (hLin.smul ((L : ℂ)⁻¹)).add (hAdd.smul (((L : ℂ)⁻¹) ^ 2))
  have hPow (n : ℕ) : BroadRestriction c (K ^ n) (K' ^ n) := by
    induction n with
    | zero =>
      intro v
      simp only [pow_zero, Module.End.one_apply]
      rfl
    | succ n ih => simpa only [pow_succ] using ih.mul hRes
  intro n v
  have hGraph := broad_charge_powers c (zero_lt_one.trans_le hL) B t hy hf P n (newtonJointToFree S c v)
  change Graph (((newtonColourCharge c B t).spectral S).mult (d ^ n))
    (U v.1) (U ((K' ^ n) (newtonJointToFree S c v)).1) at hGraph
  rwa [← hPow n v] at hGraph

end QG.Scalar.Dynamics.Radiation
