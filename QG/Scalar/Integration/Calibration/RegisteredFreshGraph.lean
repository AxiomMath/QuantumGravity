import QG.Scalar.Integration.Calibration.RegisteredSelectedGraphs
import QG.Scalar.Fields.Returns.Laws.Concentration

/-! A first energy graph for the actual fresh preparation on the dates. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private assigned_vacuum from QG.Scalar.Geometry.Normalization.PriorGaussianLoadedPower
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Uniform fresh graph on the physical cut vacuum for any fixed
controlled spectral product, before testing the late displacement. -/
theorem RegisteredPair.selectedReceiverFreshControlledGraph
    {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
    {o : OperatingData completedHilbert} {J : ℝ}
    {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (J₀ : Unitary (finalCut F p o).H (finalCut F p o).H)
    (hJ₀ : GraphControl (finalCut F p o).F.energy J₀)
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    let x := finalCut F p o
    ∃ e : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
      let f := R • dilate (length c R) (toAmp units ((B.pair.ref i).evolution.y a))
      let V := ((lateShear c).W completedSectors whiteBasis f).trans J₀
      ∃ z : x.H.E, Graph x.F.energy.operator (V x.F.o) (V z) ∧ ‖z‖ ≤ C * R ^ e := by
  let x := finalCut F p o
  obtain ⟨l, _, A, hA, hFit⟩ := calibrationControlled_powerOrder (x := x) J₀ hJ₀
  choose U hU hMacro using fun i =>
    continuation_compact_macroLabelNorm (B.pair.ref i).evolution (hK i) (l+2)
  let U₀ := max (U false) (U true)
  have hMax (i : Bool) : U i ≤ U₀ := by cases i <;> simp [U₀]
  have hU₀ : 0 ≤ U₀ := (hU false).trans (hMax false)
  obtain ⟨Q, hQ, hWeyl⟩ := cutWeyl_powerPolynomial (lateShear c) completedSectors whiteBasis l
  let L := c.length * U₀
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hU₀
  let C := A * Q * (1 + L) ^ (7*l)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨14*l, 1+C, by positivity, ?_⟩
  intro i a ha R hR hLength f₀ V
  let y := (B.pair.ref i).evolution.y a
  let u := toAmp units y
  let f : Amp := R • dilate (length c R) u
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hLength₀ : 0 < length c R := zero_lt_one.trans_le hLength
  have hu : Amplitude u := ((B.pair.ref i).evolution.lift a).2.2.1
  have huW := continuation_macro_labelWeight (B.pair.ref i).evolution a (l+2)
  have hDilate := labelWeight_dilate_valid (l+2) hLength₀ hu huW
  have ef : f = (R : ℂ) • dilate (length c R) u := rfl
  have hf : Amplitude f := ef ▸ amplitude_smul _ (dilate_valid hLength₀ hu)
  have hfW : Amplitude (weightAmp (labelWeight (l+2)) f) := by
    rw [ef, weighted_amp_smul]
    exact amplitude_smul _ hDilate
  have hLengthPow : length c R ^ (3 / 4 : ℝ) ≤ length c R := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hLength (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hfNorm : normAmp (weightAmp (labelWeight (l+2)) f) ≤ L * R ^ 2 := by
    rw [ef, weighted_amp_smul, normAmp_smul_eq hDilate, Complex.norm_real, Real.norm_of_nonneg hR₀]
    calc
      _ ≤ R * (length c R ^ (3 / 4 : ℝ) * normAmp (weightAmp (labelWeight (l+2)) u)) :=
        mul_le_mul_of_nonneg_left (dilate_labelWeightedNorm_le (l+2) hLength hu huW) hR₀
      _ ≤ R * (length c R * U₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hLengthPow ((hMacro i a ha).trans (hMax i))
          (Real.sqrt_nonneg _) hLength₀.le) hR₀
      _ = _ := by dsimp only [length, L]; ring
  let vacuum : completedHilbert.E := x.o
  have hVacNorm : ‖vacuum‖ = 1 := by
    change ‖x.o‖ = 1
    exact Fields.vacuum_norm x
  have hv : Graph ((completedSectors.fock c.hbar).energy.power l) vacuum vacuum :=
    Fields.vacuum_power x (l : ℝ)
  obtain ⟨b, hb, hbNorm⟩ := hWeyl hf hfW hv
  have hFitGraph : Graph (x.F.energy.power l)
      ((lateShear c).W completedSectors whiteBasis f x.o) b := hb
  obtain ⟨z, hz, hzNorm⟩ := hFit hFitGraph
  let v := V x.F.o
  have hvNorm : ‖v‖ = 1 := by
    refine (V.norm_map x.F.o).trans ?_
    rw [show x.F.o = x.o from x.Q.vacuum.symm]
    exact Fields.vacuum_norm x
  change Graph (x.F.energy.power 1) (V x.o) z at hz
  rw [show x.o = x.F.o from x.Q.vacuum] at hz
  have hPrice : 1 + normAmp (weightAmp (labelWeight (l+2)) f) ≤ (1 + L) * R ^ 2 := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hR) hfNorm
  have hzPrice : ‖z‖ ≤ C * R ^ (14*l) := by
    have hbPrice : ‖b‖ ≤ Q * ((1 + L) * R ^ 2) ^ (7*l) := by
      rw [hVacNorm, mul_one] at hbNorm
      refine hbNorm.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity [show 0 ≤ normAmp (weightAmp (labelWeight (l+2)) f)
          from Real.sqrt_nonneg _]) hPrice _) hQ)
    calc
      _ ≤ A * ‖b‖ := hzNorm
      _ ≤ A * (Q * ((1 + L) * R ^ 2) ^ (7*l)) := mul_le_mul_of_nonneg_left hbPrice hA.le
      _ = _ := by rw [mul_pow, ← pow_mul, show 2 * (7*l) = 14*l by omega]; dsimp only [C]; ring
  refine ⟨V.symm (z - v), ?_, ?_⟩
  · rw [V.apply_symm_apply]
    exact (powerOne x.F.energy v (z - v)).mp (by simpa only [sub_add_cancel] using hz)
  refine (V.symm.norm_map (z - v)).trans_le ?_
  calc
    _ ≤ ‖z‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ C * R ^ (14*l) + 1 := by rw [hvNorm]; exact add_le_add hzPrice le_rfl
    _ ≤ C * R ^ (14*l) + R ^ (14*l) := add_le_add le_rfl (one_le_pow₀ hR)
    _ = _ := by ring

/-- The same original reference prepared from the installed vacuum has a
uniform polynomial graph in the fitted energy representation. -/
theorem RegisteredPair.selectedReceiverFreshGraph
    {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
    {q : CutPlan F.stopLaws P k} {o s : OperatingData completedHilbert} {J : ℝ}
    {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    let x := finalCut F p o
    ∃ e : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
      ∃ z : x.H.E, Graph x.F.energy.operator
        (x.energyMap (fresh (Fields.field F.finalLaws p o) R ((B.pair.ref i).evolution.y a))) z ∧
        ‖z‖ ≤ C * R ^ e := by
  let x := finalCut F p o
  let w := Fields.field F.finalLaws p o
  have hAssigned : Assigned x (registeredFactors F p o) := h.1.2.2
  obtain ⟨e, C, hC, hGraph⟩ := RegisteredPair.selectedReceiverFreshControlledGraph
    B (x.J.trans x.energyMap) hAssigned.2.2.2.1 K hK
  refine ⟨e, C, hC, ?_⟩
  intro i a ha R hR hLength
  let y := (B.pair.ref i).evolution.y a
  let f := R • dilate (length c R) (toAmp units y)
  let V := ((lateShear c).W completedSectors whiteBasis f).trans (x.J.trans x.energyMap)
  have hf : Amplitude f := by
    change Amplitude ((R : ℂ) • dilate (length c R) (toAmp units y))
    exact amplitude_smul _ (dilate_valid (zero_lt_one.trans_le hLength)
      ((B.pair.ref i).evolution.lift a).2.2.1)
  have hFresh : fresh w R y = x.J ((lateShear c).W completedSectors whiteBasis f x.F.o) := by
    change w.W f x.o = _
    conv_lhs => rw [← assigned_vacuum hAssigned]
    rw [show x.F.o = x.o from x.Q.vacuum.symm]
    exact Fields.field_action x (lateShear c) completedSectors whiteBasis rfl w hf x.o
  obtain ⟨z, hz, hNorm⟩ := hGraph i a ha hR hLength
  refine ⟨V z, ?_, (V.norm_map z).trans_le hNorm⟩
  rw [hFresh]
  exact hz

end QG.Scalar.Integration
