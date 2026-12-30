import QG.Scalar.Laboratory.Communication.WorkingSpace.ReferenceFrame
import QG.Scalar.Laboratory.Communication.WorkingSpace.ReferenceCorrection
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalWeights

/-! Reference labels for the fixed clock and working planes. All
weight estimates are made before dilation. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson
open private reference_norm_add_error from QG.Scalar.Laboratory.Communication.WorkingSpace.ReferenceGram

set_option autoImplicit false

variable {ι κ : Type} {j m n : ℕ} {f g : ι → Amp}

def AxisBudget (j m : ℕ) (f : ι → Amp) : Prop :=
  ∀ i, Amplitude (f i) ∧ WeightedLabel (f i) ∧
    normAmp (weightAmp (labelWeight m) (f i)) ≤ (j : ℝ) / 2

def AxisError (j : ℕ) (f g : ι → Amp) : Prop :=
  ∀ i, normAmp (weightAmp (labelWeight 3) (f i - g i)) ≤ (physicalS j)⁻¹

theorem AxisBudget.lower (h : AxisBudget j n f) (hm : m ≤ n) : AxisBudget j m f :=
  fun i => ⟨(h i).1, (h i).2.1,
    (weightedLabel_mono (h i).1 (h i).2.1 hm).trans (h i).2.2⟩

theorem AxisError.symm (h : AxisError j f g) (hf : AxisBudget j m f)
    (hg : AxisBudget j n g) : AxisError j g f := by
  intro i
  have a := (hf i).2.1 3
  have b := (hg i).2.1 3
  have hi := h i
  rw [weightAmp_sub, ← ampLp_norm (amplitude_sub a b), ampLp_sub a b] at hi
  rwa [weightAmp_sub, ← ampLp_norm (amplitude_sub b a), ampLp_sub b a, norm_sub_rev]

/-- Before the stage threshold is fixed, any order of weighted accuracy
can be required for the corrected label. -/
def ReferenceLabel (f : ℕ → Amp) (g : Amp) : Prop :=
  Amplitude g ∧ WeightedLabel g ∧ ∀ m N : ℕ, ∀ᶠ j : ℕ in atTop,
    Amplitude (f j) ∧ WeightedLabel (f j) ∧
    normAmp (weightAmp (labelWeight m) (f j - g)) ≤ (physicalS j)^(-(N : ℤ))

theorem ReferenceLabel.const {a : Amp} (ha : Amplitude a) (hw : WeightedLabel a) :
    ReferenceLabel (fun _ => a) a := by
  refine ⟨ha, hw, fun _ _ => Eventually.of_forall fun j => ⟨ha,hw,?_⟩⟩
  rw [weightAmp_sub, sub_self]
  have h : normAmp 0 = 0 := by simp [normAmp, pairAmp]
  rw [h]
  unfold physicalS
  positivity

theorem ReferenceLabel.axes {c : Constants} (x : Realized c) [Fintype ι]
    {q p : ι → Amp} (h : Shift q p) (hw : ∀ i, WeightedLabel (q i) ∧ WeightedLabel (p i))
    (i : ι) :
    ReferenceLabel (fun j => referenceQ x (physicalS j) q i) (q i) ∧
    ReferenceLabel (fun j => referenceP x (physicalS j) q p i) (p i) := by
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hRef (m N : ℕ) := hS.eventually (eventually_referenceAxes x h
    (fun l => (hw l).1) (fun l => (hw l).2) m N)
  exact ⟨⟨(h.1 i).1, (hw i).1, fun m N => (hRef m N).mono fun _ hj =>
      ⟨(hj i).1, (hj i).2.2.1, (hj i).2.2.2.2.1⟩⟩,
    ⟨(h.1 i).2, (hw i).2, fun m N => (hRef m N).mono fun _ hj =>
      ⟨(hj i).2.1, (hj i).2.2.2.1, (hj i).2.2.2.2.2⟩⟩⟩

theorem eventually_axisBudget [Finite ι] {a : ℕ → ι → Amp}
    (h : ∀ i, ReferenceLabel (fun j => a j i) (g i)) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, AxisBudget j m (a j) ∧ AxisBudget j m g ∧ AxisError j (a j) g := by
  have hall : ∀ᶠ j : ℕ in atTop, ∀ i, (Amplitude (a j i) ∧ WeightedLabel (a j i) ∧
      normAmp (weightAmp (labelWeight m) (a j i)) ≤ (j : ℝ)/2) ∧
      normAmp (weightAmp (labelWeight m) (g i)) ≤ (j : ℝ)/2 ∧
      normAmp (weightAmp (labelWeight 3) (a j i - g i)) ≤ (physicalS j)⁻¹ := by
    apply eventually_all.mpr
    intro i
    let M := normAmp (weightAmp (labelWeight m) (g i))
    filter_upwards [(h i).2.2 m 0, (h i).2.2 3 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (M+1))] with j hj he hb
    have he' := hj.2.2
    rw [weightAmp_sub, Nat.cast_zero, neg_zero, zpow_zero] at he'
    have hM : M+1 ≤ (j : ℝ)/2 := by linarith only [hb]
    refine ⟨⟨hj.1, hj.2.1, (reference_norm_add_error (hj.2.1 m) ((h i).2.1 m)).trans
      ((add_le_add le_rfl he').trans hM)⟩, (le_add_of_nonneg_right zero_le_one).trans hM, ?_⟩
    simpa only [Nat.cast_one, zpow_neg_one] using he.2.2
  exact hall.mono fun _ hj => ⟨fun i => (hj i).1,
    fun i => ⟨(h i).1,(h i).2.1,(hj i).2.1⟩, fun i => (hj i).2.2⟩

end QG.Scalar.Measurements.Laboratory
