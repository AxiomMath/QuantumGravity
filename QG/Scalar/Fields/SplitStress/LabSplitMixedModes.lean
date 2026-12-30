import QG.Scalar.Fields.SplitStress.LabSplitMixedWeight
import QG.Boson.Removal.Pair.Lift

/-! The fixed-spin mixed kernel and its two Schur marginals on mode measure. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Canonical.AppliedStress (centerBump)
open private spinLift spinSet from QG.Boson.Removal.Pair.Lift

set_option autoImplicit false

local notation "MixedModes" => Modes 1 × Modes 1

private theorem mixedMomentum_measurable : Measurable (fun x : Modes 1 => x.1 0) :=
  (measurable_pi_apply 0).comp measurable_fst

private theorem mixedSpin_measurable : Measurable (fun x : Modes 1 => x.2 0) :=
  (measurable_pi_apply 0).comp measurable_snd

private theorem mixedSpins_measurable (i i' : Component) :
    MeasurableSet {p : MixedModes | p.1.2 0 = i ∧ p.2.2 0 = i'} := by
  exact ((mixedSpin_measurable.comp measurable_fst) (measurableSet_singleton i)).inter
    ((mixedSpin_measurable.comp measurable_snd) (measurableSet_singleton i'))

/-- The usual pair lift acts on exactly the specified spin of each single leg. -/
theorem labSplit_pairLift_one_apply (i i' : Component) (F : MomentumPair → ℂ) (p : MixedModes) :
    pairLift (d := 1) (e := 1) rfl i i' F p =
      if p.1.2 0 = i ∧ p.2.2 0 = i' then F (p.1.1 0, p.2.1 0) else 0 := by
  have hx :
      (pairJoin (d := 1) (e := 1) rfl).symm
        (spinEmbed (p.1.2 0) (p.2.2 0) (p.1.1 0, p.2.1 0)) = p := by
    rw [pairJoin_symm_11]
    apply Prod.ext <;> apply Prod.ext <;> funext a <;> fin_cases a <;> rfl
  have he : pairJoin (d := 1) (e := 1) rfl p =
      spinEmbed (p.1.2 0) (p.2.2 0) (p.1.1 0, p.2.1 0) := by
    simpa only [MeasurableEquiv.apply_symm_apply] using
      (congrArg (pairJoin (d := 1) (e := 1) rfl) hx).symm
  have hs : pairJoin (d := 1) (e := 1) rfl p ∈ spinSet i i' ↔
      p.1.2 0 = i ∧ p.2.2 0 = i' := by
    rw [he]
    change (![p.1.2 0, p.2.2 0] : Spins 2) = ![i, i'] ↔ _
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
  rw [pairLift, Function.comp_apply, spinLift]
  by_cases h : p.1.2 0 = i ∧ p.2.2 0 = i'
  · rw [Set.indicator_of_mem (hs.mpr h), he, ite_eq_left h]
    simp only [spinEmbed, MeasurableEquiv.apply_symm_apply]
  · rw [Set.indicator_of_notMem (mt hs.mp h), ite_eq_right h]

private theorem mixedPairLift_measurable (i i' : Component) {F : MomentumPair → ℂ}
    (hF : Measurable F) : Measurable (pairLift (d := 1) (e := 1) rfl i i' F) := by
  rw [show pairLift (d := 1) (e := 1) rfl i i' F =
      (fun p => if p.1.2 0 = i ∧ p.2.2 0 = i' then F (p.1.1 0, p.2.1 0) else 0) from
    funext (labSplit_pairLift_one_apply i i' F)]
  exact (hF.comp ((mixedMomentum_measurable.comp measurable_fst).prodMk
    (mixedMomentum_measurable.comp measurable_snd))).ite (mixedSpins_measurable i i') measurable_const

private def singleSpinSet (i : Component) : Set (Modes 1) := Prod.snd ⁻¹' {![i]}

private theorem singleSpinSet_mem (i : Component) (x : Modes 1) :
    x ∈ singleSpinSet i ↔ x.2 0 = i := by
  change x.2 = (![i] : Spins 1) ↔ x.2 0 = i
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext a
    fin_cases a
    exact h

private def singleMomentum : Shell 1 ≃ᵐ Space3 := MeasurableEquiv.funUnique (Fin 1) Space3

private def singleSpinEmbed (i : Component) (k : Space3) : Modes 1 :=
  (singleMomentum.symm k, ![i])

private theorem singleSpinEmbed_measurableEmbedding (i : Component) :
    MeasurableEmbedding (singleSpinEmbed i) :=
  singleMomentum.symm.measurableEmbedding.prodMk_right _

private theorem singleSpinMeasure (i : Component) :
    (dm 1).restrict (singleSpinSet i) = Measure.map (singleSpinEmbed i) volume := by
  have hp : MeasurePreserving singleMomentum (volume : Measure (Shell 1)) volume :=
    volume_preserving_funUnique _ _
  have hs : singleSpinSet i = Set.univ ×ˢ {![i]} := by
    ext x
    simp [singleSpinSet]
  rw [hs, dm, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
    Measure.count_singleton, one_smul, Measure.prod_dirac, ← hp.symm.map_eq,
    Measure.map_map measurable_prodMk_right singleMomentum.symm.measurable]
  rfl

private theorem singleSpin_integral (i : Component) {F : Space3 → ℝ} (hF : Integrable F) :
    Integrable ((singleSpinSet i).indicator (fun x : Modes 1 => F (x.1 0))) (dm 1) ∧
      (∫ x, (singleSpinSet i).indicator (fun x : Modes 1 => F (x.1 0)) x ∂dm 1) = ∫ k, F k := by
  have hs : MeasurableSet (singleSpinSet i) :=
    measurable_snd (measurableSet_singleton _)
  constructor
  · rw [integrable_indicator_iff hs, IntegrableOn, singleSpinMeasure,
      (singleSpinEmbed_measurableEmbedding i).integrable_map_iff]
    exact hF
  · rw [integral_indicator hs, singleSpinMeasure, (singleSpinEmbed_measurableEmbedding i).integral_map]
    rfl

/-- The common real envelope on the two fixed spin fibres. -/
def labSplitMixedModesEnvelope (c : Constants) (R : Smoothing) (ρ : ℝ) (i i' : Component)
    (p : MixedModes) : ℝ :=
  if p.1.2 0 = i ∧ p.2.2 0 = i' then labSplitMixedWeightedEnvelope c R ρ (p.1.1 0 - p.2.1 0) else 0

theorem labSplitMixedModesEnvelope_nonneg (c : Constants) (R : Smoothing) (ρ : ℝ) (i i' : Component)
    (p : MixedModes) : 0 ≤ labSplitMixedModesEnvelope c R ρ i i' p := by
  unfold labSplitMixedModesEnvelope
  split
  · exact labSplitMixedWeightedEnvelope_nonneg c R ρ _
  · exact le_rfl

theorem labSplitMixedModesEnvelope_measurable (c : Constants) (R : Smoothing) (ρ : ℝ) (i i' : Component) :
    Measurable (labSplitMixedModesEnvelope c R ρ i i') :=
  ((labSplitMixedWeightedEnvelope_measurable c R ρ).comp
    ((mixedMomentum_measurable.comp measurable_fst).sub (mixedMomentum_measurable.comp measurable_snd))).ite
    (mixedSpins_measurable i i') measurable_const

/-- Each Schur integral is the full Lebesgue envelope mass on the selected fixed spin,
and is zero on every other fixed spin. Counting measure gives the active spin mass one. -/
theorem labSplitMixedModesEnvelope_marginals (c : Constants) (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ)
    (i i' : Component) :
    let D := labSplitMixedModesEnvelope c R ρ i i'
    let B := labSplitMixedWeightedConstant c R * max 1 ρ⁻¹ / ρ ^ 3
    (∀ x : Modes 1, Integrable (fun y => D (x, y)) (dm 1) ∧
      (∫ y, D (x, y) ∂dm 1) = if x.2 0 = i then B else 0) ∧
    (∀ y : Modes 1, Integrable (fun x => D (x, y)) (dm 1) ∧
      (∫ x, D (x, y) ∂dm 1) = if y.2 0 = i' then B else 0) := by
  dsimp only
  have hMass := labSplitMixedWeightedEnvelope_integral c R hρ
  have hInt := labSplitMixedWeightedEnvelope_integrable c R hρ
  constructor
  · intro x
    by_cases hx : x.2 0 = i
    · have he : (fun y => labSplitMixedModesEnvelope c R ρ i i' (x, y)) =
          (singleSpinSet i').indicator (fun y => labSplitMixedWeightedEnvelope c R ρ (x.1 0 - y.1 0)) := by
        funext y
        simp only [labSplitMixedModesEnvelope, hx, true_and, Set.indicator, singleSpinSet_mem]
      rw [he, ite_eq_left hx]
      obtain ⟨hi, heq⟩ := singleSpin_integral i' (hInt.comp_sub_left (x.1 0))
      exact ⟨hi, heq.trans ((integral_sub_left_eq_self _ volume _).trans hMass)⟩
    · simp [labSplitMixedModesEnvelope, hx]
  · intro y
    by_cases hy : y.2 0 = i'
    · have he : (fun x => labSplitMixedModesEnvelope c R ρ i i' (x, y)) =
          (singleSpinSet i).indicator (fun x => labSplitMixedWeightedEnvelope c R ρ (x.1 0 - y.1 0)) := by
        funext x
        simp only [labSplitMixedModesEnvelope, hy, and_true, Set.indicator, singleSpinSet_mem]
      rw [he, ite_eq_left hy]
      obtain ⟨hi, heq⟩ := singleSpin_integral i (hInt.comp_sub_right (y.1 0))
      exact ⟨hi, heq.trans ((integral_sub_right_eq_self _ _).trans hMass)⟩
    · simp [labSplitMixedModesEnvelope, hy]

/-- Both Schur marginals are integrable with a common bound independent of the frame and spins. -/
theorem labSplitMixedModesEnvelope_schur (c : Constants) (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ)
    (i i' : Component) :
    let D := labSplitMixedModesEnvelope c R ρ i i'
    let B := labSplitMixedWeightedConstant c R * max 1 ρ⁻¹ / ρ ^ 3
    (∀ x : Modes 1, Integrable (fun y => D (x, y)) (dm 1) ∧ (∫ y, D (x, y) ∂dm 1) ≤ B) ∧
    (∀ y : Modes 1, Integrable (fun x => D (x, y)) (dm 1) ∧ (∫ x, D (x, y) ∂dm 1) ≤ B) := by
  dsimp only
  have hB : 0 ≤ labSplitMixedWeightedConstant c R * max 1 ρ⁻¹ / ρ ^ 3 := by
    rw [← labSplitMixedWeightedEnvelope_integral c R hρ]
    exact integral_nonneg (labSplitMixedWeightedEnvelope_nonneg c R ρ)
  obtain ⟨hRow, hCol⟩ := labSplitMixedModesEnvelope_marginals c R hρ i i'
  constructor
  · intro x
    refine ⟨(hRow x).1, (hRow x).2.trans_le ?_⟩
    split
    · exact le_rfl
    · exact hB
  · intro y
    refine ⟨(hCol y).1, (hCol y).2.trans_le ?_⟩
    split
    · exact le_rfl
    · exact hB

section Kernels

variable (c : Constants) (R : Smoothing) (h : Mat3) (j j' : Index) (i i' : Component) (ρ b : ℝ)
variable (r : Space3)

/-- One outgoing and one incoming mode, with both removal weights and incoming energy divided out. -/
def labSplitOrdinaryMixedModes (n : ℕ) : MixedModes → ℂ :=
  pairLift (d := 1) (e := 1) rfl i i'
    (fun p => labSplitOrdinaryMixedWeighted c R h j j' i i' ρ b r n p.1 p.2)

/-- The limiting divided mixed kernel on the same fixed spin fibres. -/
def labSplitOrdinaryMixedModesLimit : MixedModes → ℂ :=
  pairLift (d := 1) (e := 1) rfl i i'
    (fun p => labSplitOrdinaryMixedWeightedLimit c R h j j' i i' ρ b r p.1 p.2)

theorem labSplitOrdinaryMixedModes_measurable (hρ : 0 < ρ) (n : ℕ) :
    Measurable (labSplitOrdinaryMixedModes c R h j j' i i' ρ b r n) :=
  mixedPairLift_measurable i i' (labSplitOrdinaryMixedWeighted_measurable c R h j j' i i' ρ b hρ r n)

theorem labSplitOrdinaryMixedModesLimit_measurable (hρ : 0 < ρ) :
    Measurable (labSplitOrdinaryMixedModesLimit c R h j j' i i' ρ b r) :=
  mixedPairLift_measurable i i' (labSplitOrdinaryMixedWeightedLimit_measurable c R h j j' i i' ρ b hρ r)

theorem labSplitOrdinaryMixedModes_tendsto (hρ : 0 < ρ) (p : MixedModes) :
    Tendsto (fun n => labSplitOrdinaryMixedModes c R h j j' i i' ρ b r n p) atTop
      (𝓝 (labSplitOrdinaryMixedModesLimit c R h j j' i i' ρ b r p)) := by
  simp only [labSplitOrdinaryMixedModes, labSplitOrdinaryMixedModesLimit, labSplit_pairLift_one_apply]
  by_cases hp : p.1.2 0 = i ∧ p.2.2 0 = i'
  · simpa only [ite_eq_left hp] using
      labSplitOrdinaryMixedWeighted_tendsto c R h j j' i i' ρ b hρ r (p.1.1 0) (p.2.1 0)
  · simp only [ite_eq_right hp, tendsto_const_nhds]

/-- A single nonnegative envelope controls all stages and the limit, uniformly in the admissible frame. -/
theorem labSplitOrdinaryMixedModes_norm_le (hρ : 0 < ρ) (hb : 0 ≤ b) (hh : h.PosDef)
    (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) :
    (∀ n p, ‖labSplitOrdinaryMixedModes c R h j j' i i' ρ b r n p‖ ≤
      labSplitMixedModesEnvelope c R ρ i i' p) ∧
    (∀ p, ‖labSplitOrdinaryMixedModesLimit c R h j j' i i' ρ b r p‖ ≤
      labSplitMixedModesEnvelope c R ρ i i' p) := by
  obtain ⟨hStage, hLimit⟩ := labSplitOrdinaryMixedWeighted_norm_le c R h j j' i i' hρ hb hh hclose r
  constructor
  · intro n p
    by_cases hp : p.1.2 0 = i ∧ p.2.2 0 = i'
    · simpa only [labSplitOrdinaryMixedModes, labSplit_pairLift_one_apply, labSplitMixedModesEnvelope, ite_eq_left hp]
        using hStage n (p.1.1 0) (p.2.1 0)
    · simp [labSplitOrdinaryMixedModes, labSplit_pairLift_one_apply, labSplitMixedModesEnvelope, hp]
  · intro p
    by_cases hp : p.1.2 0 = i ∧ p.2.2 0 = i'
    · simpa only [labSplitOrdinaryMixedModesLimit, labSplit_pairLift_one_apply, labSplitMixedModesEnvelope, ite_eq_left hp]
        using hLimit (p.1.1 0) (p.2.1 0)
    · simp [labSplitOrdinaryMixedModesLimit, labSplit_pairLift_one_apply, labSplitMixedModesEnvelope, hp]

/-- Restore both removal weights and the incoming energy to recover the literal mixed stage integral. -/
theorem labSplitOrdinaryMixedModes_mul (hρ : 0 < ρ) (hb : 0 ≤ b) (n : ℕ) (p : MixedModes) :
    labSplitOrdinaryMixedModes c R h j j' i i' ρ b r n p *
        ((labSplitMixedLegWeight c.hbar b (p.1.1 0) : ℂ) * (labSplitMixedLegWeight c.hbar b (p.2.1 0) : ℂ)) *
        ((1 + ‖p.2.1 0‖ : ℝ) : ℂ) =
      pairLift (d := 1) (e := 1) rfl i i' (fun q =>
        (∫ a, (centerBump R ρ r a : ℂ) *
          amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j) q.1 i *
          conj (amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j') q.2 i')) *
          labSplitTimeFactor R ρ (‖q.1‖ - ‖q.2‖)) p := by
  simp only [labSplitOrdinaryMixedModes, labSplit_pairLift_one_apply]
  by_cases hp : p.1.2 0 = i ∧ p.2.2 0 = i'
  · simp only [ite_eq_left hp, labSplitOrdinaryMixedWeighted_mul c R h j j' i i' ρ b hρ hb,
      labSplitOrdinaryMixed]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))
  · simp only [ite_eq_right hp, zero_mul]

/-- Restore the same factors on the limit to recover the normalized undivided mixed kernel. -/
theorem labSplitOrdinaryMixedModesLimit_mul (hb : 0 ≤ b) (p : MixedModes) :
    labSplitOrdinaryMixedModesLimit c R h j j' i i' ρ b r p *
        ((labSplitMixedLegWeight c.hbar b (p.1.1 0) : ℂ) * (labSplitMixedLegWeight c.hbar b (p.2.1 0) : ℂ)) *
        ((1 + ‖p.2.1 0‖ : ℝ) : ℂ) =
      pairLift (d := 1) (e := 1) rfl i i' (fun q =>
        (labSplitFourierNormalization : ℂ) *
          (labSplitY c h j q.1 i * conj (labSplitY c h j' q.2 i')) *
          transform R.u (ρ • (q.1 - q.2)) * labSplitMixedMultiplierLimit R ρ r q.1 q.2) p := by
  simp only [labSplitOrdinaryMixedModesLimit, labSplit_pairLift_one_apply]
  by_cases hp : p.1.2 0 = i ∧ p.2.2 0 = i'
  · simp only [ite_eq_left hp, labSplitOrdinaryMixedWeightedLimit_mul c R h j j' i i' ρ b hb, labSplitMixedKernel]
    let d : ℂ := ((1 + ‖p.2.1 0‖ : ℝ) : ℂ)
    have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [div_eq_mul_inv]
    calc
      _ = ((labSplitFourierNormalization : ℂ) *
            (labSplitY c h j (p.1.1 0) i * conj (labSplitY c h j' (p.2.1 0) i')) *
            transform R.u (ρ • (p.1.1 0 - p.2.1 0)) *
            labSplitMixedMultiplierLimit R ρ r (p.1.1 0) (p.2.1 0)) * (d⁻¹ * d) := by
          dsimp only [d]
          ring
      _ = _ := by rw [inv_mul_cancel₀ hd, mul_one]
  · simp only [ite_eq_right hp, zero_mul]

end Kernels

end QG.Scalar.Fields
