import QG.Scalar.Fields.Occupation.OccupiedSoft

/-! The literal conversion projection, with its gap on the whole list. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open private outerSmallSquare_measurable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

variable {c : Constants} {x : Realized c}

private def conversionHighBand (c : Constants) (B : ℝ) : Set Space3 :=
  {k | B^(-(1/8) : ℝ) ≤ frequency c k}

private theorem conversionHighBand_measurable (c : Constants) (B : ℝ) :
    MeasurableSet (conversionHighBand c B) :=
  measurableSet_le measurable_const (measurable_const.mul continuous_norm.measurable)

private def conversionHighCount (c : Constants) (B : ℝ) : ShellObservable ℝ :=
  relativeEntry_countBandNumber (conversionHighBand c B) (conversionHighBand_measurable c B)

/-- The right projection in the conversion generator. The active
particle count, positive total count, small square and whole-list gap
all use the original frequency thresholds in body units. -/
def conversionEligible (c : Constants) (B price : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  5 ≤ n ∧ (n : ℝ) ≤ B^4 ∧ (conversionHighCount c B).value n k ≤ B^(1/32 : ℝ) ∧
    price < outerSmallSquare c B k ∧
    ∀ i, frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∨ B^(-(1/8) : ℝ) ≤ frequency c (k i)

private theorem conversionEligible_measurable (c : Constants) (B price : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | conversionEligible c B price k} := by
  have hGap (i : Fin n) : MeasurableSet {k : Shell n |
      frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∨ B^(-(1/8) : ℝ) ≤ frequency c (k i)} := by
    have h : Measurable (fun k : Shell n => frequency c (k i)) :=
      measurable_const.mul (measurable_pi_apply i).norm
    exact (measurableSet_le h measurable_const).union (measurableSet_le measurable_const h)
  have hGapAll : MeasurableSet {k : Shell n | ∀ i, frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∨
      B^(-(1/8) : ℝ) ≤ frequency c (k i)} := by
    rw [show {k : Shell n | ∀ i, frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∨
      B^(-(1/8) : ℝ) ≤ frequency c (k i)} =
        ⋂ i, {k : Shell n | frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∨
          B^(-(1/8) : ℝ) ≤ frequency c (k i)} by ext k; simp]
    exact MeasurableSet.iInter hGap
  change MeasurableSet ({_k : Shell n | 5 ≤ n} ∩ ({_k : Shell n | (n : ℝ) ≤ B^4} ∩
    ({k : Shell n | (conversionHighCount c B).value n k ≤ B^(1/32 : ℝ)} ∩
      ({k : Shell n | price < outerSmallSquare c B k} ∩
        {k : Shell n | ∀ i, frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∨
          B^(-(1/8) : ℝ) ≤ frequency c (k i)}))))
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_le ((conversionHighCount c B).measurable n) measurable_const).inter
      ((measurableSet_lt measurable_const (outerSmallSquare_measurable c B n)).inter
        hGapAll)))

private def conversionObservable (c : Constants) (B price : ℝ) : ShellObservable ℝ where
  value n k := if conversionEligible c B price k then 1 else 0
  measurable n := measurable_const.ite (conversionEligible_measurable c B price n) measurable_const
  perm n π k := by
    have hSquare : outerSmallSquare c B (k ∘ π) = outerSmallSquare c B k :=
      Equiv.sum_comp π fun i =>
        if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then frequency c (k i)^2 else 0
    have hGap : (∀ i, frequency c ((k ∘ π) i) ≤ (Real.sqrt B)⁻¹ ∨
        B^(-(1/8) : ℝ) ≤ frequency c ((k ∘ π) i)) ↔
        (∀ i, frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∨
          B^(-(1/8) : ℝ) ≤ frequency c (k i)) := by
      constructor
      · intro h i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (π.symm i)
      · exact fun h i => h (π i)
    have hEq : conversionEligible c B price (k ∘ π) ↔ conversionEligible c B price k := by
      simp only [conversionEligible, (conversionHighCount c B).perm n π k, hSquare, hGap]
    by_cases h : conversionEligible c B price k
    · rw [ite_eq_left (hEq.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hp => h (hEq.mp hp)), ite_eq_right h]

/-- The multiplication projection corresponding to the full test in the
original conversion sandwich. -/
def outerConversionProjection (S : Sectors x.H) (c : Constants) (B price : ℝ) : Op x.H :=
  ((conversionObservable c B price).spectral S).P {1}

theorem outerConversionProjection_project (S : Sectors x.H) (B price : ℝ) :
    Body.project (outerConversionProjection S c B price) := by
  let E := (conversionObservable c B price).spectral S
  have h : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  exact ⟨E.symm _ h, by
    change E.P {1} * E.P {1} = E.P {1}
    rw [← E.inter _ _ h h, inter_self]⟩

theorem outerConversionProjection_read (S : Sectors x.H) (B price : ℝ) (u : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, S.wave n (outerConversionProjection S c B price u) k ≠ 0 →
      conversionEligible c B price k := by
  let O := conversionObservable c B price
  filter_upwards [O.spectral_event S {1} (measurableSet_singleton 1) n u] with k hk hne
  by_contra h
  apply hne
  change S.wave n ((O.spectral S).P {1} u) k = 0
  rw [hk]
  change (if (if conversionEligible c B price k then (1 : ℝ) else 0) ∈ ({1} : Set ℝ)
      then S.wave n u k else 0) = 0
  simp [h]

set_option maxHeartbeats 800000 in
/-- Discharge the conversion guard using the full original projection
and the stage schedule. The remaining readback is that of the particular
closed generator on the indicated energy interval. -/
theorem rareReturn_literal_conversion_soft_kernel (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (W : Canonical.RadialDelay.Windows) :
    ∀ᶠ a : ℝ in Filter.atTop,
    ∀ (G : Spectrum x.H) {I : Set ℝ}, MeasurableSet I →
    ∀ (rows : ℕ → Finset ℕ) (B : ℕ → ℝ) (near T : ℕ → Op x.H)
      (χ χwide : ℕ → ℝ → ℂ),
      (∀ j, 0 ≤ B j ∧ 1 ≤ W.stage (B j)) →
      (∀ j, IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j)) →
      (∀ j e, e < c.mass*(B j/4) → χ j e = 0 ∧ χwide j e = 0) →
      let price (j : ℕ) := (W.stage (B j) : ℝ)^(-(3/4) : ℝ)
      let P (j : ℕ) := outerConversionProjection S c (B j) (price j)
      let R (j : ℕ) : Op x.H := P j * near j * T j * near j * P j
      (∀ n (u : x.H.E), boundedEnergy x (c.mass*a) u → finiteCount x n u →
        let E := x.F.energy
        let w := E.P I u
        Graph G.operator u (E.P I
          (∑ j ∈ rows n, (1/2 : ℂ) •
            (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
              E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w)))))) →
      ∀ v, OccupiedSoftColumn c S a v → Graph G.operator v 0 := by
  filter_upwards [rareReturn_conversion_stage_price W] with a hStage
  intro G I hI rows B near T χ χwide hB hχ hW price P R hRead v hv
  refine rareReturn_conversion_soft_kernel S hF G hI rows B price P near T χ χwide
    (fun j => outerConversionProjection_project S _ _) ?_
    (fun j hj => hStage.2 (B j) (hB j).1 hj (hB j).2) hχ hW hRead hv
  intro j u n
  exact (outerConversionProjection_read S (B j) (price j) u n).mono fun _ h hs =>
    (h hs).2.2.2.1

end QG.Scalar.Fields
