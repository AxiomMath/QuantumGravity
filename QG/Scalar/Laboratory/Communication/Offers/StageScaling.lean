import QG.Scalar.Laboratory.Communication.Offers.StageTemplates
import QG.Scalar.Fields.Energy.Contact.RelativeEntryDomain

/-! Exact dilation of the addressed stage quadratures. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Boson.Labels
open QG.ScalarModel.Lab (cell link gridPoint)
open QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Laboratory.StageScaling

open private stationQLabel stationPLabel from QG.Scalar.Measurements.Survey.Apparatus.StationFrame

variable {c : Constants} {n : ℕ} {S : ℝ}
  {hd₀ : 0 < c.length * cell 1 n} {hd : 0 < c.length * cell S n}

private theorem link_scale (S : ℝ) (n : ℕ) : link S n = S * link 1 n := by
  unfold link
  ring

private theorem length_scale (c : Constants) (S : ℝ) (n : ℕ) :
    c.length * cell S n = S * (c.length * cell 1 n) := by
  rw [cell, link_scale, cell]
  ring

private theorem grid_scale (S : ℝ) (i : Fin (n + 1)) :
    gridPoint S n i = S • gridPoint 1 n i := by
  unfold gridPoint
  rw [link_scale, smul_smul, mul_left_comm]

private theorem center_scale (c : Constants) (S : ℝ) (a : StageCenter n) :
    StageLayout.center c S a = S • StageLayout.center c 1 a := by
  cases a with
  | inl i =>
    rw [StageLayout.center, StageLayout.center, grid_scale, smul_comm]
  | inr s =>
    rw [StageLayout.center, StageLayout.center, grid_scale, link_scale, mul_smul, ← smul_add, smul_comm]

private theorem shape_component (hS : 0 < S) (i : StageIndex n) (a : Component) (y : Space3) :
    sliceComponent a (StageTemplates.shapes c S hd i) y =
      S ^ (-3 / 2 : ℝ) * sliceComponent a (StageTemplates.shapes c 1 hd₀ i) (S⁻¹ • y) := by
  obtain ⟨j, rfl⟩ := (stageIndex n).surjective i
  let p := StageLayout.center c 1 (StageTemplates.addressCenter j)
  let d := c.length * cell 1 n
  have hS' := (StageTemplates.shapes_dilated c S hd j).2 y
  have h₁ := (StageTemplates.shapes_dilated c 1 hd₀ j).2 (S⁻¹ • y)
  have hArg : (S * d)⁻¹ • (y - S • p) = d⁻¹ • (S⁻¹ • y - p) := by
    rw [mul_inv_rev, mul_smul, smul_sub, inv_smul_smul₀ hS.ne']
  rw [length_scale, center_scale, Real.mul_rpow hS.le hd₀.le, hArg] at hS'
  rcases a with ⟨i, l⟩ | ⟨⟨⟩⟩
  · change (StageTemplates.shapes c S hd (stageIndex n j)).1.val i l y = S ^ (-3 / 2 : ℝ) * (StageTemplates.shapes c 1 hd₀ (stageIndex n j)).1.val i l (S⁻¹ • y)
    rw [hS'.2 i l, h₁.2 i l, mul_assoc]
  · change (StageTemplates.shapes c S hd (stageIndex n j)).2 y =
      S ^ (-3 / 2 : ℝ) * (StageTemplates.shapes c 1 hd₀ (stageIndex n j)).2 (S⁻¹ • y)
    rw [hS'.1, h₁.1, mul_assoc]

private theorem slice_ext {z v : Slice} (h : ∀ a y, sliceComponent a z y = sliceComponent a v y) :
    z = v := by
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    exact DFunLike.ext _ _ (h (tt i j))
  · exact DFunLike.ext _ _ (h sc)

private theorem rescaled_amplitude (hS : 0 < S) (z : Label) :
    amplitude c.hbar (S⁻¹ • scoreRescaleLabel (inv_pos.mpr hS) z) =
      dilate S (amplitude c.hbar z) := by
  rw [amplitude_smul_label, Fields.relativeEntry_amplitude_rescale c.quantum hS,
    smul_smul, inv_mul_cancel₀ hS.ne', one_smul]

private theorem q_scale_coeff (hS : 0 < S) (h d : ℝ) :
    Real.sqrt (h / (S * d)) * S ^ (-3 / 2 : ℝ) =
      S⁻¹ * (S⁻¹ * Real.sqrt (h / d)) := by
  rw [show h / (S * d) = S⁻¹ * (h / d) by simp only [div_eq_mul_inv, mul_inv_rev]; ring,
    Real.sqrt_mul (inv_nonneg.mpr hS.le), Real.sqrt_inv, mul_right_comm,
    Real.sqrt_eq_rpow, ← Real.rpow_neg hS.le, ← Real.rpow_add hS,
    show -(1 / 2 : ℝ) + -3 / 2 = -2 by norm_num, Real.rpow_neg hS.le, Real.rpow_two,
    pow_two, mul_inv_rev, mul_assoc]

private theorem p_scale_coeff (hS : 0 < S) (h d : ℝ) :
    -Real.sqrt (h * (S * d)) * S ^ (-3 / 2 : ℝ) =
      S⁻¹ * (-Real.sqrt (h * d)) := by
  rw [mul_left_comm h, Real.sqrt_mul hS.le, neg_mul, mul_right_comm, ← neg_mul]
  rw [Real.sqrt_eq_rpow S, ← Real.rpow_add hS, show (1 / 2 : ℝ) + -3 / 2 = -1 by norm_num,
    Real.rpow_neg_one, neg_mul, mul_neg]

private theorem q_label_scale (hS : 0 < S) (i : StageIndex n) :
    stationQLabel c (c.length * cell S n) (StageTemplates.shapes c S hd i) =
      S⁻¹ • scoreRescaleLabel (inv_pos.mpr hS)
        (stationQLabel c (c.length * cell 1 n) (StageTemplates.shapes c 1 hd₀ i)) := by
  apply Prod.ext
  · apply slice_ext
    intro a y
    let z := stationQLabel c (c.length * cell 1 n) (StageTemplates.shapes c 1 hd₀ i)
    change sliceComponent a (0 : Slice) y = sliceComponent a (S⁻¹ • (scoreRescaleLabel (inv_pos.mpr hS) z).1) y
    rw [map_smul (sliceComponent a)]
    change sliceComponent a (0 : Slice) y = S⁻¹ * sliceComponent a (scoreRescaleLabel (inv_pos.mpr hS) z).1 y
    rw [(scoreRescaleLabel_apply (inv_pos.mpr hS) z a y).1]
    simp [z, stationQLabel]
  · apply slice_ext
    intro a y
    let f := StageTemplates.shapes c 1 hd₀ i
    let d := c.length * cell 1 n
    let z := stationQLabel c d f
    have hz := (scoreRescaleLabel_apply (inv_pos.mpr hS) z a y).2
    change sliceComponent a (Real.sqrt (c.hbar / (c.length * cell S n)) •
      StageTemplates.shapes c S hd i) y =
      sliceComponent a (S⁻¹ • (scoreRescaleLabel (inv_pos.mpr hS) z).2) y
    rw [map_smul, map_smul, smul_apply, smul_apply, hz, length_scale, shape_component hS i a y]
    change Real.sqrt (c.hbar / (S * d)) * (S ^ (-3 / 2 : ℝ) * sliceComponent a f (S⁻¹ • y)) =
      S⁻¹ * (S⁻¹ * sliceComponent a (Real.sqrt (c.hbar / d) • f) (S⁻¹ • y))
    rw [map_smul (sliceComponent a)]
    change Real.sqrt (c.hbar / (S * d)) * (S ^ (-3 / 2 : ℝ) * sliceComponent a f (S⁻¹ • y)) =
      S⁻¹ * (S⁻¹ * (Real.sqrt (c.hbar / d) * sliceComponent a f (S⁻¹ • y)))
    rw [← mul_assoc, q_scale_coeff hS]
    ring

private theorem p_label_scale (hS : 0 < S) (i : StageIndex n) :
    stationPLabel c (c.length * cell S n) (StageTemplates.shapes c S hd i) =
      S⁻¹ • scoreRescaleLabel (inv_pos.mpr hS)
        (stationPLabel c (c.length * cell 1 n) (StageTemplates.shapes c 1 hd₀ i)) := by
  apply Prod.ext
  · apply slice_ext
    intro a y
    let f := StageTemplates.shapes c 1 hd₀ i
    let d := c.length * cell 1 n
    let z := stationPLabel c d f
    have hz := (scoreRescaleLabel_apply (inv_pos.mpr hS) z a y).1
    change sliceComponent a (-Real.sqrt (c.hbar * (c.length * cell S n)) •
      StageTemplates.shapes c S hd i) y =
      sliceComponent a (S⁻¹ • (scoreRescaleLabel (inv_pos.mpr hS) z).1) y
    rw [map_smul, map_smul, smul_apply, smul_apply, hz, length_scale, shape_component hS i a y]
    change -Real.sqrt (c.hbar * (S * d)) * (S ^ (-3 / 2 : ℝ) * sliceComponent a f (S⁻¹ • y)) =
      S⁻¹ * sliceComponent a (-Real.sqrt (c.hbar * d) • f) (S⁻¹ • y)
    rw [map_smul (sliceComponent a)]
    change -Real.sqrt (c.hbar * (S * d)) * (S ^ (-3 / 2 : ℝ) * sliceComponent a f (S⁻¹ • y)) =
      S⁻¹ * (-Real.sqrt (c.hbar * d) * sliceComponent a f (S⁻¹ • y))
    rw [← mul_assoc, p_scale_coeff hS, mul_assoc]
  · apply slice_ext
    intro a y
    let z := stationPLabel c (c.length * cell 1 n) (StageTemplates.shapes c 1 hd₀ i)
    change sliceComponent a (0 : Slice) y = sliceComponent a (S⁻¹ • (scoreRescaleLabel (inv_pos.mpr hS) z).2) y
    rw [map_smul (sliceComponent a)]
    change sliceComponent a (0 : Slice) y = S⁻¹ * sliceComponent a (scoreRescaleLabel (inv_pos.mpr hS) z).2 y
    rw [(scoreRescaleLabel_apply (inv_pos.mpr hS) z a y).2]
    simp [z, stationPLabel]

variable {x : Realized c} {w w₀ : Field x} {A : OscFrame w (StageIndex n)}
  {A₀ : OscFrame w₀ (StageIndex n)}

private theorem q_amplitude {d : ℝ} {f : StageIndex n → Slice} (hA : StationAxes A d f)
    (i : StageIndex n) : A.q i = amplitude c.hbar (stationQLabel c d (f i)) := by
  rw [(hA.2.2 i).1, ← amplitude_smul_label]
  simp [stationQLabel]

private theorem p_amplitude {d : ℝ} {f : StageIndex n → Slice} (hA : StationAxes A d f)
    (i : StageIndex n) : A.p i = amplitude c.hbar (stationPLabel c d (f i)) := by
  rw [(hA.2.2 i).2, ← amplitude_smul_label]
  simp [stationPLabel]

/-- At a positive stage scale the same addresses have literal dilations of
both quadratures of the unit-scale physical axes. -/
theorem axes_dilate (hS : 0 < S)
    (h₀ : StationAxes A₀ (c.length * cell 1 n) (StageTemplates.shapes c 1 hd₀))
    (hA : StationAxes A (c.length * cell S n) (StageTemplates.shapes c S hd)) :
    A.q = dilate S ∘ A₀.q ∧ A.p = dilate S ∘ A₀.p := by
  constructor
  · funext i
    rw [Function.comp_apply, q_amplitude hA, q_amplitude h₀, q_label_scale hS, rescaled_amplitude hS]
  · funext i
    rw [Function.comp_apply, p_amplitude hA, p_amplitude h₀, p_label_scale hS, rescaled_amplitude hS]

end QG.Scalar.Measurements.Laboratory.StageScaling
