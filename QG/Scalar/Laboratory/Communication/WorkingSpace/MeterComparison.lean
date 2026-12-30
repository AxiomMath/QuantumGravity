import QG.Scalar.Laboratory.Communication.Offers.MatchedRows
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterOrders
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterTransfer
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifferenceRules

/-! Uniform order-k comparison of the forward and adjoint opening rows
at the same date, using a first-order comparison of the meter lines. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open QG.Scalar.Laboratory (labOpeningAngle labOpeningAngleSin labOpeningAngleCos)
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

private theorem openingSymbol_bound_adjoint {H : Hilbert} (M : Spectral H Values)
    (n : ℕ) (L : ℝ) (tag : ℤ) (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hOne : ∀ a, |f a| ≤ 1) :
    let F : Values → ℂ := fun y => (f (labOpeningAngle n L tag t y) : ℂ)
    ‖M.bounded F‖ ≤ 1 ∧ (M.bounded F).adjoint = M.bounded F := by
  intro F
  have hF := labOpeningAngle_trig_boundedBorel n L tag t f hf hOne
  refine ⟨boundedNorm M hF zero_le_one (fun y => ?_), ?_⟩
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hOne (labOpeningAngle n L tag t y)
  · rw [boundedAdj M hF]
    congr 1
    funext y
    simp only [F, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

private theorem meterWriter_accept_adjoint {H : Hilbert} (T : MeterWriter H)
    (n : ℕ) (L : ℝ) (t : ℝ) :
    (T.accept n L t).adjoint =
      T.meter.bounded (labOpeningAngleSin n L T.tag t) * T.write.toContinuousLinearMap.adjoint := by
  rw [MeterWriter.accept, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  have hSin : (T.meter.bounded (labOpeningAngleSin n L T.tag t)).adjoint =
      T.meter.bounded (labOpeningAngleSin n L T.tag t) :=
    (openingSymbol_bound_adjoint T.meter n L T.tag t Real.sin Real.continuous_sin Real.abs_sin_le_one).2
  rw [hSin]

private theorem meterWriter_reject_adjoint {H : Hilbert} (T : MeterWriter H)
    (n : ℕ) (L : ℝ) (t : ℝ) :
    (T.reject n L t).adjoint = T.reject n L t :=
  (openingSymbol_bound_adjoint T.meter n L T.tag t Real.cos Real.continuous_cos Real.abs_cos_le_one).2

private theorem rowDifference_mul_through {H : Hilbert} {E : Spectrum H} {U : Unitary H H}
    {k m : ℕ} {B δ ζ : ℝ} {R₁ R₂ Q₁ Q₂ : Op H}
    (hR₁ : ‖R₁‖ ≤ 1) (hQ₂ : RowPrice E k m B Q₂)
    (h₁ : RowDifference E U m δ R₁ Q₁) (h₂ : RowDifference E U k ζ R₂ Q₂) :
    RowDifference E U k (ζ + δ * B) (R₁ * R₂) (Q₁ * Q₂) := by
  intro v b hv
  change ‖R₁ (R₂ (U v)) - U (Q₁ (Q₂ v))‖ ≤ _
  have hSplit : R₁ (R₂ (U v)) - U (Q₁ (Q₂ v)) =
      R₁ (R₂ (U v) - U (Q₂ v)) + (R₁ (U (Q₂ v)) - U (Q₁ (Q₂ v))) := by
    rw [map_sub]
    abel
  rw [hSplit, add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h₁ (hQ₂ hv)))
  exact (R₁.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hR₁ (norm_nonneg _)).trans
    (by simpa only [one_mul] using h₂ hv))

set_option maxHeartbeats 800000 in
/-- Uniform matched-row differences at input order `k`. The forward
acceptance uses the right meter price at order `k`. Its adjoint uses
the right writer price from order `k` to order one. -/
theorem MeterWriter.matchedRows_uniform_rowDifference (n d : ℕ) (hn : 0 < n) :
    ∃ G : ℝ, 1 ≤ G ∧
      ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative → ∀ (U : Unitary H H) {k : ℕ}, 1 ≤ k →
      ∀ {B C δ ζ : ℝ}, 1 ≤ B → 1 ≤ C → 0 ≤ δ → 0 ≤ ζ →
      ∀ (T' T : MeterWriter H), T'.tag = T.tag →
      ∀ (P Q : Fin 10 → Spectrum H),
      (∀ i s, MeasurableSet s → T'.meter.P {y | y i ∈ s} = (P i).P s) →
      (∀ i s, MeasurableSet s → T.meter.P {y | y i ∈ s} = (Q i).P s) →
      ∀ (V W : Fin 10 → ℝ → Unitary H H), (∀ i, Stone (P i) (V i)) → (∀ i, Stone (Q i) (W i)) →
      (∀ i a, RowPrice E k k (C * (1 + |a|) ^ d) (unitaryOp (W i a))) →
      (∀ i a, RowPrice E 1 1 (C * (1 + |a|) ^ d) (unitaryOp (W i a))) →
      (∀ i a, RowDifference E U 1 (δ * (1 + |a|) ^ d) (unitaryOp (V i a)) (unitaryOp (W i a))) →
      RowDifference E U k ζ T'.write.toContinuousLinearMap T.write.toContinuousLinearMap →
      RowDifference E U k ζ T'.write.toContinuousLinearMap.adjoint T.write.toContinuousLinearMap.adjoint →
      RowPrice E k 1 B T.write.toContinuousLinearMap.adjoint →
      ∀ (L : ℝ) {R' R : Op H}, MatchedRows T' T n L R' R →
        RowDifference E U k (G * C ^ 10 * (B * δ + ζ)) R' R ∧
        RowDifference E U k (G * C ^ 10 * (B * δ + ζ)) R'.adjoint R.adjoint := by
  obtain ⟨GD, hGD, hDiff⟩ := labOpeningAngle_uniform_rowDifference n d hn
  obtain ⟨GI, hGI, GO, _, hPrice⟩ := MeterWriter.rows_uniform_rowPrice n d d hn
  let G := max GD (max GI GO)
  have hG : 1 ≤ G := hGD.trans (le_max_left _ _)
  refine ⟨G, hG, ?_⟩
  intro H E hE U k hk B C δ ζ hB hC hδ hζ T' T hTag P Q hAxes' hAxes V W hStone' hStone
    hLineK hLineOne hLineDiff hWrite hWriteAdj hPriceAdj L R' R hMatched
  let A := G * C ^ 10
  have hC10 : 0 ≤ C ^ 10 := pow_nonneg (zero_le_one.trans hC) _
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hC)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hδB : δ ≤ B * δ := le_mul_of_one_le_left hδ hB
  have hForwardConst : 1 * (A * δ) + ζ * A ≤ A * (B * δ + ζ) := by
    rw [one_mul, mul_add, mul_comm ζ A]
    exact add_le_add (mul_le_mul_of_nonneg_left hδB hA0) le_rfl
  have hAdjointConst : ζ + (A * δ) * B ≤ A * (B * δ + ζ) := by
    rw [mul_add, add_comm ζ, mul_assoc A δ B, mul_comm δ B]
    exact add_le_add le_rfl (le_mul_of_one_le_left hζ hA)
  have hRejectConst : A * δ ≤ A * (B * δ + ζ) :=
    mul_le_mul_of_nonneg_left (hδB.trans (le_add_of_nonneg_right hζ)) hA0
  have hDiffConst : GD * C ^ 10 * δ ≤ A * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hC10) hδ
  have hMeterDiff (t : ℝ) :=
    hDiff E U 1 C δ hC hδ T'.meter T.meter P Q hAxes' hAxes V W hStone' hStone
      hLineOne hLineDiff L T.tag t
  rcases hMatched with ⟨rfl, rfl⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hZero : RowDifference E U k (A * (B * δ + ζ)) (0 : Op H) 0 := by
      intro v b hv
      have hNonneg := mul_nonneg (mul_nonneg hA0 (add_nonneg (mul_nonneg (zero_le_one.trans hB) hδ) hζ))
        (PlanePrice.bound_nonneg hv)
      simpa only [zero_apply, map_zero, sub_zero, norm_zero] using hNonneg
    exact ⟨hZero, by simpa only [← ContinuousLinearMap.star_eq_adjoint, star_zero] using hZero⟩
  · let T₀ : MeterWriter H := ⟨T.meter, T.tag, (LinearIsometryEquiv.refl ℂ H.E).toLinearIsometry⟩
    have hT₀ : T₀.write.toContinuousLinearMap = 1 := ContinuousLinearMap.ext fun _ => rfl
    have hOne : RowPrice E k k 1 T₀.write.toContinuousLinearMap := by
      rw [hT₀]
      exact RowPrice.one hE le_rfl le_rfl
    have hOneAdj : RowPrice E k k 1 T₀.write.toContinuousLinearMap.adjoint := by
      simpa only [hT₀, ← ContinuousLinearMap.star_eq_adjoint, star_one] using hOne
    have hMem : T₀.accept n L t ∈ T₀.rows n L := Or.inr (Or.inl ⟨t, ht, rfl⟩)
    have hSinPrice := (hPrice E hE (m := k) (k := k) le_rfl le_rfl hC hC T₀ Q hAxes W hStone
      hLineK hLineK hOne hOneAdj L _ hMem).1
    have hPriceConst : 1 * max (GI * C ^ 10) (GO * C ^ 10) ≤ A := by
      rw [one_mul]
      exact max_le (mul_le_mul_of_nonneg_right ((le_max_left GI GO).trans (le_max_right GD _)) hC10)
        (mul_le_mul_of_nonneg_right ((le_max_right GI GO).trans (le_max_right GD _)) hC10)
    have hSinPriceK : RowPrice E k k A (T.meter.bounded (labOpeningAngleSin n L T.tag t)) := by
      have h := hSinPrice.mono_const hPriceConst
      change RowPrice E k k A (T₀.write.toContinuousLinearMap *
        T.meter.bounded (labOpeningAngleSin n L T.tag t)) at h
      rwa [hT₀, one_mul] at h
    have hSinDiff₁ := (hMeterDiff t).1.mono_const hDiffConst
    have hSinDiffK : RowDifference E U k (A * δ)
        (T'.meter.bounded (labOpeningAngleSin n L T.tag t))
        (T.meter.bounded (labOpeningAngleSin n L T.tag t)) := by
      intro v b hv
      exact hSinDiff₁ (PlanePrice.bound_lower hE hk hv)
    have hNormSin : ‖T'.meter.bounded (labOpeningAngleSin n L T.tag t)‖ ≤ 1 :=
      (openingSymbol_bound_adjoint T'.meter n L T.tag t
        Real.sin Real.continuous_sin Real.abs_sin_le_one).1
    constructor
    · simp only [MeterWriter.accept, hTag]
      exact (RowDifference.mul T'.write.norm_toContinuousLinearMap_le
        hSinPriceK hWrite hSinDiffK).mono_const hForwardConst
    · simp only [meterWriter_accept_adjoint, hTag]
      exact (rowDifference_mul_through hNormSin hPriceAdj hSinDiff₁ hWriteAdj).mono_const hAdjointConst
  · have hCosDiff := (hMeterDiff t).2.mono_const hDiffConst
    have hReject : RowDifference E U k (A * (B * δ + ζ)) (T'.reject n L t) (T.reject n L t) := by
      simp only [MeterWriter.reject, hTag]
      intro v b hv
      exact (hCosDiff.mono_const hRejectConst) (PlanePrice.bound_lower hE hk hv)
    exact ⟨hReject, by simpa only [meterWriter_reject_adjoint] using hReject⟩

end QG.Scalar.Measurements.Laboratory
