import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalSpectrum
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalWeyl
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountScale

/-! A uniform finite-order price for installed quadratures and their Weyls. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Boson.Removal Fields Recognition PlanePrice

set_option autoImplicit false

/-- Fixing a maximum order gives a common constant for both the physical
dilates and the ordinary fields of every axis. Only the reference weighted
norm at order `2 * limit + 3` enters the prices. -/
theorem installed_fieldPricesBelow {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (limit : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ (f : ι → Amp),
      (∀ i, Amplitude (f i)) → (∀ i, WeightedLabel (f i)) →
      (∀ i, normAmp (weightAmp (labelWeight (2*limit+3)) (f i)) ≤ M) →
      FieldPricesBelow (physicalSpectrum x S) (fun i => w.Φ (dilate L (f i))) limit
        (C * (1 + Real.log L)^(2*limit+7) * M) ∧
      FieldPricesBelow (S.jointEnergy c.hbar 1) (fun i => w.freeΦ (f i)) limit (C * M) := by
  let E := S.jointEnergy c.hbar 1
  have hE := S.jointScale c.quantum zero_le_one
  choose P hP hPhysical using fun t => physical_field_price A S B t
  choose Q hQ hOrdinary using fun t => ordinary_linear_graph_on_scale S c.quantum hE t
  let C := 1 + ∑ t ∈ Finset.range limit, (P t + Q t)
  have hC : 1 ≤ C := le_add_of_nonneg_right <|
    Finset.sum_nonneg fun t _ => add_nonneg (zero_le_one.trans (hP t)) (hQ t).le
  have hCover (t : ℕ) (ht : t < limit) : P t ≤ C ∧ Q t ≤ C := by
    have hSingle := Finset.single_le_sum (f := fun t => P t + Q t)
      (fun t (_ : t ∈ Finset.range limit) => add_nonneg (zero_le_one.trans (hP t)) (hQ t).le)
      (Finset.mem_range.mpr ht)
    dsimp only [C]
    constructor <;> linarith only [hSingle, hP t, (hQ t).le]
  refine ⟨C, hC, ?_⟩
  intro ι L M hL hM f hf hW hMnorm
  let Λ := 1 + Real.log L
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hC0 := zero_le_one.trans hC
  constructor
  · intro t ht i v b hv
    have hD : Amplitude (dilate L (f i)) := dilate_valid (zero_lt_one.trans_le hL) (hf i)
    have hIn := (physicalSpectrum_graphBound_iff x S (t+1 : ℕ) v b).mp hv
    obtain ⟨y, hy, hOut⟩ := hPhysical t hL (hf i) (hW i) (generators_spec A S B hD).1 hIn
    refine ⟨x.J y, ?_, (physicalSpectrum_graphBound_iff x S t _ _).mpr ?_⟩
    · change Graph ((w.Φ (dilate L (f i))).mult freq) v (x.J y)
      simpa only [x.J.apply_symm_apply] using
        (field_graph x A S B hx w hD freqMeas (x.J.symm v) y).mp hy
    · rw [x.J.symm_apply_apply]
      refine bound_enlarge hOut (mul_le_mul_of_nonneg_right ?_ (bound_nonneg hv))
      have hWeight : normAmp (weightAmp (labelWeight (2*t+3)) (f i)) ≤ M :=
        (weightedLabel_mono (hf i) (hW i) (by omega : 2*t+3 ≤ 2*limit+3)).trans (hMnorm i)
      have hPow : Λ^(2*t+7) ≤ Λ^(2*limit+7) := pow_le_pow_right₀ hΛ (by omega)
      have hPrice : P t * Λ^(2*t+7) ≤ C * Λ^(2*limit+7) :=
        mul_le_mul (hCover t ht).1 hPow (pow_nonneg (zero_le_one.trans hΛ) _) hC0
      exact mul_le_mul hPrice hWeight (Real.sqrt_nonneg _)
        (mul_nonneg hC0 (pow_nonneg (zero_le_one.trans hΛ) _))
  · intro t ht i v b hv
    obtain ⟨z, hz, hb⟩ := hv
    have hStone := field_ordinary x A S B hx w (hf i)
    obtain ⟨T, U, _, _, hU, _, hT, hTU, _⟩ := hOrdinary t (hf i) (hW i (t+1)) hStone
    have hInput : v = graphInverse E 1 (graphInverse E t z) := by
      rw [← graphInverse_add hE.nonnegative, Nat.add_comm 1 t]
      exact (graphInverse_iff hE.nonnegative (t+1) _ _).mp hz
    refine ⟨T (graphInverse E t z), ?_, U z,
      (graphInverse_iff hE.nonnegative t _ _).mpr (hTU z), ?_⟩
    · rw [hInput]
      exact hT _
    · have hWeight : normAmp (weightAmp (labelWeight (t+1)) (f i)) ≤ M :=
        (weightedLabel_mono (hf i) (hW i) (by omega : t+1 ≤ 2*limit+3)).trans (hMnorm i)
      have hPrice : ‖U‖ ≤ C*M :=
        hU.trans (mul_le_mul (hCover t ht).2 hWeight (Real.sqrt_nonneg _) hC0)
      exact (U.le_opNorm z).trans (mul_le_mul hPrice hb (norm_nonneg _) (by positivity))

/-- The field identification transports the physical Weyl price to the
installed joint graph without changing its order or coefficient. -/
theorem physical_W_price {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ {f : Amp}, Amplitude f →
      WeightedLabel f → normAmp (weightAmp (labelWeight (2*m+3)) f) ≤ M →
      let R := (1 + Real.log L)^(2*m+7)*M
      RowPrice (physicalSpectrum x S) m m ((C * R^7)^m)
        (unitaryOp (w.W (dilate L f))) := by
  obtain ⟨C, hC, hPrice⟩ := physical_weyl_price A S B m
  refine ⟨C, hC, ?_⟩
  intro L M hL hM f hf hW hN R v b hv
  have hIn := (physicalSpectrum_graphBound_iff x S m v b).mp hv
  have hD := dilate_valid (zero_lt_one.trans_le hL) hf
  change (physicalSpectrum x S).graphBound m (w.W (dilate L f) v) _
  apply (physicalSpectrum_graphBound_iff x S m _ _).mpr
  rw [show w.W (dilate L f) v = x.J (A.W S B (dilate L f) (x.J.symm v)) from
    by simpa only [x.J.apply_symm_apply] using field_action x A S B hx w hD (x.J.symm v),
    x.J.symm_apply_apply]
  exact hPrice hL hM hf hW hN hIn

end QG.Scalar.Measurements.Laboratory
