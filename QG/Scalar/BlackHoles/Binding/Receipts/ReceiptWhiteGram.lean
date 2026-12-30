import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarScalarExterior
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

/-! Exact marked white Gram for receipt trains strictly before their terminal date. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.ReceiptWhiteGram

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson
open QG.Scalar.Evaporation.TerminalPhysicalReflection (reflected_mode_pair)
open QG.Scalar.Evaporation.TerminalRealFrame (reflected reflected_eq rotate_mate whiteRow whiteRow_inner)
open ReceiptWhiteProjection (whiteSpan)
open ReceiptWickModeCosts (quadrature quadrature_valid)
open private whiteVector from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWhiteProjection
open private whiteVector_rep_shift from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarScalarExterior
open private physicalLength_pos from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame

variable {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}

private theorem reflected_dilate {L : ℝ} (hL : 0 < L) (f g : Amp) :
    reflected (dilate L f) (dilate L g) = reflected f g := by
  simp only [reflected_eq]
  have h : signAmp (realMate (dilate L g)) = dilate L (signAmp (realMate g)) := by
    funext k a
    by_cases ha : a = sc <;> simp [signAmp, realMate, dilate, ha, smul_neg]
  rw [h, dilate_pair hL]

private theorem reflected_waveGram (G : BandPackets) (i j : ℕ) :
    waveGram (bandWave G i) (fun r => conj (bandWave G j r)) =
      conj (waveGram (bandWave G 0) (bandWave G (i + j))) := by
  unfold waveGram
  rw [← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  have hzero : cis 0 = 1 := by simp [cis]
  simp only [bandWave, Nat.cast_zero, mul_zero, zero_mul, hzero, one_mul, map_mul,
    Complex.conj_ofReal]
  have hcis (x y : ℝ) : cis (x + y) = cis x * cis y := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hphase : -r * (i : ℝ) * G.sep + -r * (j : ℝ) * G.sep =
      -r * (↑(i + j) : ℝ) * G.sep := by push_cast; ring
  calc
    _ = (conj (cis (-r * (i : ℝ) * G.sep)) * conj (cis (-r * (j : ℝ) * G.sep))) *
        (G.g r : ℂ) ^ 2 := by ring
    _ = _ := by rw [← map_mul, ← hcis, hphase]; ring

private theorem reflected_disjoint_waveGram {G K : BandPackets} (i j : ℕ)
    (h : Disjoint (tsupport G.g) (tsupport K.g)) :
    waveGram (bandWave G i) (fun r => conj (bandWave K j r)) = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun r => ?_
  by_cases hr : r ∈ tsupport G.g
  · have hz := image_eq_zero_of_notMem_tsupport (f := K.g) (disjoint_left.mp h hr)
    simp [bandWave, hz]
  · have hz := image_eq_zero_of_notMem_tsupport (f := G.g) hr
    simp [bandWave, hz]

/-- A catch ending before the terminal time has only positive train
indices, so no reflected time pair has zero total index. -/
theorem address_index_pos (L : Catch s R T a₀ a₁) (hDate : a₁ < T) (i : Fin L.count) :
    0 < (L.address i).2 := by
  by_contra! hh
  have hz : (L.address i).2 = 0 := Nat.eq_zero_of_le_zero hh
  have h := ((L.all (L.address i).1 (L.address i).2).mp (Set.mem_range_self i)).2
  simp only [hz, Nat.cast_zero, zero_mul, zero_div, sub_zero] at h
  exact (not_le_of_gt hDate) h

/-- The reflected packet overlap vanishes exactly for the registered
nonzero time addresses and every harmonic in the catch. -/
theorem packet_reflected_zero (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (hDate : a₁ < T) (i j : Fin L.count) :
    reflected (L.packet c H i) (L.packet c H j) = 0 := by
  simp only [Catch.packet, reflected_dilate (physicalLength_pos c hR), reflected_mode_pair]
  by_cases hTag : s.tags (L.address i).1 = s.tags (L.address j).1
  · rw [ite_eq_left hTag]
    by_cases hBand : (L.address i).1 = (L.address j).1
    · rw [congrArg s.g hBand, reflected_waveGram, bandWave_orthogonal,
        ite_eq_right ((Nat.add_pos_left (address_index_pos L hDate i) _).ne), map_zero, mul_zero]
    · rw [reflected_disjoint_waveGram _ _ (s.apart hBand hTag), mul_zero]
  · rw [ite_eq_right hTag]

private theorem whiteVector_eq_whiteRow (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) :
    whiteVector L c H hR j = (-2 : ℝ) • whiteRow (L.packet c H j.1) (!j.2) := by
  have hn (z : realFrameSpace) : frameRep (-z) =ᵐ[volume] -frameRep z := by
    have hz := congrArg (fun w : realFrameSpace => frameRep w) (neg_one_smul ℝ z)
    exact (EventuallyEq.of_eq hz.symm).trans ((frameRep_real_smul (-1) z).trans
      (EventuallyEq.of_eq (neg_one_smul ℝ (frameRep z))))
  have hWhite : whiteVector L c H hR j = -shift (quadrature L c H j) := by
    apply Subtype.ext
    exact frameRep_ext ((whiteVector_rep_shift L c H hR _).trans (hn _).symm)
  rw [hWhite]
  obtain ⟨i, p⟩ := j
  cases p <;> simp only [whiteRow, quadrature, Bool.not_false, Bool.not_true, ite_true,
    Bool.false_eq_true, ite_false, smul_smul, show (-2 : ℝ) * (1 / 2) = -1 by norm_num,
    neg_one_smul]

/-- The configuration direction includes the signed reflected packet
as well as the marked packet. This is the direction whose covariance
must be compared with the measured occupation. -/
theorem configuration_whiteVector (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) :
    configuration (whiteVector L c H hR j) =ᵐ[volume]
      Complex.I • (quadrature L c H j - signAmp (realMate (quadrature L c H j))) := by
  let f := quadrature L c H j
  have h := (whiteVector_rep_shift L c H hR j).trans (shift_rep (quadrature_valid L c H hR j)).neg
  refine (undo_congr h).trans (EventuallyEq.of_eq ?_)
  change undoScalar (-shiftAmp f) = Complex.I • (f - signAmp (realMate f))
  rw [shiftAmp, neg_smul, neg_neg, undo_smul, rotate_mate, sub_eq_add_neg, sub_eq_add_neg,
    undo_add, undo_rotate, ← neg_one_smul ℂ (rotateScalar (signAmp (realMate f))),
    undo_smul, undo_rotate, neg_one_smul]

/-- The unnormalized literal white axes are orthogonal, with squared
norm two on every row. -/
theorem whiteVector_inner (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (hDate : a₁ < T) (i j : Fin L.count × Bool) :
    ⟪whiteVector L c H hR i, whiteVector L c H hR j⟫_ℝ = if i = j then 2 else 0 := by
  let x := whiteRow (L.packet c H i.1) (!i.2)
  let y := whiteRow (L.packet c H j.1) (!j.2)
  rw [whiteVector_eq_whiteRow, whiteVector_eq_whiteRow]
  change ⟪(-2 : ℝ) • x, (-2 : ℝ) • y⟫_ℝ = _
  have hs : ⟪(-2 : ℝ) • x, (-2 : ℝ) • y⟫_ℝ = (-2) * ((-2) * ⟪x,y⟫_ℝ) :=
    (real_inner_smul_left x ((-2 : ℝ) • y) (-2)).trans
      (congrArg (fun t : ℝ => (-2) * t) (real_inner_smul_right x y (-2)))
  rw [hs]
  dsimp only [x, y]
  rw [whiteRow_inner (ReceiptFrame.packet_valid L c H hR i.1) (ReceiptFrame.packet_valid L c H hR j.1),
    packet_reflected_zero L c H hR hDate, ReceiptFrame.packet_pair L c H hR]
  obtain ⟨i, p⟩ := i
  obtain ⟨j, q⟩ := j
  by_cases h : i = j <;> cases p <;> cases q <;> norm_num [h]

/-- Exact analysis norm on the full registered real white span. -/
theorem whiteFrame_exact (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (hDate : a₁ < T) (u : whiteSpan L c H hR) :
    2 * ‖u‖ ^ 2 = ∑ j : Fin L.count × Bool,
      ⟪whiteVector L c H hR j, (u : realFrameSpace)⟫_ℝ ^ 2 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.property
  let w := whiteVector L c H hR
  have hRead (j : Fin L.count × Bool) : ⟪w j, (u : realFrameSpace)⟫_ℝ = 2 * a j := by
    rw [← ha, inner_sum]
    change (∑ k, ⟪w j, a k • w k⟫_ℝ) = _
    rw [show (fun k => ⟪w j, a k • w k⟫_ℝ) = fun k => a k * ⟪w j, w k⟫_ℝ from
      funext fun k => real_inner_smul_right (w j) (w k) (a k)]
    simp only [w, whiteVector_inner L c H hR hDate, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm (a j)]
  calc
    2 * ‖u‖ ^ 2 = 2 * ⟪∑ j, a j • w j, (u : realFrameSpace)⟫_ℝ := by
      change 2 * ‖(u : realFrameSpace)‖ ^ 2 = 2 * ⟪∑ j, a j • w j, (u : realFrameSpace)⟫_ℝ
      rw [show (∑ j, a j • w j) = (u : realFrameSpace) from ha, real_inner_self_eq_norm_sq]
    _ = _ := by
      rw [sum_inner, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change 2 * ⟪a j • w j, (u : realFrameSpace)⟫_ℝ = ⟪w j, (u : realFrameSpace)⟫_ℝ ^ 2
      calc
        _ = 2 * (a j * ⟪w j, (u : realFrameSpace)⟫_ℝ) :=
          congrArg (fun t : ℝ => 2 * t) (real_inner_smul_left (w j) (u : realFrameSpace) (a j))
        _ = _ := by rw [hRead j]; ring

end QG.Scalar.Binding.ReceiptWhiteGram
