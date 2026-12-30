import QG.Scalar.Laboratory.Controls.LabFrameColumnComparison
import QG.Scalar.Laboratory.Controls.LabPositionPacket
import QG.Scalar.Fields.Operators.OrientedSource

/-! Read the incident product from the actual initial signed comparison.
The contraction loss is controlled by the two state normalizations. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private QG.Scalar.Laboratory.frame_inner_toLp QG.Scalar.Laboratory.toLp_norm_sq from QG.Scalar.Laboratory.Controls.LabFrameColumnComparison
open private Fields.realized_wait_zero from QG.Scalar.Fields.Operators.OrientedSource

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j q : ℕ}

def initialLoss (j q : ℕ) : ℝ :=
  2 * ((j : ℝ) ^ (-2 * (q : ℤ)) + (physicalS j) ^ (-4 : ℤ))

theorem incident_columns {w : Field x} {ι : Type} {A : OscFrame w ι}
    {ε t : ℝ} (U : Canonical.Timing.StockBand A j ε) {ρ τ : State x.H}
    (ht : -physicalS j ≤ t) (h : Canonical.Timing.before U q t ρ τ) :
    ∃ b : ℕ → x.H.E,
      (∀ i, highColumn U.labels (fun X => packet U.E j X • τ.vec i) (b i)) ∧
      (∑' i, ENNReal.ofReal (‖x.J.symm (ρ.vec i) - b i‖^2)) ≤
        ENNReal.ofReal (initialLoss j q) := by
  obtain ⟨b, hb, _, hL, hC⟩ := h (-physicalS j) ⟨le_rfl, ht⟩
  refine ⟨b, ?_, ?_⟩
  · intro i
    rw [show (fun X => packet U.E j X • τ.vec i) =
        Canonical.Timing.lowColumn U τ (-physicalS j) i by
      funext X
      simp [Canonical.Timing.lowColumn, Canonical.Timing.lowWait]]
    exact hb i
  have hR : (∑' i, ENNReal.ofReal (‖x.J.symm (ρ.vec i) - U.P (b i)‖^2)) ≤
      ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) := by
    simpa [bareColumn, Fields.realized_wait_zero, cis, QG.Scalar.Laboratory.labPriceSq_zero] using hC 0 (Nat.zero_le q)
  let R (i) := x.J.symm (ρ.vec i) - U.P (b i)
  let G (i) := U.P (b i) - b i
  calc
    _ ≤ ∑' i, 2 * (ENNReal.ofReal (‖R i‖^2) + ENNReal.ofReal (‖G i‖^2)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      rw [show x.J.symm (ρ.vec i) - b i = R i + G i by dsimp [R, G]; abel]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖R i‖ - ‖G i‖)])
    _ ≤ 2 * (ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) +
        ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ))) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      exact mul_le_mul' le_rfl (add_le_add hR hL)
    _ = _ := by
      unfold initialLoss physicalS
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat]

private theorem product_norm (E : Envelopes) (v : x.H.E)
    (hm : MemLp (fun X => packet E j X • v) 2 volume) :
    ‖hm.toLp _‖^2 = ‖v‖^2 := by
  have h := QG.Scalar.Laboratory.frame_inner_toLp hm hm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, h]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    norm_smul, mul_pow, integral_complex_ofReal, Complex.ofReal_re, integral_mul_const,
    QG.Scalar.Laboratory.LabTriangle.PositionPacket.normalized, one_mul]

private theorem column_loss {D : Labels x j} {E : Envelopes} (hj : 2 ≤ j)
    {v u b : x.H.E} (h : highColumn D (fun X => packet E j X • u) b)
    {η : ℝ} (hη : 0 < η) :
    (∫⁻ X, ENNReal.ofReal (‖D.atFrame v X - packet E j X • u‖^2)) +
      ENNReal.ofReal (‖v‖^2) ≤ ENNReal.ofReal (‖u‖^2) +
        ENNReal.ofReal η * ENNReal.ofReal (‖v‖^2) +
        ENNReal.ofReal η⁻¹ * ENNReal.ofReal (‖v - b‖^2) := by
  have hf := (QG.Scalar.Laboratory.labels_atFrame_l2_le D v hj).1
  let g := fun X => packet E j X • u
  change (∫⁻ X, ENNReal.ofReal (‖(D.atFrame v - g) X‖^2)) + _ ≤ _
  rw [← QG.Scalar.Laboratory.toLp_norm_sq (hf.sub h.1), MemLp.toLp_sub hf h.1, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hV := pow_le_pow_left₀ (norm_nonneg _) (QG.Scalar.Laboratory.labels_atFrame_toLp_norm_le D v hj hf) 2
  have hN : 2 * ‖v‖ * ‖v - b‖ ≤ η * ‖v‖^2 + η⁻¹ * ‖v - b‖^2 := by
    apply (mul_le_mul_iff_right₀ hη).mp
    rw [mul_add, ← mul_assoc η η⁻¹, mul_inv_cancel₀ hη.ne']
    nlinarith only [sq_nonneg (η * ‖v‖ - ‖v - b‖)]
  have hInner := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (v - b))
  rw [inner_sub_right, Complex.sub_re, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hInner
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, QG.Scalar.Laboratory.frame_inner_toLp, ← h.2, product_norm]
  nlinarith only [hN, hInner, hV]

theorem state_square_sum {H : Hilbert} (σ : State H) :
    (∑' i, ENNReal.ofReal (‖σ.vec i‖^2)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) σ.trace_one.summable,
    σ.trace_one.tsum_eq, ENNReal.ofReal_one]

theorem demodulated_of_incident {D : Labels x j} {E : Envelopes} (hj : 2 ≤ j)
    {ρ τ : State x.H} {b : ℕ → x.H.E}
    (hb : ∀ i, highColumn D (fun X => packet E j X • τ.vec i) (b i))
    {η ε : ℝ} (hη : 0 < η)
    (he : (∑' i, ENNReal.ofReal (‖x.J.symm (ρ.vec i) - b i‖^2)) ≤ ENNReal.ofReal (η^2))
    (hε : 2 * η ≤ ε^2) : demodulated D E ρ τ ε := by
  have ha := ENNReal.tsum_le_tsum fun i => column_loss hj (v := x.J.symm (ρ.vec i)) (hb i) hη
  simp only [LinearIsometryEquiv.norm_map, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    state_square_sum, mul_one] at ha
  unfold demodulated
  apply (ENNReal.add_le_add_iff_right (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp
  refine ha.trans ((add_le_add le_rfl (mul_le_mul' le_rfl he)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ η⁻¹), pow_two, inv_mul_cancel_left₀ hη.ne',
    add_assoc, ← ENNReal.ofReal_add hη.le hη.le, add_comm (1:ℝ≥0∞)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (by rwa [← two_mul])) le_rfl

/-- Demodulation is already forced by the initial costThrough and
the exact packet normalization, including the projection miss. -/
theorem demodulated_of_before {w : Field x} {ι : Type} {A : OscFrame w ι}
    {ε t : ℝ} (U : Canonical.Timing.StockBand A j ε) {ρ τ : State x.H} (hj : 2 ≤ j)
    (ht : -physicalS j ≤ t) (h : Canonical.Timing.before U q t ρ τ)
    (hε : 2 * Real.sqrt (initialLoss j q) ≤ ε^2) : demodulated U.labels U.E ρ τ ε := by
  obtain ⟨b, hb, he⟩ := incident_columns U ht h
  have hpos : 0 < initialLoss j q := by
    have hJ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    unfold initialLoss physicalS
    positivity
  exact demodulated_of_incident hj hb (Real.sqrt_pos.mpr hpos)
    (by rw [Real.sq_sqrt hpos.le]; exact he) hε

end QG.Scalar.Measurements.Laboratory
