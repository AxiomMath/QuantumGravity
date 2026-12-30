import QG.Scalar.Dynamics.Einstein.Opening.OpeningProfileDirection

/-! The diagonal part of the actual broad symbol costs two further
orders of the incident label. Both profile derivatives are retained. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Scattering Fields Radiation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N : ℕ}

private theorem opening_diagonal_norm (c : Constants) (m : ℕ) {L : ℝ} (hL : 0 < L)
    (χ ψ : ℝ → ℝ) (q z α : ℝ) (hχ : |χ q| ≤ 1) (hψ : |ψ z| ≤ 1)
    {X V : Amp} (hX : Amplitude (weightAmp (labelWeight m) X))
    (hV : Amplitude (weightAmp (labelWeight m) V)) :
    let D := broadProfileDirection χ ψ q z X V
    let b := -(L*(2*(χ q * ψ z)*α*1))/c.hbar
    let price (v : Amp) := normAmp (weightAmp (labelWeight m) v)
    price (b • D) ≤ (2*L/c.hbar) *
      (|α| * |deriv ψ z| * price V + |α| * |deriv χ q| * price X) := by
  intro D b price
  have hb : |b| ≤ (2*L/c.hbar) * |α| := by
    unfold b
    rw [abs_div,abs_neg,abs_of_pos c.quantum,abs_mul,abs_of_pos hL,mul_one,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul]
    have hPair := (mul_le_of_le_one_left (abs_nonneg _) hχ).trans hψ
    calc
      _ ≤ L*(2*1*|α|)/c.hbar := by gcongr; exact c.quantum.le
      _ = _ := by ring
  have hV₀ : 0 ≤ price V := Real.sqrt_nonneg _
  have hX₀ : 0 ≤ price X := Real.sqrt_nonneg _
  have hD : Amplitude (weightAmp (labelWeight m) D) ∧
      price D ≤ |deriv ψ z| * price V + |deriv χ q| * price X := by
    unfold price D broadProfileDirection
    rw [weighted_amp_add,weightAmp_real_smul,weightAmp_real_smul]
    have hLeft := line_valid hV (χ q * deriv ψ z)
    have hRight := line_valid hX (deriv χ q * ψ z)
    refine ⟨amplitude_add hLeft hRight,(normAmp_add_bound hLeft hRight).trans ?_⟩
    rw [normAmp_real_smul _ hV, normAmp_real_smul _ hX,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hχ) hV₀)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hψ) hX₀)
  have hScale : price (b • D) = |b| * price D := by
    unfold price
    rw [weightAmp_real_smul,normAmp_real_smul _ hD.1]
  rw [hScale]
  exact (mul_le_mul hb hD.2 (Real.sqrt_nonneg _) (by positivity [c.quantum])).trans_eq (by ring)

theorem opening_diagonal_price (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (m : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (j i : ℕ),
      c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt (r j))⁻¹ →
      ∀ {f : Amp} (hf : Amplitude f), (∀ p, Amplitude (weightAmp (labelWeight p) f)) →
        normAmp f ≤ 1 →
        let g := broadNearDirection C w δ a j hL hf i
        let u := openingNearForce C w δ a j hL hf i
        normAmp (weightAmp (labelWeight m) (g-u)) ≤
          L * (K * openingGain w 124 L f i) * normAmp (weightAmp (labelWeight (m+2)) f) := by
  obtain ⟨D,hD,price⟩ := opening_scalar_price C w hδ ha
  refine ⟨(2/c.hbar)*D*(c.length^2+1),by positivity [c.quantum],?_⟩
  intro L hL j i hB f hf hw hn g u
  let s := idealColourCutRadius w i
  let J := w.J i
  let χ := newtonColourLogFactor δ a J
  let ψ := newtonColourAffineFactor δ J
  let q := newtonProfileCentre c L (r j) (1/s) f
  let z := newtonProfileCentre c L (r j) (J^32/s) f
  let X := Complex.I • weightAmp (newtonChargeWeight c L (r j) (1/s)) f
  let V := Complex.I • weightAmp (newtonChargeWeight c L (r j) (J^32/s)) f
  let α := newtonCubicScalar C w i L f / L^2
  let M := normAmp (weightAmp (labelWeight (m+2)) f)
  let G := openingGain w 124 L f i
  let p (v : Amp) := normAmp (weightAmp (labelWeight m) v)
  have hG : 0 ≤ G := openingGain_nonneg ..
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hχ,hψ⟩ := price hL i hB hf hn
  obtain ⟨hX,hCap,_⟩ := (opening_charge_weights c L (r j) (1/s) hf hw).2 m
  obtain ⟨hV,_,hFreq⟩ := (opening_charge_weights c L (r j) (J^32/s) hf hw).2 m
  have hDiag := opening_diagonal_norm c m hL₀ χ ψ q z α (newtonColourLogFactor_abs_le_one ..)
    (newtonColourAffineFactor_abs_le_one ..) hX hV
  have hTerm : |α| * |deriv χ q| * p X ≤ D*G*M := calc
    _ ≤ |α| * |deriv χ q| * ((L*(1/s))^2 * M) := by
      have hLow := (QG.Scalar.Laboratory.newton_lower_label (Nat.le_add_right m 2) hf (hw (m+2))).2
      exact mul_le_mul_of_nonneg_left
        (hCap.trans (mul_le_mul_of_nonneg_left hLow (sq_nonneg _))) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hχ hM
  have hSecond : |α| * |deriv ψ z| * p V ≤ D*G*(c.length^2*M) :=
    mul_le_mul hψ hFreq (Real.sqrt_nonneg _) (mul_nonneg hD hG)
  have he : g-u = (-(L*(2*(χ q * ψ z)*α*1))/c.hbar) • broadProfileDirection χ ψ q z X V :=
    add_sub_cancel_right _ u
  rw [he]
  refine hDiag.trans ((mul_le_mul_of_nonneg_left (add_le_add hSecond hTerm)
    (by positivity [c.quantum] : 0 ≤ 2*L/c.hbar)).trans_eq ?_)
  change 2*L/c.hbar * (D*G*(c.length^2*M)+D*G*M) =
    L*((2/c.hbar)*D*(c.length^2+1)*G)*M
  ring

end QG.Scalar.Dynamics.Einstein
