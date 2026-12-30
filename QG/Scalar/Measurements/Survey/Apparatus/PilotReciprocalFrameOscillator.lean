import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrameGram
import QG.Scalar.Measurements.Survey.Apparatus.StationFrame
import QG.Scalar.Laboratory.Controls.LabTerminalRead

/-! The physical endpoint oscillator for the corrected real tensor list. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Approximation Boson Boson.Labels Canonical Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 900000

private def gramFrameQ (c : Constants) (K : ℝ) (t : TT) : Label :=
  (Real.sqrt (c.hbar / K) • ((t, 0) : Slice), 0)

private def gramFrameP (c : Constants) (K : ℝ) (t : TT) : Label :=
  (0, Real.sqrt (c.hbar * K) • ((t, 0) : Slice))

private theorem grazingFrame_shift {ι : Type} [DecidableEq ι] (c : Constants) {K : ℝ} (hK : 0 < K)
    (T : ι → TT) (hT : ∀ i j, flat (T i, 0) (T j, 0) = if i = j then 1 else 0) :
    Shift (fun i => amplitude c.hbar (gramFrameQ c K (T i)))
      (fun i => amplitude c.hbar (gramFrameP c K (T i))) := by
  have hroot : Real.sqrt (c.hbar / K) * Real.sqrt (c.hbar * K) = c.hbar := by
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le hK.le), show c.hbar / K * (c.hbar * K) = c.hbar ^ 2 by
      field_simp [hK.ne'], Real.sqrt_sq c.quantum.le]
  have hscale (u v : Slice) (a b : ℝ) : flat (a • u) (b • v) = a * b * flat u v := by
    rw [flat_eq_inner, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← flat_eq_inner, mul_assoc]
  refine ⟨fun i => ⟨amplitude_valid c.quantum _, amplitude_valid c.quantum _⟩, ?_⟩
  intro i j
  have hqq : sigma (gramFrameQ c K (T i)) (gramFrameQ c K (T j)) = 0 := by
    simp [sigma, gramFrameQ]
  have hpp : sigma (gramFrameP c K (T i)) (gramFrameP c K (T j)) = 0 := by
    simp [sigma, gramFrameP]
  have hqp : sigma (gramFrameQ c K (T i)) (gramFrameP c K (T j)) =
      c.hbar * flat (T i, 0) (T j, 0) := by
    simp only [sigma, gramFrameP, gramFrameQ, flat_zero, sub_zero, hscale, hroot]
  rw [amplitude_sigma c.quantum] at hqq hpp hqp
  have hpos : 2 * c.hbar ≠ 0 := mul_ne_zero two_ne_zero c.quantum.ne'
  refine ⟨(mul_eq_zero.mp hqq).resolve_left hpos, (mul_eq_zero.mp hpp).resolve_left hpos, ?_⟩
  rw [mul_comm 2 c.hbar, mul_assoc] at hqp
  refine (mul_left_cancel₀ c.quantum.ne' hqp).trans ?_
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    exact (hT i j).trans (ite_eq_left hij)
  · rw [ite_eq_right hij]
    exact (hT i j).trans (ite_eq_right hij)

private theorem grazingFrame_shift_dilate {ι : Type} {q p : ι → Amp} (h : Shift q p)
    {L : ℝ} (hL : 0 < L) :
    Shift (fun i => dilate L (q i)) (fun i => dilate L (p i)) := by
  refine ⟨fun i => ⟨dilate_valid hL (h.1 i).1, dilate_valid hL (h.1 i).2⟩, fun i j => ?_⟩
  simp only [dilate_pair hL]
  exact h.2 i j

/-- The chosen flat-normalized tensors determine the exact dilated physical
quadratures. The number cut uses the same oscillator columns. -/
theorem grazingOscillator_of_gram {c : Constants} {x : Realized c} {w : Field x}
    (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
    (boundary : x.θ.boundary = shear.boundary sector white)
    {n : ℕ} (T : Fin n → TT) (ortho : ∀ i j, flat (T i, 0) (T j, 0) = if i = j then 1 else 0)
    {L K : ℝ} (hL : 0 < L) (hK : 0 < K) (cap : ℝ) :
    ∃ (F : OscFrame w (Fin n)) (cut : Op x.H),
      (∀ j, F.q j = dilate L (Real.sqrt (c.hbar / K) • amplitude c.hbar (((T j, 0), 0) : Label)) ∧
        F.p j = dilate L (Real.sqrt (c.hbar * K) • amplitude c.hbar ((0, (T j, 0)) : Label))) ∧
      (∀ a v, cut (F.V a v) = if (∑ j, (a j : ℝ)) ≤ cap then F.V a v else 0) := by
  have hShift := grazingFrame_shift_dilate (grazingFrame_shift c hK T ortho) hL
  obtain ⟨F, hq, hp⟩ := Fields.oscillatorFrame shear sector white boundary w hShift
  obtain ⟨cut, hcut⟩ := labOccupationCheck_exists F {a | (∑ j, (a j : ℝ)) ≤ cap}
  refine ⟨F, cut, fun j => ⟨?_, ?_⟩, hcut⟩
  · rw [congrFun hq j, ← amplitude_smul_label]
    simp only [gramFrameQ, Prod.smul_mk, smul_zero]
  · rw [congrFun hp j, ← amplitude_smul_label]
    simp only [gramFrameP, Prod.smul_mk, smul_zero]

end QG.Scalar.Laboratory.NativePilotAdmission
