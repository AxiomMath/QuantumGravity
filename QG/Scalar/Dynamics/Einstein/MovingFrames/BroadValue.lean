import QG.Scalar.Fields.Reconstruction.ReadingTransfer

/-! The ordered response value from the marked phase errors at a common scaled vector. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private macroUnitary macroUnitary_op cis_product from QG.Scalar.Fields.Reconstruction.ReadingTransfer

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Forward-run phase errors on the common scaled input control the ordered response. -/
theorem response_broad_value (w : Field x) (s : TestsAtMarks) (L b : ℝ)
    (v : x.H.E) (p : History × Label → ℝ) {E : ℝ}
    (h : ∀ a ∈ s,
      let u := run w L (scaled b a.1) (x.F.scaling L v)
      ‖w.W (responseProbe L (amplitude c.hbar a.2)) u - cis (p a) • u‖ ≤ E * ‖v‖) :
    ‖quantumResponse w s L b v - cis ((s.map p).sum) • v‖ ≤ (s.length : ℝ) * E * ‖v‖ := by
  let D := x.F.scaling L
  let u := D v
  let U (a : History × Label) := macroUnitary w L (scaled b a.1) (amplitude c.hbar a.2)
  have hLetter (a : History × Label) (ha : a ∈ s) :
      ‖U a u - cis (p a) • u‖ ≤ E * ‖v‖ := by
    let R := run w L (scaled b a.1)
    have hReturn : U a u - cis (p a) • u =
        R.symm (w.W (responseProbe L (amplitude c.hbar a.2)) (R u) - cis (p a) • R u) := by
      rw [map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
      rfl
    rw [hReturn, LinearIsometryEquiv.norm_map]
    exact h a ha
  have hWord := ordered_phase_error s U p u
  rw [cis_product] at hWord
  have hSum : (s.map fun a => ‖U a u - cis (p a) • u‖).sum ≤
      (s.length : ℝ) * E * ‖v‖ := calc
    _ ≤ (s.map fun _ => E * ‖v‖).sum := List.sum_le_sum hLetter
    _ = _ := by simp [List.sum_replicate, nsmul_eq_mul, mul_assoc]
  have hOp : (s.map (unitaryOp ∘ U)).prod =
      (s.map fun a => macroscopic w L (scaled b a.1) (amplitude c.hbar a.2)).prod := by
    simp only [Function.comp_def, U, macroUnitary_op]
  have hPull : quantumResponse w s L b v - cis ((s.map p).sum) • v =
      D.symm ((s.map (unitaryOp ∘ U)).prod u - cis ((s.map p).sum) • u) := by
    rw [hOp, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hPull, LinearIsometryEquiv.norm_map]
  exact hWord.trans hSum

/-- Physical generator RMS bounds on the reached vectors give the same response estimate. -/
theorem response_broad_value_of_rms (w : Field x) (s : TestsAtMarks) {L : ℝ}
    (hL : 0 < L) (b : ℝ) (v : x.H.E) (p : History × Label → ℝ) {E : ℝ}
    (h : ∀ a ∈ s,
      rms (w.Φ (responseProbe L (amplitude c.hbar a.2)))
        (run w L (scaled b a.1) (x.F.scaling L v)) (p a) (E * ‖v‖)) :
    ‖quantumResponse w s L b v - cis ((s.map p).sum) • v‖ ≤ (s.length : ℝ) * E * ‖v‖ := by
  apply response_broad_value w s L b v p
  intro a ha
  let u := run w L (scaled b a.1) (x.F.scaling L v)
  let f := responseProbe L (amplitude c.hbar a.2)
  change ‖w.W f u - cis (p a) • u‖ ≤ E * ‖v‖
  obtain ⟨z, hz, hError⟩ := h a ha
  have hf : Amplitude f := line_valid (dilate_valid hL (amplitude_valid c.quantum a.2)) _
  have hPhase := (w.physical f hf).1 1 u
  simp only [one_smul] at hPhase
  change w.W f u = (w.Φ f).bounded (wave 1) u at hPhase
  rw [hPhase]
  exact (spectral_phase_error _ hz (p a)).trans hError.le

end QG.Scalar.Fields
