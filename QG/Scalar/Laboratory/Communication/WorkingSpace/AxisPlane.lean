import QG.Scalar.Fields.Operators.Ladders

/-! One-plane actions of each supplied canonical pair, with the original
Stone lines and the original Weyl amplitudes. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Approximation Oscillator Fields

private theorem singleAxis_shift {ι : Type} {q p : ι → Amp} (h : Shift q p) (i : ι) :
    Shift (fun _ : Fin 1 => q i) (fun _ : Fin 1 => p i) := by
  refine ⟨fun _ => h.1 i, fun j k => ?_⟩
  have hjk : j = k := Subsingleton.elim _ _
  simpa only [hjk, ite_eq_left rfl] using h.2 i i

/-- Restrict the supplied plane representation to each axis of the
original skew family, keeping both prescribed Stone generators. -/
theorem axisPlane_exists {H : Hilbert} {ι : Type}
    (W : Amp → Unitary H H) (Φ : Amp → Spectrum H)
    (hStone : ∀ f, Amplitude f → Stone (Φ f) fun t => W (t • f))
    (hPlane : ∀ {n : ℕ} {q p : Fin n → Amp}, Shift q p →
      ∃ A : PlaneAction H n, ∀ z, A.W z = W (planeAmp q p z))
    {q p : ι → Amp} (h : Shift q p) (B : Resolution 1 0) :
    ∃ A : ι → PlaneAction H (1 + 0),
      (∀ i z, (A i).W z = W (planeAmp (fun _ : Fin 1 => q i) (fun _ : Fin 1 => p i) z)) ∧
      (∀ i, Stone (Φ (q i)) fun t => (A i).W (PlaneAction.point B (t • axisKick B 0))) ∧
      (∀ i, Stone (Φ (p i)) fun t => (A i).W (PlaneAction.point B (t • phaseTurn (axisKick B 0)))) := by
  choose A hA using fun i => hPlane (singleAxis_shift h i)
  refine ⟨A, hA, ?_, ?_⟩
  · intro i
    simp_rw [PlaneAction.point_q_axis, hA, planeAmp_q_axis]
    exact hStone _ (h.1 i).1
  · intro i
    simp_rw [PlaneAction.point_p_axis, hA, planeAmp_p_axis]
    exact hStone _ (h.1 i).2

end QG.Scalar.Measurements.Laboratory
