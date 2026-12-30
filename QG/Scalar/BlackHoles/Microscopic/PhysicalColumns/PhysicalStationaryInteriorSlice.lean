import QG.Canonical.BlackHoles.ClockChart

/-! Restrict the full installed interior graph to the original body axes. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalStationaryInteriorSlice

variable {c : Constants} {b : Radius} {s : IdleLaw.Setting} {μ : MeasureTheory.Measure Mat3}
  {x : Realized c} {p : Body.Calibration b} {d : Mesh s}
  {D : PartnerFrame.Data s μ} {τ C : ℝ} {base : ∀ m, Fin (dimension d m) → x.H.E}
  {large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (base m)}

/-- The full graph already controls the canonical fixed slice. The same
position-wave witnesses apply to the zero-extended coefficient vector. -/
theorem bodyInterior (W : PartnerBody.Data x p d D τ C base large)
    {m : ℕ} {aperture shift δ : ℝ} {l : ℕ} (h : W.interior m aperture shift δ l) :
    BodyPlacement.InteriorGraph x (base m) aperture shift δ l := by
  intro X hX a ha
  let a' (j : Fin (dimension d m) × D.Index) : ℂ := if j.2 = W.slice then a j.1 else 0
  have ha' : (∑ j, ‖a' j‖ ^ 2) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [a', apply_ite norm, apply_ite (· ^ (2 : ℕ)), norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using ha
  obtain ⟨z, hz, hTail⟩ := W.interiorCoherent h X hX a' ha'
  have he : (∑ j, a' j • W.axis m j.1 j.2) = ∑ j, a j • base m j := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [a', ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, W.fixedSlice]
  rw [he] at hz
  exact ⟨z, hz, hTail⟩

end QG.Scalar.Microscopic.PhysicalStationaryInteriorSlice
