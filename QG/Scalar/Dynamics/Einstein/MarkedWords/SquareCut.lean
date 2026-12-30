import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedCaps

/-! Cutting off clipped square energy preserves ordinary and retained support. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private face_energy_read from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private energyProjection_of_shell from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The clipped square projection preserves the two original prices and costs the square tail of `u`. -/
theorem Clear.square_cut {c : Constants} {R : ShiftRows c} {A B : ℝ} {z : completedHilbert.E}
    (h : R.Clear A z) (hB : ShiftCap c B z) (b : ℝ) (u : completedHilbert.E) :
    ∃ y, R.Clear A y ∧ ShiftCap c B y ∧ SquareCap c b y ∧
      ‖u-y‖ ≤ ‖u-z‖ + ‖(clippedSquareSpectrum completedSectors c.hbar).P (Ioi b) u‖ := by
  let E := clippedSquareSpectrum completedSectors c.hbar
  let P := E.P (Iic b)
  let y := P z
  have hOrig (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, (base c).F.wave n y k σ ≠ 0 →
      (base c).F.wave n z k σ ≠ 0 := by
    filter_upwards [(clippedSquare c.hbar).spectral_event completedSectors (Iic b) measurableSet_Iic n z]
      with k hk σ hy hz
    change (base c).F.wave n y k =
      (if (clippedSquare c.hbar).value n k ≤ b then (base c).F.wave n z k else 0) at hk
    apply hy
    rw [hk]
    split
    · exact hz
    · rfl
  have hKeep {T : ∀ n, Shell n → Spins n → Prop} (ht : Supported (base c) z T) :
      Supported (base c) y T := by
    intro n
    filter_upwards [ht n, hOrig n] with k ht ho σ hσ
    exact ht σ (ho σ hσ)
  refine ⟨y, ⟨hKeep h.1, R.priced_iff_supported.mpr (hKeep (R.priced_iff_supported.mp h.2))⟩,
    ?_, ?_, ?_⟩
  · unfold ShiftCap
    apply energyProjection_of_shell (base c) measurableSet_Iic y
    intro n
    have hRead := face_energy_read (c := c) (measurableSet_Iic (a := B)) z n
    have hFix : (base c).F.energy.P (Iic B) z = z := hB
    rw [hFix] at hRead
    filter_upwards [hRead, hOrig n] with k hr ho σ hσ
    by_contra hb
    exact ho σ hσ ((hr σ).trans (ite_eq_right hb))
  · change (P * P) z = y
    dsimp only [P]
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  · have hSplit := outer_projection_compl E (measurableSet_Iic (a := b)) u
    rw [compl_Iic] at hSplit
    have hSub : u-y = P (u-z) + E.P (Ioi b) u := by
      calc
        _ = (P u + E.P (Ioi b) u) - y := congrArg (fun w => w-y) hSplit.symm
        _ = _ := by rw [map_sub]; dsimp only [y]; abel
    have hContract : ‖P (u-z)‖ ≤ ‖u-z‖ := (fromSpectral E).contract measurableSet_Iic (u-z)
    change ‖u-y‖ ≤ ‖u-z‖ + ‖E.P (Ioi b) u‖
    rw [hSub]
    exact (norm_add_le _ _).trans (add_le_add hContract le_rfl)

end QG.Scalar.Dynamics.Radiation.ShiftRows
