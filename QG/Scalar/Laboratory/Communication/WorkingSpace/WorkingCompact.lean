import QG.Scalar.Laboratory.Communication.Apertures.CompactTests
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingCompression
import QG.Scalar.Laboratory.Controls.LabOccupationGate

/-! A uniform compact-set estimate for the lifted zero-column compression. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition OccupationSeries

set_option autoImplicit false

variable {H : Hilbert} {ι : Type}

/-- Matrix-unit commutator estimates on zero-column vectors give uniform
approximation on compact sets for the whole family at every sufficiently late index. -/
theorem workingSpectator_eventually_uniform_on_compact
    (D : Columns H (ι → ℕ)) (F : ℕ → Set (Op H))
    (hNorm : ∀ j, ∀ Q ∈ F j, ‖Q‖ ≤ 1)
    (hComm : ∀ (b : ι → ℕ) (v : D.rem.E), ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ Q ∈ F j, ‖(Q * matrixUnit D b 0 - matrixUnit D b 0 * Q) (D.V 0 v)‖ ≤ η)
    {K : Set H.E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ Q ∈ F j, ∀ u ∈ K, ‖Q u - workingSpectator D (workingZeroCompression D Q) u‖ ≤ ε := by
  let g (p : (ι → ℕ) × D.rem.E) : H.E := D.V p.1 p.2
  have hDense : Dense (Submodule.span ℂ (range g) : Set H.E) :=
    (totalSpan g).mp (QG.Scalar.Laboratory.labColumnTotal D)
  obtain ⟨I, η, hη, hTests⟩ := exists_compact_generator_tests g hK (fun u _ => hDense u) hε
  have hFinite : ∀ᶠ j in atTop, ∀ p ∈ I, ∀ Q ∈ F j,
      ‖(Q * matrixUnit D p.1 0 - matrixUnit D p.1 0 * Q) (D.V 0 p.2)‖ ≤ η :=
    (eventually_all_finset I).mpr fun p _ => hComm p.1 p.2 η hη
  filter_upwards [hFinite] with j hj
  intro Q hQ
  let W := workingSpectator D (workingZeroCompression D Q)
  have hW : ‖W‖ ≤ 1 :=
    (workingSpectator_norm_le D _).trans ((workingZeroCompression_norm_le D Q).trans (hNorm j Q hQ))
  have hB : ‖Q - W‖ ≤ 2 := by
    simpa only [one_add_one_eq_two] using (norm_sub_le Q W).trans (add_le_add (hNorm j Q hQ) hW)
  exact hTests H (Q - W) ((Q - W).le_of_opNorm_le hB) fun p hp =>
    (workingSpectator_zeroCompression_error D Q p.1 p.2).trans_le (hj p hp Q hQ)

end QG.Scalar.Measurements.Laboratory
