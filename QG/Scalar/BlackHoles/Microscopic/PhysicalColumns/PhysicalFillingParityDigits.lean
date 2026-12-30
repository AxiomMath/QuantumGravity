import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingParityRank
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLevelFilling

/-! The stationary level uses its original digit selector on the compressed shell. -/

noncomputable section

open Filter QG.Scalar.Binding
open QG.ScalarModel (Constants Realized Dits)
open QG.ScalarModel.BH.IdleLaw (Mesh mass dimension)

namespace QG.Scalar.Microscopic.PhysicalFillingParityRank

open PhysicalStationaryLevelFilling (Level)

variable {c : Constants} {x : Realized c}
  {b : QG.ScalarModel.BH.Radius} {p : QG.ScalarModel.BH.Body.Calibration b}
  {τ rate count ext : ℝ} {bound : ℕ → ℝ}

namespace Compression

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {i : ℕ} {d : Mesh s}
  {L : Level (x := x) p (mass s i) τ rate count ext bound (dimension d i)}
  (C : Compression L.input.shell) {rate' : ℝ}
  (hm : 0 < mass s i) (hMesh : d.rate ≤ rate')
  (hRate : rate' * mass s i ^ 2 + Real.log 2 ≤ rate * mass s i ^ 2)
  (hDim : 0 < Module.finrank ℂ L.input.shell.coefficients)
  (hBound : ∀ j, 0 ≤ bound j)

/-- The first `dimension d i` coordinates of the actual stationary level
still fit. Keep its original marker and all of its placement parameters. -/
def toLevel :
    Level (x := x) p (mass s i) τ rate' count ext (fun j => Real.sqrt 2 * bound j)
      (dimension d i) where
  input :=
    { shell := C.toShell hRate hDim hBound
      q := L.input.q
      bands := L.input.bands
      scale_eq := L.input.scale_eq
      marker := L.input.marker
      marker_wave := L.input.marker_wave
      marker_off := L.input.marker_off
      marker_in := L.input.marker_in }
  marker_norm := L.marker_norm
  guard := L.guard
  room := L.room
  separation := L.separation
  rank := PhysicalStationaryFillingRank.fits d (C.toShell hRate hDim hBound) hm hMesh

/-- The existing digit selector, including every coherent sum of its basis
vectors, has the selected eigenphase at the input to the physical marker. -/
theorem level_digits_phase (u : (Dits (dimension d i)).E) :
    let L' := C.toLevel hm hMesh hRate hDim hBound
    x.θ.boundary.symmetry.sign (L'.input.shell.install (L'.coefficients u)) =
      RowSign.eigenvalue C.even • L'.input.shell.install (L'.coefficients u) :=
  C.phase ((C.toLevel hm hMesh hRate hDim hBound).coefficients u)

end Compression

/-- One mass floor suffices for every original mesh with rate at most
`rate'` and every level built from the original attained shells. -/
theorem exists_mesh_mass_floor {rate' : ℝ}
    (hRatePos : 0 < rate) (hGap : rate' < rate) (hBound : ∀ j, 0 ≤ bound j) :
    ∃ M : ℝ, ∀ {s : QG.ScalarModel.BH.IdleLaw.Setting} (d : Mesh s) (i : ℕ),
      M ≤ mass s i → ∀ (hMesh : d.rate ≤ rate'),
      ∀ L : Level (x := x) p (mass s i) τ rate count ext bound (dimension d i),
        ∃ (C : Compression L.input.shell)
          (hm : 0 < mass s i)
          (hRate : rate' * mass s i ^ 2 + Real.log 2 ≤ rate * mass s i ^ 2)
          (hDim : 0 < Module.finrank ℂ L.input.shell.coefficients),
          ∀ u : (Dits (dimension d i)).E,
            let L' := C.toLevel hm hMesh hRate hDim hBound
            x.θ.boundary.symmetry.sign (L'.input.shell.install (L'.coefficients u)) =
              RowSign.eigenvalue C.even • L'.input.shell.install (L'.coefficients u) := by
  have hBudget := eventually_rank_budget (x := x) (p := p) (τ := τ)
    (count := count) (ext := ext) (bound := bound) hRatePos hGap
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hBudget.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨M, fun d i hMass hMesh L => ?_⟩
  obtain ⟨hRankBudget, hm⟩ := hM (mass _ i) hMass
  obtain ⟨hRate, hDim⟩ := hRankBudget L.input.shell
  obtain ⟨C⟩ := exists_compression L.input.shell
  exact ⟨C, hm, hRate, hDim, C.level_digits_phase hm hMesh hRate hDim hBound⟩

end QG.Scalar.Microscopic.PhysicalFillingParityRank
