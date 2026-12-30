import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingClosedTensorRead
import QG.Scalar.Fields.Occupation.FockSector

/-! Norm identities for the physical position read at one particle degree. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingFixedDegreeRead

open QG.Scalar.Microscopic (visitSectors)
open PressureFillingOccupationLocalization (chart read)
open PressureFillingClosedTensorRead (physicalMemMomentumClosure_allScreened)
open private chartIsometry momentumClosure momentumSector
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private ambientWave ambientWave_rep from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private sectorInner_rep from QG.Boson.Completion

/-- The position read preserves the norm of the actual packed momentum sector
for every Fock vector and every positive chart length. -/
private theorem read_norm_eq_sector {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (v : x.H.E) :
    ‖read x ha n v‖ = ‖momentumSector (visitSectors x) n v‖ := by
  have hv : momentumSector (visitSectors x) n v ∈ momentumClosure ha n :=
    physicalMemMomentumClosure_allScreened x ha n v
  let w : momentumClosure ha n := ⟨momentumSector (visitSectors x) n v, hv⟩
  change ‖chartIsometry ha n ((momentumClosure ha n).orthogonalProjectionOnto (w : _))‖ = ‖(w : _)‖
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, (chartIsometry ha n).norm_map]

/-- When every other particle degree vanishes almost everywhere, the
degree-`n` position read preserves the norm of the original Fock vector. -/
theorem read_norm_eq_of_wave_off {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (v : x.H.E) (hoff : ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) :
    ‖read x ha n v‖ = ‖v‖ := by
  rw [read_norm_eq_sector]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hF := QG.Scalar.Fields.sector_only_pairing (visitSectors x) hoff v
  have hSector :
      sectorInner (x.F.wave n v) (x.F.wave n v) =
        ⟪momentumSector (visitSectors x) n v, momentumSector (visitSectors x) n v⟫_ℂ := by
    rw [← sectorInner_rep]
    exact (sectorInner_congr (ambientWave_rep (x.F.wave n v) (x.F.valid n v).1)
      (ambientWave_rep (x.F.wave n v) (x.F.valid n v).1)).symm
  exact congrArg Complex.re (hF.trans hSector).symm

end QG.Scalar.Binding.PressureFillingFixedDegreeRead
