import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceSymmetry
import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceDecay

/-! The independently constructed reference fields for the upper frame comparison. -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialDelay Canonical.CellFrame

variable {c : Constants}

/-- The reference packet and the pair projection fields required by `CellFrame.Data`. -/
structure PhysicalReferenceData (x : Realized c) (M : UpperMesh) (massFloor high : ℝ) where
  reference : Reference x M massFloor high
  Pb : Op x.H
  pairProjection : IsProjection Pb
  pairCount : numberAt x 2 * Pb = Pb
  pairAboveThreshold : upperCut x M.B * Pb = Pb
  pairEquivariant : spatiallyEquivariant x Pb
  pairContains : Pb reference.vec = reference.vec
  pairFibres : ∀ j v, ∀ᵐ P ∂volume, ∀ᵐ q ∂volume, ∀ s,
    x.F.wave 2 (cellProjection x M j (Pb v)) (atSpatial c P q) s =
      referenceSpan c M reference.profile j P (x.F.wave 2 v) q s
  cells : ∀ j, Commute Pb (cellProjection x M j)
  pairDecay : decaysOnFree x Pb

/-- Supply all reference fields from a realized Fock space, an upper mesh and the
strict mass-floor and high-energy margins. -/
def physicalReferenceData (x : Realized c) (M : UpperMesh) {massFloor high : ℝ}
    (hm : M.B < massFloor) (hh : M.B < high) : PhysicalReferenceData x M massFloor high where
  reference := physicalCellReference x M hm hh
  Pb := ReferencePair.Pb (physicalCellReference x M hm hh)
  pairProjection := ReferencePair.Pb_projection _
  pairCount := ReferencePair.Pb_count _
  pairAboveThreshold := ReferencePair.Pb_above _
  pairEquivariant := ReferencePair.Pb_equivariant _
  pairContains := ReferencePair.Pb_contains _
  pairFibres := ReferencePair.Pb_fibres _ (fun _ => physicalCellReference_firstCell x M hm hh)
  cells := ReferencePair.Pb_cells _ (fun _ => physicalCellReference_firstCell x M hm hh)
  pairDecay := ReferencePair.Pb_decay _

/-- The normalized profile has unit norm as an actual physical Fock vector. -/
theorem physicalReference_vec_norm {x : Realized c} {M : UpperMesh} {massFloor high : ℝ}
    (r : Reference x M massFloor high) : ‖r.vec‖ = 1 := by
  have hz (n : ℕ) (hn : n ≠ 2) : x.F.wave n r.vec =ᵐ[volume] 0 :=
    (congrArg (x.F.wave n) (ReferencePair.Pb_contains r)).symm ▸
      ReferencePair.Pb_other r r.vec n hn
  have hi := Fields.sector_only_pairing (ReferencePair.frameSectors x) hz r.vec
  change ⟪r.vec, r.vec⟫_ℂ = sectorInner (x.F.wave 2 r.vec) (x.F.wave 2 r.vec) at hi
  rw [Boson.sectorInner_congr r.wave r.wave] at hi
  have hs : sectorInner (scalarWave r.profile) (scalarWave r.profile) = 1 := by
    calc
      _ = ((∫ k, r.profile k ^ 2 : ℝ) : ℂ) := by
        rw [sectorInner, ← integral_complex_ofReal]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun k => ?_
        change (∑ i, conj (scalarWave r.profile k i) * scalarWave r.profile k i) =
          ((r.profile k ^ 2 : ℝ) : ℂ)
        rw [Finset.sum_eq_single ReferencePair.scalarSpin]
        · simp [scalarWave, pow_two]
        · intro i _ hi
          simp [scalarWave, hi]
        · simp
      _ = 1 := by rw [r.normalized, Complex.ofReal_one]
  have hnorm : ‖r.vec‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) r.vec).symm.trans (hi.trans hs)
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).mp (by simpa using hnorm)

end QG.Scalar.Scattering
