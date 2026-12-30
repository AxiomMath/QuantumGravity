import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellSymmetric
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellPerm

/-! A single smooth normalized hard family for all moving cells, mates,
digits and quotient indices. The family is fixed before the derivative
order or the physical fibre is chosen. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ContDiff Topology

namespace QG.Scalar.Binding.HardCellFamily

open MovingHardQuotient HardCellGrid HardCellBump HardCellSymmetric HardCellWeight
open private profile_range from QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellSymmetric

variable (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) (F : Bands (m + 2))

/-- The common compact carrier and the absolute and normalized estimates
on the very same family of weights. -/
structure Packing where
  weights : CellWeights c hn F
  K : Set (Shell (m + 2))
  compact : IsCompact K
  subset : K ⊆ F.sets 0
  smooth : ∀ q, ContDiff ℝ ∞ (weights.weight q)
  zero_off : ∀ q z, z ∈ normalizedShapeSpace (m + 2) → z ∉ K → weights.weight q =ᶠ[𝓝 z] 0
  scale : ℝ
  positive : 0 < scale
  mass : ∃ A > (0 : ℝ), ∀ q, A * (scale * width q)^7 ≤ weights.squareMass q
  jets : ∀ l : ℕ, ∃ C ≥ (0 : ℝ), ∀ q, ∀ r ≤ l,
    Integrable (fun z => ‖iteratedFDeriv ℝ r (weights.weight q) z‖ ^ 2) (reference c hn) ∧
    (∫ z, ‖iteratedFDeriv ℝ r (weights.weight q) z‖ ^ 2 ∂reference c hn) / weights.squareMass q ≤
      C * (scale * width q)⁻¹ ^ (2 * r)
  pointwise : ∀ l : ℕ, ∃ C ≥ (0 : ℝ), ∀ q, ∀ r ≤ l, ∀ z ∈ normalizedShapeSpace (m + 2),
    ‖iteratedFDeriv ℝ r (weights.weight q) z‖ ≤ C * (scale * width q)⁻¹ ^ r

private theorem normalized_bound {u w A C M : ℝ} {r : ℕ}
    (hw : 0 < w) (hA : 0 < A) (hC : 0 ≤ C) (hm : A * w ^ 7 ≤ M)
    (hu : u ≤ C * w ^ 7 * w⁻¹ ^ (2 * r)) :
    u / M ≤ C / A * w⁻¹ ^ (2 * r) := by
  have hM := (mul_pos hA (pow_pos hw 7)).trans_le hm
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ C * w ^ 7 * w⁻¹ ^ (2 * r) := hu
    _ = C / A * w⁻¹ ^ (2 * r) * (A * w ^ 7) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

private theorem nonempty : Nonempty (Packing c hn F) := by
  have h7 : 7 ≤ m + 1 := by rcases hn with h | h <;> omega
  let e := Fin.castLEEmb h7
  obtain ⟨y, K, δ, hy, _, hK, hδ, hChart⟩ :=
    PressureHardLengthCoordinates.hard_lengths_neighborhood hn F 0
  obtain ⟨χ,G,ε,A,hχ,hRange,hRot,_,hG,hGF,hSort,hZero,hε,hA,hMass⟩ :=
    exists_band_bump_squareMass c hn F e (hK hy)
  have hChart' (t : Fin (m + 2) → ℝ)
      (ht : dist t (fun j => ‖y j‖) < min δ ε) (hs : (∑ j, t j) = 1) :
      ∃ z ∈ F.sets 0, ∀ j, ‖z j‖ = t j := by
    obtain ⟨z,hz,heq⟩ := hChart t (lt_min_iff.mp ht).1 hs
    exact ⟨z,hK hz,heq⟩
  obtain ⟨a,Y,ha,ha₁,haε,hY,hsep⟩ :=
    HardCellCentres.centres F e (hK hy) (lt_min hδ hε) hChart'
  let w := fun q => a * width q
  let φ := fun q => profile χ e (Y q) (w q)
  have hw (q) : 0 < w q := mul_pos ha (width_pos q)
  have hwa (q) : w q ≤ a := mul_le_of_le_one_right ha.le (width_le_one q)
  have hφ (q) : ContDiff ℝ ∞ (φ q) := smooth hχ e (Y q) (w q)
  have hφZero (q) := zero_off hZero e (Y q) (w q)
  have hLow (q) : A * w q ^ 7 ≤ ∫ z, φ q z ^ 2 ∂reference c hn := by
    have hNear := (lt_min_iff.mp (hY q).2).2.le
    exact (hMass _ (hY q).1 hNear (hw q)
      ((hwa q).trans (le_min_iff.mp haε).2)).trans (square_mass c hn hχ hRange e (Y q) (w q))
  let W : CellWeights c hn F := {
    weight := φ
    bound := Fintype.card (Equiv.Perm (Fin (m + 2)))
    weight_bound := fun q z => (profile_range hRange e (Y q) (w q) z).2
    weight_measurable := fun q => (hφ q).continuous.measurable
    weight_invariant := fun q => invariant hRot e (Y q) (w q)
    weight_supported := fun q z hz h => HardCellSymmetric.subset hGF
      (by by_contra ho; exact h (hφZero q z hz ho).eq_of_nhds)
    weight_disjoint := fun {q q'} hne =>
      HardCellSymmetric.disjoint hGF hSort hZero (hw q) (hw q') (hsep q q' hne)
    squareMass_pos := fun q => (mul_pos hA (pow_pos (hw q) _)).trans_le (hLow q)
  }
  refine ⟨⟨W,carrier G,HardCellSymmetric.compact hG,HardCellSymmetric.subset hGF,
    hφ,hφZero,a,ha,⟨A,hA,hLow⟩,?_,?_⟩⟩
  · intro l
    obtain ⟨C,hC,hB⟩ :=
      HardCellPerm.perm_sum_bump_integrated_derivative_bound c hn F e hχ hG hGF hZero l
    refine ⟨C/A, div_nonneg hC hA.le, ?_⟩
    intro q r hr
    obtain ⟨hi,hu⟩ := hB (Y q) (hY q).1 (hw q) ((hwa q).trans ha₁) r hr
    exact ⟨hi,normalized_bound (hw q) hA hC (hLow q) hu⟩
  · intro l
    obtain ⟨C,hC,hB⟩ := HardCellPerm.perm_sum_bump_derivative_bound hχ e l
    exact ⟨C,hC,fun q => hB (Y q) (hw q) ((hwa q).trans ha₁)⟩

/-- Fixed once for both orientations and all the quotient indices. -/
def packed : Packing c hn F := Classical.choice (nonempty c hn F)

end QG.Scalar.Binding.HardCellFamily
