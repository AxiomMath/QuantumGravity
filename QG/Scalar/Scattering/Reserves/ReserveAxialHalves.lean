import QG.Scalar.Scattering.Reserves.ReserveAxialBandSymmetry
import QG.Scalar.Scattering.Reserves.ReserveLargeAssembly

/-! A partition of the actual large shape fibre into two invariant parts.
Even numbered bands fill the first part and odd bands supply the second. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles

open private middleEnergy endEnergy energyEndpoint leftEndpoint rightEndpoint
  from QG.Scalar.Scattering.Reserves.CellProfile
open private reserveAxialStrict_rotate from QG.Scalar.Scattering.Reserves.ReserveAxialBandSymmetry

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private theorem reserveAxialShell_joint_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Space3)
    {n : ℕ} (q : Shell n) (y : ℝ) :
    shellAt (R ∘ q) (massAt ϑ y) (momentumAt ϑ (R P) y) =
      R ∘ shellAt q (massAt ϑ y) (momentumAt ϑ P y) := by
  have hinv : invariantMass (momentumAt ϑ (R P) y) =
      invariantMass (momentumAt ϑ P y) := by simp [invariantMass, minkowski, momentumAt]
  funext i
  simp [shellAt, boostTo, nullVec, Function.comp_apply, momentumAt,
    real_inner_smul_right, R.inner_map_map, show invariantMass (√(‖P‖ ^ 2 + massAt ϑ y ^ 2), R P) =
      invariantMass (√(‖P‖ ^ 2 + massAt ϑ y ^ 2), P) from by
        simpa only [momentumAt, R.norm_map] using hinv]

private theorem reserveAxialLargeOpen_joint_rotate (C : Blocks M) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (P : Space3) (q : Shell (m+4)) :
    (R P, R ∘ q) ∈ reserveLargeOpen (c := c) C ϑ j m ↔ (P,q) ∈ reserveLargeOpen (c := c) C ϑ j m := by
  have hend : (largeProfile c M ϑ j m).left (R P) = (largeProfile c M ϑ j m).left P ∧
      (largeProfile c M ϑ j m).right (R P) = (largeProfile c M ϑ j m).right P := by
    change leftEndpoint c M ϑ j (R P) = leftEndpoint c M ϑ j P ∧
      rightEndpoint c M ϑ j (fun _ => Real.exp (-(m : ℝ)^2)) (fun _ => 1) (R P) =
        rightEndpoint c M ϑ j (fun _ => Real.exp (-(m : ℝ)^2)) (fun _ => 1) P
    simp only [rightEndpoint, energyEndpoint, endEnergy, leftEndpoint, middleEnergy, energyLogMass,
      R.norm_map, and_self]
  have he : eligible c M j (R P) ↔ eligible c M j P := by
    unfold eligible
    rw [R.norm_map]
    exact and_congr_left fun _ => not_congr ⟨fun h => R.injective (h.trans R.map_zero.symm),
      fun h => h ▸ R.map_zero⟩
  simp only [reserveLargeOpen, mem_ofPred_eq, he, hend.1, hend.2,
    reserveAxialShell_joint_rotate, reserveAxialStrict_rotate]

theorem reserveAxialBand_joint_rotate (C : Blocks M) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (P : Space3) (q : Shell (m+4)) (D : Set ℝ) :
    R ∘ q ∈ reserveAxialBand (c := c) C ϑ j m (R P) D ↔
      q ∈ reserveAxialBand (c := c) C ϑ j m P D := by
  simp only [reserveAxialBand, mem_inter_iff, mem_preimage, mem_ofPred_eq,
    reserveAxialLargeOpen_joint_rotate, Function.comp_apply, R.norm_map, R.inner_map_map]

/-- Joint dependence on momentum is needed when passing from one rest
fibre to the Hilbert direct integral. -/
theorem isOpen_reserveAxialBand_joint (C : Blocks M) {D : Set ℝ} (hD : IsOpen D) :
    IsOpen {z : Space3 × Shell (m+4) | z.2 ∈ reserveAxialBand (c := c) C ϑ j m z.1 D} := by
  let T (i : Fin (m+4)) := {z : Space3 × Shell (m+4) | |⟪z.1, z.2 i⟫_ℝ| < ‖z.1‖ * ‖z.2 i‖}
  let L (i : Fin (m+4)) := {z : Space3 × Shell (m+4) | ‖z.2 i‖ ∈ D} ∩
    ⋂ k : Fin (m+4), ⋂ _ : k ≠ i, {z : Space3 × Shell (m+4) | ‖z.2 k‖ < ‖z.2 i‖}
  have hT (i : Fin (m+4)) : IsOpen (T i) := by
    unfold T
    exact isOpen_lt ((continuous_fst.inner ((continuous_apply i).comp continuous_snd)).abs)
      (continuous_fst.norm.mul ((continuous_apply i).comp continuous_snd).norm)
  have hL (i : Fin (m+4)) : IsOpen (L i) := by
    apply (hD.preimage ((continuous_apply i).comp continuous_snd).norm).inter
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply k).comp continuous_snd).norm ((continuous_apply i).comp continuous_snd).norm
  convert (isOpen_reserveLargeOpen (c := c) (ϑ := ϑ) (j := j) (m := m) C).inter
    ((isOpen_iInter_of_finite hT).inter (isOpen_iUnion hL)) using 1
  ext ⟨P,q⟩
  simp only [reserveAxialBand, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion, T, L]

private def reserveEvenBands (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (P : Space3) :
    Set (Shell (m+4)) :=
  ⋃ l : ℕ, reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval (2*l))

/-- The first half takes the even bands; the second takes the complement
inside the original reserve, including the odd bands. -/
def reserveHalfShapes (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool) (P : Space3) :
    Set (Shell (m+4)) :=
  if right then reserveLargeShapes (c := c) C ϑ j m P \ reserveEvenBands (c := c) C ϑ j m P
  else unitShapes (m+4) ∩ reserveEvenBands (c := c) C ϑ j m P

theorem reserveHalfShapes_partition (C : Blocks M) (P : Space3) :
    Disjoint (reserveHalfShapes (c := c) C ϑ j m false P)
      (reserveHalfShapes (c := c) C ϑ j m true P) ∧
    reserveHalfShapes (c := c) C ϑ j m false P ∪ reserveHalfShapes (c := c) C ϑ j m true P =
      reserveLargeShapes (c := c) C ϑ j m P := by
  have hsub : unitShapes (m+4) ∩ reserveEvenBands (c := c) C ϑ j m P ⊆
      reserveLargeShapes (c := c) C ϑ j m P := by
    rintro q ⟨hunit, hmem⟩
    obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
    exact ⟨hunit, hl.1⟩
  constructor
  · exact Set.disjoint_left.mpr fun _ h₀ h₁ => h₁.2 h₀.2
  · apply Subset.antisymm (union_subset hsub sdiff_subset)
    intro q hq
    by_cases hq' : q ∈ reserveEvenBands (c := c) C ϑ j m P
    · exact Or.inl ⟨hq.1, hq'⟩
    · exact Or.inr ⟨hq, hq'⟩

theorem reserveHalfShapes_joint_rotate (C : Blocks M) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (right : Bool) (P : Space3) (q : Shell (m+4)) :
    R ∘ q ∈ reserveHalfShapes (c := c) C ϑ j m right (R P) ↔
      q ∈ reserveHalfShapes (c := c) C ϑ j m right P := by
  cases right <;> simp [reserveHalfShapes, reserveEvenBands, reserveAxialBand_joint_rotate,
    reserveAxialUnit_rotate, reserveLargeShapes, reserveAxialLargeOpen_joint_rotate]

theorem reserveHalfShapes_mate (C : Blocks M) (right : Bool) (P : Space3) (q : Shell (m+4)) :
    -q ∈ reserveHalfShapes (c := c) C ϑ j m right (-P) ↔
      q ∈ reserveHalfShapes (c := c) C ϑ j m right P := by
  let R : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
  exact reserveHalfShapes_joint_rotate C R right P q

theorem reserveHalfShapes_contains (C : Blocks M) {P : Space3} (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (l : ℕ) :
    unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P
      (reserveAxialInterval (2*l + if right then 1 else 0)) ⊆ reserveHalfShapes (c := c) C ϑ j m right P := by
  intro q hq
  cases right
  · exact ⟨hq.1, mem_iUnion.mpr ⟨l, hq.2⟩⟩
  · have hseq := reserveAxialBand_sequence (c := c) (ϑ := ϑ) (m := m) C hP hfloor
    refine ⟨⟨hq.1, hq.2.1⟩, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hseq.2.1 (show 2*l+1 ≠ 2*k by omega)) hq.2 hk

end QG.Scalar.Scattering
