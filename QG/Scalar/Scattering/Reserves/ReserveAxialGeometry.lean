import QG.Scalar.Scattering.Reserves.ReserveAxialSeed

/-! Axial invariance of the large-count shape patch on the physical
occupation chart, and an explicit range of largest-leg radii. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles

open private largeStrict largeGeometry_strict largeTotalEnergy largeLegEnergy from QG.Scalar.Scattering.Reserves.ReserveLargePatch

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private theorem reserve_axial_shellAt {n : ℕ} (q : Shell n)
    (P : Space3) (R : Space3 ≃ₗᵢ[ℝ] Space3) (hR : R P = P) (y : ℝ) :
    shellAt (R ∘ q) (massAt ϑ y) (momentumAt ϑ P y) =
      R ∘ shellAt q (massAt ϑ y) (momentumAt ϑ P y) := by
  funext i
  let Q := momentumAt ϑ P y
  let a := massAt ϑ y
  have hi : ⟪P, a • R (q i)⟫_ℝ = ⟪P, a • q i⟫_ℝ := by
    rw [← R.map_smul]
    calc
      ⟪P, R (a • q i)⟫_ℝ = ⟪R P, R (a • q i)⟫_ℝ := by rw [hR]
      _ = _ := R.inner_map_map _ _
  change (boostTo Q (a • nullVec (R (q i)))).2 = R (boostTo Q (a • nullVec (q i))).2
  unfold boostTo
  change a • R (q i) +
      ((a * ‖R (q i)‖ + ⟪P, a • R (q i)⟫_ℝ / (Q.1 + invariantMass Q)) /
        invariantMass Q) • P =
    R (a • q i + ((a * ‖q i‖ + ⟪P, a • q i⟫_ℝ / (Q.1 + invariantMass Q)) /
        invariantMass Q) • P)
  simp only [R.norm_map, hi, map_add, map_smul, hR]

private theorem reserve_axial_strict (C : Blocks M) (q : Shell (m+4))
    (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    largeStrict c C j m (R ∘ q) ↔ largeStrict c C j m q := by
  have hE : largeTotalEnergy c (R ∘ q) = largeTotalEnergy c q := by
    simp only [largeTotalEnergy, total, Prod.fst_sum, nullVec, Function.comp_apply, R.norm_map]
  have hleg (i : Fin (m+4)) : largeLegEnergy c i (R ∘ q) = largeLegEnergy c i q := by
    simp only [largeLegEnergy, Function.comp_apply, R.norm_map]
  simp only [largeStrict, hE, hleg]

private theorem reserve_axial_unit {n : ℕ} (q : Shell n)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    R ∘ q ∈ unitShapes n ↔ q ∈ unitShapes n := by
  have htotal : total (R ∘ q) = ((total q).1, R (total q).2) := by
    apply Prod.ext
    · simp only [total, Prod.fst_sum, nullVec, Function.comp_apply, R.norm_map]
    · simp only [total, Prod.snd_sum, nullVec, Function.comp_apply, map_sum]
  have hz (v : Space3) : R v = 0 ↔ v = 0 :=
    ⟨fun h => R.injective (h.trans R.map_zero.symm), fun h => h.symm ▸ R.map_zero⟩
  simp only [unitShapes, mem_ofPred_eq, htotal, Prod.ext_iff, Function.comp_apply, ne_eq, hz]

theorem reserveLargeShapes_axial (C : Blocks M) (P : Space3) (q : Shell (m+4))
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (hR : R P = P) :
    R ∘ q ∈ reserveLargeShapes (c := c) C ϑ j m P ↔
      q ∈ reserveLargeShapes (c := c) C ϑ j m P := by
  simp only [reserveLargeShapes, reserveLargeOpen, mem_inter_iff, mem_preimage, mem_ofPred_eq,
    reserve_axial_unit, reserve_axial_shellAt q P R hR, reserve_axial_strict]

/-- In the actual large-count patch each radius in the indicated interval
is attained uniquely as the norm of a transverse rest leg. -/
theorem reserveLargeShapes_axial_seed (C : Blocks M) {P : Space3}
    (hP : eligible c M j P) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    {t : ℝ} (ht : t ∈ Ioo (29/100 : ℝ) (31/100)) :
    ∃ q ∈ reserveLargeShapes (c := c) C ϑ j m P,
      (∀ i, ⟪P, q i⟫_ℝ = 0) ∧ ∃ i, ‖q i‖ = t ∧ ∀ k ≠ i, ‖q k‖ < t := by
  obtain ⟨q,hq,htrans,hmax,I,hI,hsmall,hsum,hbig⟩ := reserve_axial_seed_lengths C j m P ht
  refine ⟨q, ⟨hq,hP,?_⟩, htrans,hmax⟩
  intro y hy
  have hE := ((largeProfile c M ϑ j m).interior P hP).2 hy
  change physicalEnergy c ϑ P y ∈ Ioo (M.edge j) (M.edge (j+1)) at hE
  apply largeGeometry_strict C
    (reserve_transverse_geometry c C ϑ j m q P y hq.2 htrans ⟨hE.1.le,hE.2⟩ I hI hfloor hsmall hsum hbig)
  change (total (shellAt q (massAt ϑ y) (momentumAt ϑ P y))).1 / c.mass ∈ _
  rw [total_shellAt_momentumAt ϑ q hq.2]
  · exact hE
  · exact hfloor

end QG.Scalar.Scattering
