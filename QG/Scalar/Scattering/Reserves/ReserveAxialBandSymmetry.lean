import QG.Scalar.Scattering.Reserves.ReserveAxialBands

/-! The positive-measure shape bands are invariant under permutations and
every spatial rotation fixing the total momentum. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open private largeStrict largeTotalEnergy largeLegEnergy
  from QG.Scalar.Scattering.Reserves.ReserveLargePatch

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private theorem reserveAxialShell_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) {P : Space3}
    (hP : R P = P) {n : ℕ} (q : Shell n) (y : ℝ) :
    shellAt (R ∘ q) (massAt ϑ y) (momentumAt ϑ P y) =
      R ∘ shellAt q (massAt ϑ y) (momentumAt ϑ P y) := by
  have hi (u : Space3) : ⟪P, R u⟫_ℝ = ⟪P, u⟫_ℝ := by
    nth_rw 1 [← hP]
    exact R.inner_map_map _ _
  funext i
  simp [shellAt, boostTo, nullVec, momentumAt, real_inner_smul_right, hi, hP, Function.comp_apply]

private theorem reserveAxialStrict_rotate (C : Blocks M) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (q : Shell (m+4)) : largeStrict c C j m (R ∘ q) ↔ largeStrict c C j m q := by
  have hE : largeTotalEnergy c (R ∘ q) = largeTotalEnergy c q := by
    simp [largeTotalEnergy, total, Prod.fst_sum, nullVec]
  have hL (i : Fin (m+4)) : largeLegEnergy c i (R ∘ q) = largeLegEnergy c i q := by
    simp [largeLegEnergy]
  simp only [largeStrict, hE, hL]

theorem reserveAxialBand_rotate (C : Blocks M) (R : Space3 ≃ₗᵢ[ℝ] Space3) {P : Space3}
    (hP : R P = P) (q : Shell (m+4)) (A : Set ℝ) :
    R ∘ q ∈ reserveAxialBand (c := c) C ϑ j m P A ↔ q ∈ reserveAxialBand (c := c) C ϑ j m P A := by
  have hi (i : Fin (m+4)) : ⟪P, R (q i)⟫_ℝ = ⟪P, q i⟫_ℝ := by
    nth_rw 1 [← hP]
    exact R.inner_map_map _ _
  simp only [reserveAxialBand, mem_inter_iff, mem_preimage, reserveLargeOpen, mem_ofPred_eq,
    Function.comp_apply, reserveAxialShell_rotate R hP, reserveAxialStrict_rotate, hi, R.norm_map]

theorem reserveAxialBand_perm (C : Blocks M) (P : Space3) (q : Shell (m+4)) (A : Set ℝ)
    (σ : Equiv.Perm (Fin (m+4))) :
    q ∘ σ ∈ reserveAxialBand (c := c) C ϑ j m P A ↔ q ∈ reserveAxialBand (c := c) C ϑ j m P A := by
  change ((P, q ∘ σ) ∈ reserveLargeOpen (c := c) C ϑ j m ∧ _) ↔
    ((P, q) ∈ reserveLargeOpen (c := c) C ϑ j m ∧ _)
  rw [reserveLargeOpen_perm]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact σ.forall_congr (fun _ => Iff.rfl)
  · refine σ.exists_congr fun i => and_congr_right fun _ => σ.forall_congr fun k => ?_
    simp only [Function.comp_apply, ne_eq, σ.injective.eq_iff]

theorem reserveAxialUnit_rotate {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (q : Shell n) :
    R ∘ q ∈ unitShapes n ↔ q ∈ unitShapes n := by
  have ht : (total (R ∘ q)).2 = R (total q).2 := by
    simp [total, Prod.snd_sum, nullVec, map_sum]
  have hE : (total (R ∘ q)).1 = (total q).1 := by simp [total, Prod.fst_sum, nullVec]
  have hn (u : Space3) : R u ≠ 0 ↔ u ≠ 0 := by
    exact not_congr ⟨fun h => R.injective (h.trans R.map_zero.symm), fun h => h ▸ R.map_zero⟩
  simp only [unitShapes, mem_ofPred_eq, Function.comp_apply, hn]
  constructor <;> rintro ⟨hn, hu⟩ <;> refine ⟨hn, Prod.ext ?_ ?_⟩
  · exact hE.symm.trans (congrArg Prod.fst hu)
  · exact R.injective (ht.symm.trans ((congrArg Prod.snd hu).trans R.map_zero.symm))
  · exact hE.trans (congrArg Prod.fst hu)
  · rw [ht, congrArg Prod.snd hu]
    exact R.map_zero

end QG.Scalar.Scattering
