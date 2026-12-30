import QG.Scalar.Scattering.Reserves.ReserveAxialColumns

/-! Simultaneous momentum and spin permutations leave each axial reserve
column unchanged. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

open private reserveIsLargest reserveAxialUnitSpin reserveAxialColumn_eq
  from QG.Scalar.Scattering.Reserves.ReserveAxialColumns

private theorem reserveAxialUnitShapes_perm {n : ℕ} (q : Shell n) (σ : Equiv.Perm (Fin n)) :
    q ∘ σ ∈ unitShapes n ↔ q ∈ unitShapes n := by
  simp only [unitShapes, mem_ofPred_eq, total_perm]
  exact and_congr_left fun _ => σ.forall_congr (fun _ => Iff.rfl)

private theorem reserveAxialUnitSpin_perm {n : ℕ} (P e f : Space3) (s : ℤ)
    (odd : Bool) (q : Shell n) (i : Fin n) (a : Spins n) (σ : Equiv.Perm (Fin n)) :
    (reserveAxialUnitSpin P e f s odd (q ∘ σ) (σ.symm i)).ofLp (a ∘ σ) =
      (reserveAxialUnitSpin P e f s odd q i).ofLp a := by
  let π : Equiv.Perm (Spins n) :=
    ⟨fun b => b ∘ σ, fun b => b ∘ σ.symm,
      fun b => funext fun k => congrArg b (σ.apply_symm_apply k),
      fun b => funext fun k => congrArg b (σ.symm_apply_apply k)⟩
  have hp (b : Spins n) : π b = b ∘ σ := rfl
  have hn :
      ‖(WithLp.toLp 2 (reserveAxialSpinColumn P (q ∘ σ) odd (σ.symm i)) : ReserveSpinSpace n)‖ =
        ‖(WithLp.toLp 2 (reserveAxialSpinColumn P q odd i) : ReserveSpinSpace n)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← Equiv.sum_comp π]
    simp only [hp, reserveAxialSpinColumn_perm]
  simp only [reserveAxialUnitSpin, Function.comp_apply, σ.apply_symm_apply, hn,
    WithLp.ofLp_smul, Pi.smul_apply, reserveAxialSpinColumn_perm]

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

/-- The chosen largest leg travels with the permutation, including the
scalar on that leg in the odd block. -/
theorem reserveAxialColumn_perm (C : Blocks M) (P e f : Space3) (D : Set ℝ) (s : ℤ)
    (odd : Bool) (q : Shell (m+4)) (a : Spins (m+4)) (σ : Equiv.Perm (Fin (m+4))) :
    let U := reserveAxialBand (c := c) C ϑ j m P D
    (reserveAxialColumn U P e f s odd (q ∘ σ)).ofLp (a ∘ σ) =
      (reserveAxialColumn U P e f s odd q).ofLp a := by
  let U := reserveAxialBand (c := c) C ϑ j m P D
  have hu : q ∘ σ ∈ unitShapes (m+4) ∩ U ↔ q ∈ unitShapes (m+4) ∩ U :=
    and_congr (reserveAxialUnitShapes_perm q σ) (reserveAxialBand_perm C P q D σ)
  by_cases hq : q ∈ unitShapes (m+4) ∩ U
  · obtain ⟨i, _, hi⟩ := hq.2.2.2
    have hi' : reserveIsLargest (q ∘ σ) (σ.symm i) := by
      intro k hk
      have he : σ k ≠ i := fun h => hk (σ.injective (h.trans (σ.apply_symm_apply i).symm))
      simpa only [Function.comp_apply, σ.apply_symm_apply] using hi (σ k) he
    dsimp only
    rw [reserveAxialColumn_eq (hu.2 hq) hi', reserveAxialColumn_eq hq hi]
    exact reserveAxialUnitSpin_perm P e f s odd q i a σ
  · dsimp only
    rw [reserveAxialColumn_zero (mt hu.1 hq), reserveAxialColumn_zero hq]
    rfl

end QG.Scalar.Scattering
