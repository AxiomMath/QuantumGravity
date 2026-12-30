import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTT

/-! The physical scalar and TT coordinates can be chosen in separate
blocks. The scalar-readout law then holds even on raw, non-L² inputs. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH.FractionSymbol

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

private theorem pairAmp_zero_outside {u v : Amp}
    (hu : ∀ k (i : Axis × Axis), u k (.inl i) = 0)
    (hv : ∀ k, v k sc = 0) : pairAmp u v = 0 := by
  unfold pairAmp
  have h : (fun k => ∑ a, conj (u k a) * v k a) = (0 : Space3 → ℂ) := by
    funext k
    have hz : v k (.inr ()) = 0 := hv k
    simp [Fintype.sum_sum_type, hu, hz]
  rw [h]
  simp

private theorem pairAmp_zero_inside {u v : Amp} (hu : ∀ k, u k sc = 0)
    (hv : ∀ k (i : Axis × Axis), v k (.inl i) = 0) : pairAmp u v = 0 := by
  unfold pairAmp
  have h : (fun k => ∑ a, conj (u k a) * v k a) = (0 : Space3 → ℂ) := by
    funext k
    have hz : u k (.inr ()) = 0 := hu k
    simp [Fintype.sum_sum_type, hv, hz]
  rw [h]
  simp

private theorem pairAmp_scalar_left {u : Amp}
    (hu : ∀ k (i : Axis × Axis), u k (.inl i) = 0) (z : Amp) :
    pairAmp u z = pairAmp u (scalar z) := by
  unfold pairAmp
  congr 1
  funext k
  simp [Fintype.sum_sum_type, hu, scalar, sc]

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {u : ι → Amp} {v : κ → Amp}

private theorem basis_scalar (C : RadialMeshCoordinates u)
    (hu : ∀ q k (i : Axis × Axis), u q k (.inl i) = 0)
    (j : Fin C.modes.d) (k : Space3) (i : Axis × Axis) :
    C.modes.b j k (.inl i) = 0 := by
  obtain ⟨a, ha⟩ := C.basisCombination j
  simp only [ha, Finset.sum_apply, Pi.smul_apply, hu, smul_zero, Finset.sum_const_zero]

private theorem basis_tensor (C : RadialMeshCoordinates v)
    (hv : ∀ q k, v q k sc = 0) (j : Fin C.modes.d) (k : Space3) :
    C.modes.b j k sc = 0 := by
  obtain ⟨a, ha⟩ := C.basisCombination j
  simp only [ha, Finset.sum_apply, Pi.smul_apply, hv, smul_zero, Finset.sum_const_zero]

/-- Concatenate the scalar and Cartesian TT bases, whose Fourier
Lebesgue pairings vanish across species. -/
def radialMeshSpeciesCoordinates (U : RadialMeshCoordinates u) (V : RadialMeshCoordinates v)
    (hu : ∀ q k (i : Axis × Axis), u q k (.inl i) = 0) (hv : ∀ q k, v q k sc = 0) :
    RadialMeshCoordinates (Sum.elim u v) where
  modes := {
    d := U.modes.d + V.modes.d
    b := fun i => Sum.elim U.modes.b V.modes.b (finSumFinEquiv.symm i)
    valid := fun i => by
      rcases he : finSumFinEquiv.symm i with j | j
      · exact U.modes.valid j
      · exact V.modes.valid j
    ortho := fun i j => by
      have hij : finSumFinEquiv.symm i = finSumFinEquiv.symm j ↔ i = j :=
        finSumFinEquiv.symm.injective.eq_iff
      simp only [← hij]
      rcases hi : finSumFinEquiv.symm i with x | x <;>
        rcases hj : finSumFinEquiv.symm j with y | y
      · simpa using U.modes.ortho x y
      · simpa using pairAmp_zero_outside (basis_scalar U hu x) (basis_tensor V hv y)
      · simpa using pairAmp_zero_inside (basis_tensor V hv x) (basis_scalar U hu y)
      · simpa using V.modes.ortho x y }
  coordinate := fun q i => match q, finSumFinEquiv.symm i with
    | .inl q, .inl i => U.coordinate q i
    | .inr q, .inr i => V.coordinate q i
    | _, _ => 0
  exactMode := by
    rintro (q | q)
    · rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_smul,
        Finset.sum_const_zero, add_zero]
      exact U.exactMode q
    · rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_smul,
        Finset.sum_const_zero, zero_add]
      exact V.exactMode q
  basisCombination := by
    intro j
    rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · obtain ⟨a, ha⟩ := U.basisCombination j₁
      refine ⟨Sum.elim a (fun _ => 0), ?_⟩
      rw [Fintype.sum_sum_type]
      simp [hj, ha]
    · obtain ⟨a, ha⟩ := V.basisCombination j₂
      refine ⟨Sum.elim (fun _ => 0) a, ?_⟩
      rw [Fintype.sum_sum_type]
      simp [hj, ha]
  rankBound := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add U.rankBound V.rankBound

/-- The exact block Gram stage operator has scalar readout depending
only on the scalar input, on the full raw-function domain of Stage. -/
theorem radialMeshSpecies_projectScalar (U : RadialMeshCoordinates u)
    (V : RadialMeshCoordinates v) (hu : ∀ q k (i : Axis × Axis), u q k (.inl i) = 0)
    (hv : ∀ q k, v q k sc = 0) (z : Amp) :
    let C := radialMeshSpeciesCoordinates U V hu hv
    let M := radialMeshGram C.coordinate
    scalar (meshProject C.modes M z) = scalar (meshProject C.modes M (scalar z)) := by
  let C := radialMeshSpeciesCoordinates U V hu hv
  let M := radialMeshGram C.coordinate
  change scalar (meshProject C.modes M z) = scalar (meshProject C.modes M (scalar z))
  have hB (i : Fin U.modes.d ⊕ Fin V.modes.d) :
      C.modes.b (finSumFinEquiv i) = Sum.elim U.modes.b V.modes.b i := by
    simp [C, radialMeshSpeciesCoordinates]
  have hOff (i : Fin U.modes.d) (j : Fin V.modes.d) :
      M (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) = 0 := by
    simp [M, C, radialMeshGram, radialMeshSpeciesCoordinates, Fintype.sum_sum_type]
  have hCoeff (i : Fin U.modes.d) :
      (M.mulVec (fun j => pairAmp (C.modes.b j) z)) (finSumFinEquiv (.inl i)) =
      (M.mulVec (fun j => pairAmp (C.modes.b j) (scalar z))) (finSumFinEquiv (.inl i)) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j
    · rw [hB]
      simp only [Sum.elim_inl, pairAmp_scalar_left (basis_scalar U hu j) z]
    · simp only [hOff, zero_mul]
  funext k a
  rcases a with a | a
  · rfl
  · cases a
    change meshProject C.modes M z k sc = meshProject C.modes M (scalar z) k sc
    simp only [meshProject, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j
    · rw [hCoeff]
    · simp only [hB, Sum.elim_inr, basis_tensor V hv, mul_zero]

end QG.Scalar.Geometry
