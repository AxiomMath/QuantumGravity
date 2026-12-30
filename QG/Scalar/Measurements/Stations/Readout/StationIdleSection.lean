import QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial

/-! Finite idle tests on a fixed split, with a norm bound independent of the section. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open private trialMatrix trialMatrix_entry trialMatrix_channel
  from QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {H I Y K : Hilbert} {n : ℕ}

private def sectionColumn (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b)
    (i : Fin n) : H.E →ₗᵢ[ℂ] Y.E :=
  { (pairWith J (b i)).toLinearMap with
    norm_map' := fun x => (pairNorm J x (b i)).trans (by rw [hb.norm_eq_one, mul_one]) }

private theorem sectionFamily (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b) :
    OrthogonalFamily ℂ (fun _ : Fin n => H.E) (sectionColumn J b hb) := by
  intro i j hij x u
  change ⟪J.pair x (b i), J.pair u (b j)⟫_ℂ = 0
  rw [J.inner, hb.inner_eq_zero hij, mul_zero]

private def sectionIso (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b) :
    Iso (joint H (Fin n)) Y :=
  (sectionFamily J b hb).linearIsometry

private theorem sectionIso_axis (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b)
    (i : Fin n) (x : H.E) :
    sectionIso J b hb (idleAxis H i x) = J.pair x (b i) := by
  let : DecidableEq (Fin n) := Classical.decEq _
  change (sectionFamily J b hb).linearIsometry (lp.single 2 i x) = sectionColumn J b hb i x
  exact (sectionFamily J b hb).linearIsometry_apply_single (i := i) x

private theorem sectionIso_apply (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b)
    (w : Idle H (Fin n)) :
    sectionIso J b hb w = ∑ i, J.pair (w i) (b i) := by
  change (sectionFamily J b hb).linearIsometry w = ∑ i, sectionColumn J b hb i (w i)
  rw [OrthogonalFamily.linearIsometry_apply, tsum_fintype]

private theorem sectionIso_adjoint_coord (J : Split H I Y) (b : Fin n → I.E)
    (hb : Orthonormal ℂ b) (x : H.E) (y : I.E) (i : Fin n) :
    ((sectionIso J b hb).toContinuousLinearMap.adjoint (J.pair x y)) i =
      ⟪b i, y⟫_ℂ • x := by
  rw [← idleAxisAdjoint (H := H)]
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change ⟪sectionIso J b hb (idleAxis H i u), J.pair x y⟫_ℂ = _
  rw [sectionIso_axis, J.inner, inner_smul_right, mul_comm]

private theorem sectionBlock (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b)
    (i j : Fin n) (P : Op H) :
    sandwich (H := Y) (K := joint H (Fin n))
      (sectionIso J b hb).toContinuousLinearMap.adjoint (unitBlock i j P) =
    J.left.pull P * J.right.pull (outer (b i) (b j)) := by
  apply onTotal (pairTotal J)
  rintro ⟨x, y⟩
  apply eqByTotal (pairTotal J)
  rintro ⟨u, w⟩
  change ⟪J.pair u w, sandwich (H := Y) (K := joint H (Fin n))
      (sectionIso J b hb).toContinuousLinearMap.adjoint (unitBlock i j P) (J.pair x y)⟫_ℂ =
    ⟪J.pair u w, (J.left.pull P * J.right.pull (outer (b i) (b j))) (J.pair x y)⟫_ℂ
  rw [sandwichEntry (H := Y) (K := joint H (Fin n)), unitBlockEntry (K := H),
    sectionIso_adjoint_coord, sectionIso_adjoint_coord, mul_apply_eq_comp, J.second, J.first,
    J.inner, outer, InnerProductSpace.rankOne_apply, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_conj_symm]
  ring

private theorem sectionMatrix (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b)
    (A : Fin n → Fin n → Op H) :
    sandwich (H := Y) (K := joint H (Fin n))
      (sectionIso J b hb).toContinuousLinearMap.adjoint (trialMatrix A) =
    ∑ i, ∑ j, J.left.pull (A i j) * J.right.pull (outer (b i) (b j)) := by
  simp only [trialMatrix, map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    sectionBlock J b hb i j (A i j)

/-- A finite matrix test lifted to the fixed idle split is a contraction. -/
theorem stationIdleSection_norm (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b)
    (C : Channel H K) (A : Fin n → Fin n → Op K) (hA : matrixBound A) :
    ‖∑ i, ∑ j, J.left.pull (C.pull (A i j)) * J.right.pull (outer (b i) (b j))‖ ≤ 1 := by
  rw [← sectionMatrix J b hb]
  let E := (sectionIso J b hb).toContinuousLinearMap
  let B := trialMatrix (fun i j => C.pull (A i j))
  change ‖E.adjoint.adjoint.comp (B.comp E.adjoint)‖ ≤ 1
  rw [ContinuousLinearMap.adjoint_adjoint]
  have hE : ‖E‖ ≤ 1 := (sectionIso J b hb).norm_toContinuousLinearMap_le
  have hE' : ‖E.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map E).trans_le hE
  have hB : ‖B‖ ≤ 1 := trialMatrix_channel C A hA
  calc
    _ ≤ ‖E‖ * (‖B‖ * ‖E.adjoint‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg E))
    _ ≤ 1 := by grw [hE, hE', hB]; simp

/-- The bimodule reading on a finite section uses the same fixed idle vector for every entry. -/
theorem stationIdleSection_read (J : Split H I Y) (b : Fin n → I.E) (hb : Orthonormal ℂ b)
    (y : I.E) (hy : ‖y‖ = 1) (T : Op Y →L[ℂ] Op Y)
    (hl : ∀ A B, T (J.right.pull A * B) = J.right.pull A * T B)
    (hr : ∀ A B, T (B * J.right.pull A) = T B * J.right.pull A)
    (A : Fin n → Fin n → Op H) (v : Fin n → H.E) :
    let z := ∑ i, J.pair (v i) (b i)
    ‖z‖^2 = ∑ i, ‖v i‖^2 ∧
    ⟪z,T (∑ i, ∑ j, J.left.pull (A i j) * J.right.pull (outer (b i) (b j))) z⟫_ℂ =
      ∑ i, ∑ j, ⟪J.pair (v i) y,T (J.left.pull (A i j)) (J.pair (v j) y)⟫_ℂ := by
  let E := sectionIso J b hb
  let w : Idle H (Fin n) := ⟨v, Memℓp.all _⟩
  have hz : E w = ∑ i, J.pair (v i) (b i) := sectionIso_apply J b hb w
  dsimp only
  rw [← hz]
  refine ⟨?_, ?_⟩
  · simpa only [E.norm_map, tsum_fintype] using (idleSquare w).tsum_eq.symm
  let B (i j : Fin n) := sandwich (pairWith J y) (T (J.left.pull (A i j)))
  have hB (i j : Fin n) : J.left.pull (B i j) = T (J.left.pull (A i j)) := by
    refine left_of_commute J y hy _ (fun D => ?_)
    change T (J.left.pull (A i j)) * J.right.pull D =
      J.right.pull D * T (J.left.pull (A i j))
    rw [← hr, ← hl, (split_commute J (A i j) D).eq]
  simp only [map_sum, hr, ← hB]
  rw [← sectionMatrix J b hb, sandwichEntry (H := Y) (K := joint H (Fin n)),
    adjointIso, trialMatrix_entry (H := H)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB]
  exact sandwichEntry (pairWith J y) _ (v i) (v j)

end QG.Scalar.Measurements.Stations
