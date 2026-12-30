import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMark
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedBandRows
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCountBound

/-! The full added marked entry and its adjoint on the common-total Bose occupation sums. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def fixedTotalAddedSlotBlock (A : CollisionData) (c : Constants) (a : Fin 3) : BlockLaw
  | 2, 3 => fun p q i j => addedMarkSlot A c p q a i j
  | _, _ => 0

theorem fixedTotalAddedMark_entry_bound (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    {D : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hrow : ∀ (a : Fin 3) (i : Spins 2) (j : Spins 3),
      FixedTotalMarkedSquareRow (fun z => energyNormalizedAddedMark A c z.1 z.2 a i j) D C)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :
    let f := fixedTotalEntry (addedMarkBlock A c) 0 1 n (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v) i j
    let μ := fixedTotalSpectatorMeasure 0 1 n P
    Integrable f μ ∧
      (Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
        (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))) * ‖∫ z, f z ∂μ‖ ≤
        3 * (Real.sqrt (C.toReal * (phaseTwo univ).toReal) * P.1 ^ 2 *
          Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖) := by
  intro f μ
  let U := fixedTotalOccupationSumWave u
  let V := fixedTotalOccupationSumWave v
  let d := Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
    (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))
  let T := Real.sqrt (C.toReal * (phaseTwo univ).toReal) * P.1 ^ 2 *
    Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖
  let F (a : Fin 3) := fixedTotalEntry (fixedTotalAddedSlotBlock A c a) 0 1 n U V i j
  have hK (p : Shell 2) (q : Shell 3) :
      addedMarkBlock A c (2+0) (2+1) p q i j = ∑ a, addedMarkSlot A c p q a i j := by
    change addedMarkBlock A c 2 3 p q i j = _
    rw [addedMarkBlock_two_three, addedMarkKernel, marked_true_sub_false_eq_sum_addedMarkSlot]
  have he : f = fun z => ∑ a, F a z := by
    funext z
    simp only [f, F, U, V, fixedTotalEntry, hK,
      fixedTotalAddedSlotBlock, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Spins n)) (t := Finset.univ (α := Fin 3))]
  have hF (a : Fin 3) : Integrable (F a) μ ∧ d * ‖∫ z, F a z ∂μ‖ ≤ T := by
    refine fixedTotalMarkedSlot_entry_bound (fixedTotalAddedSlotBlock A c a) i j
      (markedOutputPermutation a) _ (measurable_energyNormalizedAddedMark A c a i j)
      (measurable_addedMarkSlot A c a i j) ?_ hC (hrow a i j) hP hPD n u v
    intro p q htp ht
    change addedMarkSlot A c p q a i j = _
    rw [addedMarkSlot_eq_energyNormalized_mul A c hA a i j htp ht]
    unfold addedMarkEnergyDenominator
    push_cast
    rfl
  refine ⟨he ▸ integrable_finsetSum Finset.univ (fun a _ => (hF a).1), ?_⟩
  change d * ‖∫ z, f z ∂μ‖ ≤ 3 * T
  rw [he, integral_finsetSum _ (fun a _ => (hF a).1)]
  calc
    _ ≤ d * ∑ a : Fin 3, ‖∫ z, F a z ∂μ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold d; positivity)
    _ ≤ ∑ a : Fin 3, T := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => (hF a).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- The added forward mark and its adjoint have integrable entries and
the square-root spectator price at every future timelike total. -/
theorem exists_fixedTotalAddedMark_bound_uniform (c : Constants) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData), A.Rs ≤ 1/2 → ∀ {P : Four} (hP : P ∈ futureCone) (n : ℕ)
      (u v : FixedTotalOccupationSum P hP),
      let M := addedMarkBlock A c
      let U := fixedTotalOccupationSumWave u
      let V := fixedTotalOccupationSumWave v
      let price := K * P.1 ^ 2 * Real.sqrt ((n+1 : ℕ) : ℝ)
      (∀ i j, Integrable (fixedTotalEntry M 0 1 n U V i j)
        (fixedTotalSpectatorMeasure 0 1 n P)) ∧
      (∀ j i, Integrable (fixedTotalEntry M 1 0 n U V j i)
        (fixedTotalSpectatorMeasure 1 0 n P)) ∧
      ‖fixedTotalLifted M P 0 1 n U V‖ ≤ price * ‖u (0+n)‖ * ‖v (1+n)‖ ∧
      ‖fixedTotalLifted M P 1 0 n U V‖ ≤ price * ‖v (0+n)‖ * ‖u (1+n)‖ := by
  obtain ⟨C, hC, hrow⟩ := exists_fixedTotalAddedMark_square_row_uniform c
  let W := Real.sqrt (C.toReal * (phaseTwo univ).toReal)
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) * (3 * W)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro A hA P hP n u v M U V price
  have hE (u v : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :=
    fixedTotalAddedMark_entry_bound A c hA hC (hrow A hA P.1) hP le_rfl n u v i j
  have hforward (u v : FixedTotalOccupationSum P hP) :
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        price * ‖u (0+n)‖ * ‖v (1+n)‖ := by
    refine (fixedTotalMarkedLifted_bound_of_entries M P n _ _
      (3 * (W * P.1 ^ 2 * Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖))
      (fun i j => (hE u v i j).2)).trans_eq ?_
    dsimp only [price, K]
    ring
  refine ⟨fun i j => (hE u v i j).1, ?_, hforward u v, ?_⟩
  · exact fun j i => integrable_fixedTotalMarked_entry_adjoint M
      (symmetric_addedMarkBlock A c) P n V U i j (hE v u i j).1
  · rw [fixedTotalLifted_adjoint M (symmetric_addedMarkBlock A c) P 0 1 n V U,
      Complex.norm_conj]
    exact hforward v u

theorem exists_fixedTotalAddedMark_bound (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {P : Four} (hP : P ∈ futureCone) (n : ℕ)
      (u v : FixedTotalOccupationSum P hP),
      let M := addedMarkBlock A c
      let U := fixedTotalOccupationSumWave u
      let V := fixedTotalOccupationSumWave v
      let price := K * P.1 ^ 2 * Real.sqrt ((n+1 : ℕ) : ℝ)
      (∀ i j, Integrable (fixedTotalEntry M 0 1 n U V i j)
        (fixedTotalSpectatorMeasure 0 1 n P)) ∧
      (∀ j i, Integrable (fixedTotalEntry M 1 0 n U V j i)
        (fixedTotalSpectatorMeasure 1 0 n P)) ∧
      ‖fixedTotalLifted M P 0 1 n U V‖ ≤ price * ‖u (0+n)‖ * ‖v (1+n)‖ ∧
      ‖fixedTotalLifted M P 1 0 n U V‖ ≤ price * ‖v (0+n)‖ * ‖u (1+n)‖ := by
  obtain ⟨K,hK,h⟩ := exists_fixedTotalAddedMark_bound_uniform c
  exact ⟨K,hK,h A hA⟩

end QG.Scalar.Scattering
