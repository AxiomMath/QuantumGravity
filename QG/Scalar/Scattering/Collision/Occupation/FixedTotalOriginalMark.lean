import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedPairing
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound

/-! The original mark and its same-total adjoint on all screened occupations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem originalRow_factor (A : CollisionData) (c : Constants) (a : Fin 3) (i j : Axis)
    (p : Shell 2) (q : Shell 3) (hP : total p ∈ futureCone) (h : total p = total q) :
    (originalMark A c p q a i j : ℂ) =
      fixedTotalOriginalMarkNormalized A c a i j (p,q) *
        ((Real.sqrt (hardEnergyProduct p 0 1) : ℂ) *
        (Real.sqrt (hardEnergyProduct q (markedOutputPermutation a 0)
          (markedOutputPermutation a 1)) : ℂ)) := by
  have hq : total p = total (q ∘ markedOutputPermutation a) := by
    rw [total_perm, h]
  have hEq := originalMark_eq_energyNormalized_mul A c (q := q ∘ markedOutputPermutation a) hP hq i j
  rw [originalMark_cyclic_slot] at hEq
  simpa only [fixedTotalOriginalMarkNormalized, Complex.ofReal_mul, hardEnergyProduct,
    Function.comp_apply] using congrArg Complex.ofReal hEq

/-- Same-total adjointness of a marked entry includes absolute
integrability on the exchanged physical measure. -/
theorem integrable_fixedTotalMarked_entry_adjoint (M : BlockLaw) (hs : SymmetricBlocks M)
    (P : Four) (n : ℕ) (u v : ∀ n, Sector (2+n)) (i : Spins 2) (j : Spins 3)
    (h : Integrable (fixedTotalEntry M 0 1 n u v i j) (fixedTotalSpectatorMeasure 0 1 n P)) :
    Integrable (fixedTotalEntry M 1 0 n v u j i) (fixedTotalSpectatorMeasure 1 0 n P) := by
  have hp : MeasurePreserving (Prod.swap : SpectatorShells 1 0 n → SpectatorShells 0 1 n)
      (fixedTotalSpectatorMeasure 1 0 n P) (fixedTotalSpectatorMeasure 0 1 n P) :=
    ⟨measurable_swap, fixedTotalSpectatorMeasure_swap 0 1 n P⟩
  have hg := hp.integrable_comp_of_integrable h
  have hF : Integrable (fun z : SpectatorShells 1 0 n => conj (fixedTotalEntry M 0 1 n u v i j z.swap))
      (fixedTotalSpectatorMeasure 1 0 n P) :=
    hg.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (ae_of_all _ fun z => (Complex.norm_conj _).le)
  refine hF.congr ?_
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_total 1 0 n P] with z hz
  simp only [fixedTotalEntry, Prod.fst_swap, Prod.snd_swap, map_sum, map_mul,
    Complex.conj_conj, hs 2 3 _ _ i j hz.symm]
  exact Finset.sum_congr rfl fun k _ => by ac_rfl

private theorem originalMark_entry_bound (A : CollisionData) (c : Constants)
    {D : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hrow : ∀ a i j, FixedTotalMarkedSquareRow (fixedTotalOriginalMarkNormalized A c a i j) D C)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :
    let f := fixedTotalEntry (originalMarkBlock A c) 0 1 n (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v) i j
    let μ := fixedTotalSpectatorMeasure 0 1 n P
    Integrable f μ ∧
      (Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
        (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))) * ‖∫ z, f z ∂μ‖ ≤
        Real.sqrt (C.toReal * (phaseTwo univ).toReal) * P.1 ^ 2 *
          Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖ := by
  obtain hz | ⟨a, r, s, hn⟩ := marked_false_eq_zero_or_originalMark A c i j
  · have he : fixedTotalEntry (originalMarkBlock A c) 0 1 n (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v) i j = 0 := by
      funext z
      simp [fixedTotalEntry, hz]
    intro f μ
    change f = 0 at he
    refine ⟨he.symm ▸ integrable_zero _ _ _, ?_⟩
    have hi : (∫ z, f z ∂μ) = 0 := by
      rw [he]
      change (∫ _ : SpectatorShells 0 1 n, (0 : ℂ) ∂μ) = 0
      simp
    rw [hi, norm_zero, mul_zero]
    positivity
  · have hm : Measurable (fun z : Shell 2 × Shell 3 => originalMarkBlock A c 2 3 z.1 z.2 i j) := by
      rw [originalMarkBlock_two_three]
      exact measurable_marked A c false i j
    refine fixedTotalMarkedSlot_entry_bound (originalMarkBlock A c) i j (markedOutputPermutation a)
      (fixedTotalOriginalMarkNormalized A c a r s) (measurable_fixedTotalOriginalMarkNormalized A c a r s)
      hm ?_ hC (hrow a r s) hP hPD n u v
    intro p q htp h
    rw [originalMarkBlock_two_three, hn]
    exact originalRow_factor A c a r s p q htp h

/-- Sum the active spin entries with the unchanged Wick normalization. -/
theorem fixedTotalMarkedLifted_bound_of_entries (M : BlockLaw) (P : Four) (n : ℕ)
    (u v : ∀ n, Sector (2+n)) (B : ℝ)
    (h : ∀ (i : Spins 2) (j : Spins 3),
      (Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
        (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))) *
        ‖∫ z, fixedTotalEntry M 0 1 n u v i j z ∂fixedTotalSpectatorMeasure 0 1 n P‖ ≤ B) :
    ‖fixedTotalLifted M P 0 1 n u v‖ ≤
      ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) * B := by
  let d := Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
    (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))
  let F (i : Spins 2) (j : Spins 3) :=
    ∫ z, fixedTotalEntry M 0 1 n u v i j z ∂fixedTotalSpectatorMeasure 0 1 n P
  have hd : 0 ≤ d := by unfold d; positivity
  change ‖(d : ℂ) * ∑ i, ∑ j, F i j‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
  calc
    _ ≤ d * ∑ i : Spins 2, ∑ j : Spins 3, ‖F i j‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hd
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _ : Spins 2, ∑ _ : Spins 3, B := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The original forward mark and its adjoint have absolutely integrable
entries and the square-root spectator price at every future timelike total. -/
theorem exists_fixedTotalOriginalMark_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {P : Four} (hP : P ∈ futureCone) (n : ℕ)
      (u v : FixedTotalOccupationSum P hP),
      let M := originalMarkBlock A c
      let U := fixedTotalOccupationSumWave u
      let V := fixedTotalOccupationSumWave v
      let price := K * P.1 ^ 2 * Real.sqrt ((n+1 : ℕ) : ℝ)
      (∀ i j, Integrable (fixedTotalEntry M 0 1 n U V i j)
        (fixedTotalSpectatorMeasure 0 1 n P)) ∧
      (∀ j i, Integrable (fixedTotalEntry M 1 0 n U V j i)
        (fixedTotalSpectatorMeasure 1 0 n P)) ∧
      ‖fixedTotalLifted M P 0 1 n U V‖ ≤ price * ‖u (0+n)‖ * ‖v (1+n)‖ ∧
      ‖fixedTotalLifted M P 1 0 n U V‖ ≤ price * ‖v (0+n)‖ * ‖u (1+n)‖ := by
  obtain ⟨C, hC, hrow⟩ := exists_fixedTotalOriginalMark_square_row A c hA
  let W := Real.sqrt (C.toReal * (phaseTwo Set.univ).toReal)
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) * W
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro P hP n u v M U V price
  have hE (u v : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :=
    originalMark_entry_bound A c hC (hrow P.1) hP le_rfl n u v i j
  have hforward (u v : FixedTotalOccupationSum P hP) :
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        price * ‖u (0+n)‖ * ‖v (1+n)‖ := by
    refine (fixedTotalMarkedLifted_bound_of_entries M P n _ _
      (W * P.1 ^ 2 * Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖)
      (fun i j => (hE u v i j).2)).trans_eq ?_
    dsimp only [price, K]
    ring
  refine ⟨fun i j => (hE u v i j).1, ?_, hforward u v, ?_⟩
  · exact fun j i => integrable_fixedTotalMarked_entry_adjoint M
      (symmetric_originalMarkBlock A c) P n V U i j (hE v u i j).1
  · rw [fixedTotalLifted_adjoint M (symmetric_originalMarkBlock A c) P 0 1 n V U,
      Complex.norm_conj]
    exact hforward v u

end QG.Scalar.Scattering
