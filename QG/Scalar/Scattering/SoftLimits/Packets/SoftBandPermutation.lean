import QG.Scalar.Scattering.Collision.Occupation.AddedMarkSlots
import QG.Scalar.Scattering.SoftLimits.Packets.HardBlocks
import QG.Scalar.Scattering.PhaseSpace.Invariance
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkedSymmetry
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkSupport
import QG.Canonical.ActiveBands

/-! Outgoing permutation invariance of the marked angular bands and the full
pair-to-triple block on the conserving mass shell. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.ActiveBands

open private rest_mem_cone from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private softMarked_perm_cases from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkedSymmetry
open private marked_split from QG.Canonical.ActiveBands

private theorem softSum_hard_reverse (c : Constants) (P : Four) (n l : Space3) :
    softSum c P (-n) l = softSum c P n l := by
  have h₀ (m : ℝ) : opposite m (-n) 0 = opposite m n 1 := by
    simp [opposite, smul_neg, neg_smul, neg_div]
  have h₁ (m : ℝ) : opposite m (-n) 1 = opposite m n 0 := by
    simp [opposite, smul_neg, neg_smul, neg_div]
  simp only [softSum, Fin.sum_univ_two, h₀, h₁, add_comm]

private theorem originalWeighted_swap (A : CollisionData) (c : Constants) (w : ℝ → ℝ)
    {p : Shell 2} {q : Shell 3} (hp : massShell p) (hq : massShell q)
    (hPq : total p = total q) (u v : Axis) :
    let q' := q ∘ Equiv.swap (0 : Fin 3) 1
    (w (originalDistance p q' 2) : ℂ) * (originalMark A c p q' 2 u v : ℂ) =
      (w (originalDistance p q 2) : ℂ) * (originalMark A c p q 2 u v : ℂ) := by
  let τ := Equiv.swap (0 : Fin 3) 1
  let q' := q ∘ τ
  change (w (originalDistance p q' 2) : ℂ) * (originalMark A c p q' 2 u v : ℂ) = _
  have h₀ : q' 0 = q 1 := congrArg q (Equiv.swap_apply_left _ _)
  have h₁ : q' 1 = q 0 := congrArg q (Equiv.swap_apply_right _ _)
  have h₂ : q' 2 = q 2 := by
    exact congrArg q (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
  by_cases hz : originalMark A c p q 2 u v = 0 ∧ originalMark A c p q' 2 u v = 0
  · simp only [hz.1, hz.2, Complex.ofReal_zero, mul_zero]
  let P := total p
  let Q := P - nullVec (q 2)
  let B := rest P Q
  have hQ : Q = nullVec (q 0) + nullVec (q 1) := by
    dsimp only [Q, P]
    rw [hPq, total, Fin.sum_univ_three, add_sub_cancel_right]
  have hard_cone {k : Shell 3} (hk : k ∈ tripleHardTimelike) :
      nullVec (k 0) + nullVec (k 1) ∈ futureCone := by
    change total (fun i : Fin 2 => k (i.castAdd 1)) ∈ futureCone at hk
    rw [total, Fin.sum_univ_two] at hk
    exact hk
  have hQF : Q ∈ futureCone := by
    rw [hQ]
    by_cases h : originalMark A c p q 2 u v = 0
    · have h' : originalMark A c p q' 2 u v ≠ 0 := fun h' => hz ⟨h, h'⟩
      have hPq' : total p = total q' := hPq.trans (total_perm τ q).symm
      have hF := hard_cone
        (pairTripleBranch_of_originalMark_ne_zero A c hp ((massShell_perm τ q).2 hq) hPq' h').1.2.1
      change nullVec (q' 0) + nullVec (q' 1) ∈ futureCone at hF
      rwa [h₀, h₁, add_comm] at hF
    · exact hard_cone (pairTripleBranch_of_originalMark_ne_zero A c hp hq hPq h).1.2.1
  have hBF : B ∈ futureCone := rest_mem_cone (future_total_of_massShell hp) hQF
  have rest_add (X x y : Four) : rest X (x + y) = rest X x + rest X y :=
    boostTo_add _ _ _
  have hsum : rest B (rest P (nullVec (q 0))) + rest B (rest P (nullVec (q 1))) =
      (invariantMass B, 0) := by
    rw [← rest_add, ← rest_add, ← hQ]
    change rest B B = _
    exact rest_totalMomentum B hBF
  have hspace : (rest B (rest P (nullVec (q 1)))).2 =
      -(rest B (rest P (nullVec (q 0)))).2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Prod.snd_add, add_comm] using congrArg Prod.snd hsum
  have hn : unitDirection (rest B (rest P (nullVec (q 1)))).2 =
      -unitDirection (rest B (rest P (nullVec (q 0)))).2 := by
    rw [hspace]
    simp [unitDirection]
  have hdist : originalDistance p q' 2 = originalDistance p q 2 := by
    unfold originalDistance originalCos
    simp only [show (2 : Fin 3) + 1 = 0 by decide, h₂, h₀]
    change 1 - ⟪_, unitDirection (rest B (rest P (nullVec (q 1)))).2⟫_ℝ ^ 2 =
      1 - ⟪_, unitDirection (rest B (rest P (nullVec (q 0)))).2⟫_ℝ ^ 2
    rw [hn, inner_neg_right, neg_sq]
  have hmark : originalMark A c p q' 2 u v = originalMark A c p q 2 u v := by
    unfold originalMark
    dsimp only
    have hn' : unitDirection (rest (rest (total p) (total p - nullVec (q 2)))
        (rest (total p) (nullVec (q 1)))).2 =
        -unitDirection (rest (rest (total p) (total p - nullVec (q 2)))
          (rest (total p) (nullVec (q 0)))).2 := hn
    simp only [show (2 : Fin 3) + 1 = 0 by decide, h₂, h₀, hn', inner_neg_right,
      neg_sq, softSum_hard_reverse]
    have hprod (b : ℝ) : (1 - -b) / 2 * (1 - (1 - -b) / 2) =
        (1 - b) / 2 * (1 - (1 - b) / 2) := by ring
    rw [hprod]
  rw [hdist, hmark]

private theorem originalWeighted_perm (A : CollisionData) (c : Constants) (w : ℝ → ℝ)
    {p : Shell 2} {q : Shell 3} (hp : massShell p) (hq : massShell q)
    (hPq : total p = total q) (τ : Equiv.Perm (Fin 3)) (a : Fin 3) (u v : Axis) :
    (w (originalDistance p (q ∘ τ) a) : ℂ) * (originalMark A c p (q ∘ τ) a u v : ℂ) =
      (w (originalDistance p q (τ a)) : ℂ) * (originalMark A c p q (τ a) u v : ℂ) := by
  have hdist (k : Shell 3) (b : Fin 3) :
      originalDistance p (k ∘ markedOutputPermutation b) 2 = originalDistance p k b := by
    unfold originalDistance originalCos
    simp only [Function.comp_apply, markedOutputPermutation_two,
      show (2 : Fin 3) + 1 = 0 by decide, markedOutputPermutation_zero]
  rw [← hdist (q ∘ τ) a, ← hdist q (τ a),
    ← originalMark_cyclic_slot A c p (q ∘ τ) a, ← originalMark_cyclic_slot A c p q (τ a)]
  let σ := markedOutputPermutation (τ a)
  let π := ((markedOutputPermutation a).trans τ).trans σ.symm
  have hπ : π 2 = 2 := by
    simp only [π, Equiv.trans_apply, markedOutputPermutation_two]
    exact σ.symm_apply_eq.mpr (markedOutputPermutation_two (τ a)).symm
  have hcomp : (q ∘ τ) ∘ markedOutputPermutation a = (q ∘ σ) ∘ π := by
    funext b
    simp only [π, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hcomp]
  rcases softMarked_perm_cases π hπ with hrefl | hswap
  · rw [hrefl]
    rfl
  · rw [hswap]
    exact originalWeighted_swap A c w hp ((massShell_perm σ q).2 hq)
      (hPq.trans (total_perm σ q).symm) u v

private theorem hardDistance_perm (p : Shell 2) (q : Shell 3)
    (τ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    hardDistance p (q ∘ τ) a = hardDistance p q (τ a) := by
  have hmem (i : Fin 2) (j b : Fin 3) : (i, j) ∈ hardPairs b ↔ j ≠ b := by
    simp [hardPairs]
  have hgap (i : Fin 2) (j : Fin 3) : hardGap p (q ∘ τ) i j = hardGap p q i (τ j) := rfl
  unfold hardDistance
  apply le_antisymm
  · apply Finset.le_inf'
    rintro ⟨i, j⟩ hij
    have hmem' : (i, τ.symm j) ∈ hardPairs a := (hmem _ _ _).2 fun h =>
      (hmem _ _ _).1 hij (by rw [← h, τ.apply_symm_apply])
    refine (Finset.inf'_le _ hmem').trans_eq ?_
    rw [hgap, τ.apply_symm_apply]
  · apply Finset.le_inf'
    rintro ⟨i, j⟩ hij
    have hmem' : (i, τ j) ∈ hardPairs (τ a) :=
      (hmem _ _ _).2 fun h => (hmem _ _ _).1 hij (τ.injective h)
    refine (Finset.inf'_le _ hmem').trans_eq ?_
    rw [hgap]

/-- Each weighted marked species is invariant under simultaneous outgoing
relabeling of momenta and spins on the conserving mass shell. -/
theorem softWeightedMark_perm (A : CollisionData) (c : Constants) (o : Bool) (w : ℝ → ℝ)
    {p : Shell 2} {q : Shell 3} (hp : massShell p) (hq : massShell q)
    (hPq : total p = total q) (τ : Equiv.Perm (Fin 3)) (i : Spins 2) (j : Spins 3) :
    weightedMark A c o w p (q ∘ τ) i (j ∘ τ) = weightedMark A c o w p q i j := by
  unfold weightedMark
  refine Finset.sum_equiv τ (fun _ => by simp) (fun a _ => ?_)
  have htree : treeEntry c p (q ∘ τ) i (j ∘ τ) = treeEntry c p q i j :=
    treeEntry_permutation c 2 3 (Equiv.refl _) τ p q i j
  have hscalar : (∀ b ≠ a, j (τ b) = sc) ↔ (∀ b ≠ τ a, j b = sc) := by
    constructor
    · intro h b hb
      have hne : τ.symm b ≠ a := fun he => hb ((τ.apply_symm_apply b).symm.trans (congrArg τ he))
      simpa only [τ.apply_symm_apply] using h (τ.symm b) hne
    · intro h b hb
      exact h (τ b) (fun he => hb (τ.injective he))
  simp only [markEntry, Function.comp_apply, hscalar, markedWindow_output_permute, htree]
  cases j (τ a) with
  | inr s => simp
  | inl uv =>
    obtain ⟨u, v⟩ := uv
    cases o
    · simp only [markDistance, Bool.false_eq_true, ↓reduceIte, hardDistance_perm]
    · by_cases h : allScalar i ∧ (∀ b ≠ τ a, j b = sc)
      · simpa only [markDistance, ite_eq_left h, ↓reduceIte] using
          originalWeighted_perm A c w hp hq hPq τ a u v
      · simp only [ite_eq_right h, ↓reduceIte, mul_zero]

/-- The full prescribed pair-to-triple block has the same outgoing
permutation invariance on the conserving mass shell. -/
theorem softPrescribed_perm (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : massShell p) (hq : massShell q)
    (hPq : total p = total q) (τ : Equiv.Perm (Fin 3)) (i : Spins 2) (j : Spins 3) :
    prescribedBlock A c true 2 3 p (q ∘ τ) i (j ∘ τ) = prescribedBlock A c true 2 3 p q i j := by
  change marked A c true p (q ∘ τ) i (j ∘ τ) + ordinaryBlock A c p (q ∘ τ) i (j ∘ τ) =
    marked A c true p q i j + ordinaryBlock A c p q i j
  rw [← marked_split, ← marked_split A c p q,
    softWeightedMark_perm A c true (fun _ => 1) hp hq hPq τ,
    softWeightedMark_perm A c false (fun _ => 1) hp hq hPq τ]
  exact congrArg (_ + ·) (ordinaryBlock_perm A c 2 3 (Equiv.refl _) τ p q i j)

end QG.Scalar.Scattering
