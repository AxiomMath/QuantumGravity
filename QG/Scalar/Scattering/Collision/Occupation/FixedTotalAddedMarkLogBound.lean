import QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogRows
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSmall
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCore

/-! Forward and reverse differentiated added-mark lifts with the square-root spectator price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private fixedTotalMarkedSmall_forward from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSmall

def addedMarkRelativeLogBlock (A : CollisionData) (c : Constants) (k : ℕ) : BlockLaw := fun r s =>
  if h : (r, s) = (2, 3) then
    cast (congrArg (fun d : ℕ × ℕ => KernelRS d.1 d.2) h.symm) (fun p q i j => ∑ a, addedMarkRelativeLogSlot A c k p q a i j)
  else if h : (r, s) = (3, 2) then
    cast (congrArg (fun d : ℕ × ℕ => KernelRS d.1 d.2) h.symm)
      (fun (q : Shell 3) (p : Shell 2) j i => conj (∑ a, addedMarkRelativeLogSlot A c k p q a i j))
  else 0

@[simp] theorem addedMarkRelativeLogBlock_two_three (A : CollisionData) (c : Constants) (k : ℕ) :
    addedMarkRelativeLogBlock A c k 2 3 = (fun p q i j => ∑ a, addedMarkRelativeLogSlot A c k p q a i j) := by simp [addedMarkRelativeLogBlock]

@[simp] theorem addedMarkRelativeLogBlock_three_two (A : CollisionData) (c : Constants) (k : ℕ) :
    addedMarkRelativeLogBlock A c k 3 2 = fun q p j i => conj (∑ a, addedMarkRelativeLogSlot A c k p q a i j) := by
  simp [addedMarkRelativeLogBlock]

theorem addedMarkRelativeLogBlock_eq_zero (A : CollisionData) (c : Constants) (k : ℕ) (r s : ℕ)
    (h₂₃ : (r, s) ≠ (2, 3)) (h₃₂ : (r, s) ≠ (3, 2)) : addedMarkRelativeLogBlock A c k r s = 0 := by
  simp [addedMarkRelativeLogBlock, h₂₃, h₃₂]

theorem addedMarkRelativeLogBlock_support (A : CollisionData) (c : Constants) (k : ℕ) :
    FixedTotalMarkedSupport (addedMarkRelativeLogBlock A c k) := by
  intro a b h₁ h₂
  apply addedMarkRelativeLogBlock_eq_zero
  · exact fun h => h₁ (Prod.ext (by have := congrArg Prod.fst h; omega)
      (by have := congrArg Prod.snd h; omega))
  · exact fun h => h₂ (Prod.ext (by have := congrArg Prod.fst h; omega)
      (by have := congrArg Prod.snd h; omega))

theorem symmetric_addedMarkRelativeLogBlock (A : CollisionData) (c : Constants) (k : ℕ) :
    SymmetricBlocks (addedMarkRelativeLogBlock A c k) := by
  intro r s p q i j _
  by_cases h : (r, s) = (2, 3)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    simp
  by_cases h' : (r, s) = (3, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h'
    simp
  have hs : (s, r) ≠ (2, 3) := fun h₁ => h' (congrArg Prod.swap h₁)
  have hs' : (s, r) ≠ (3, 2) := fun h₁ => h (congrArg Prod.swap h₁)
  simp [addedMarkRelativeLogBlock, h, h', hs, hs']

private def fixedTotalAddedLogSlotBlock (A : CollisionData) (c : Constants) (k : ℕ) (a : Fin 3) : BlockLaw
  | 2, 3 => fun p q i j => addedMarkRelativeLogSlot A c k p q a i j
  | _, _ => 0

theorem fixedTotalAddedMarkLog_entry_bound (A : CollisionData) (c : Constants) (k : ℕ) (hfactor : ∀ (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3),
      total p ∈ futureCone → total p = total q →
      addedMarkRelativeLogSlot A c k p q a i j =
        addedMarkRelativeLogSlotNormalized A c k p q a i j *
          (addedMarkEnergyDenominator p q a : ℂ))
    {D : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hrow : ∀ (a : Fin 3) (i : Spins 2) (j : Spins 3),
      FixedTotalMarkedSquareRow (fun z => addedMarkRelativeLogSlotNormalized A c k z.1 z.2 a i j) D C)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :
    let f := fixedTotalEntry (addedMarkRelativeLogBlock A c k) 0 1 n (fixedTotalOccupationSumWave u)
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
  let F (a : Fin 3) := fixedTotalEntry (fixedTotalAddedLogSlotBlock A c k a) 0 1 n U V i j
  have hK (p : Shell 2) (q : Shell 3) :
      addedMarkRelativeLogBlock A c k (2+0) (2+1) p q i j = ∑ a, addedMarkRelativeLogSlot A c k p q a i j := by
    change addedMarkRelativeLogBlock A c k 2 3 p q i j = _
    exact congrFun (congrFun (congrFun (congrFun (addedMarkRelativeLogBlock_two_three A c k) p) q) i) j
  have he : f = fun z => ∑ a, F a z := by
    funext z
    simp only [f, F, U, V, fixedTotalEntry, hK,
      fixedTotalAddedLogSlotBlock, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Spins n)) (t := Finset.univ (α := Fin 3))]
  have hF (a : Fin 3) : Integrable (F a) μ ∧ d * ‖∫ z, F a z ∂μ‖ ≤ T := by
    refine fixedTotalMarkedSlot_entry_bound (fixedTotalAddedLogSlotBlock A c k a) i j
      (markedOutputPermutation a) _ (measurable_addedMarkRelativeLogSlotNormalized A c k a i j)
      (measurable_addedMarkRelativeLogSlot A c k a i j) ?_ hC (hrow a i j) hP hPD n u v
    intro p q htp ht
    change addedMarkRelativeLogSlot A c k p q a i j = _
    rw [hfactor p q a i j htp ht]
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

theorem exists_fixedTotalAddedMarkLog_small_bound (A : CollisionData) (c : Constants) (k : ℕ)
    (hA : A.Rs ≤ 1/2) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
      ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ D → ∀ n (u v : FixedTotalOccupationSum P hP),
      let M := addedMarkRelativeLogBlock A c k
      let U := fixedTotalOccupationSumWave u
      let V := fixedTotalOccupationSumWave v
      let price := K * D ^ 3 * (1 + |Real.log D|) ^ b * Real.sqrt ((n+1 : ℕ) : ℝ)
      (∀ i j, Integrable (fixedTotalEntry M 0 1 n U V i j)
        (fixedTotalSpectatorMeasure 0 1 n P)) ∧
      (∀ j i, Integrable (fixedTotalEntry M 1 0 n U V j i)
        (fixedTotalSpectatorMeasure 1 0 n P)) ∧
      ‖fixedTotalLifted M P 0 1 n U V‖ ≤ price * ‖u (0+n)‖ * ‖v (1+n)‖ ∧
      ‖fixedTotalLifted M P 1 0 n U V‖ ≤ price * ‖v (0+n)‖ * ‖u (1+n)‖ := by
  obtain ⟨_, _, _, hpoint⟩ := exists_addedMarkRelativeLogSlot_envelope A c k hA
  have hfactor (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
      (hp : total p ∈ futureCone) (hq : total p = total q) :=
    (hpoint p q a i j hp hq).1
  obtain ⟨C, hC, b, hrow⟩ := exists_addedMarkRelativeLogSlot_small_square_row A c k hA
  let δ := 1 / c.vertex
  have hδ : 0 < δ := by unfold δ; positivity [vertex_pos c]
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) *
    (3 * Real.sqrt (C.toReal * (phaseTwo univ).toReal))
  refine ⟨δ, hδ, K, by unfold K; positivity, b, ?_⟩
  intro D hD P hP hPD n u v M U V price
  have hW : C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hf (u v : FixedTotalOccupationSum P hP) :
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        price * ‖u (0+n)‖ * ‖v (1+n)‖ :=
    fixedTotalMarkedSmall_forward M hD.1.le b (J := 3) (by norm_num) hP hPD n u v
      (fun i j => (fixedTotalAddedMarkLog_entry_bound A c k hfactor hW (hrow D hD) hP hPD n u v i j).2)
  have hE (w z : FixedTotalOccupationSum P hP) (i : Spins 2) (j : Spins 3) :=
    fixedTotalAddedMarkLog_entry_bound A c k hfactor hW (hrow D hD) hP hPD n w z i j
  refine ⟨fun i j => (hE u v i j).1, ?_, hf u v, ?_⟩
  · exact fun j i => integrable_fixedTotalMarked_entry_adjoint M
      (symmetric_addedMarkRelativeLogBlock A c k) P n V U i j (hE v u i j).1
  · rw [fixedTotalLifted_adjoint M (symmetric_addedMarkRelativeLogBlock A c k) P 0 1 n V U,
      Complex.norm_conj]
    exact hf v u

end QG.Scalar.Scattering
