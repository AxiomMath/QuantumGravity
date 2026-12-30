import QG.Scalar.Scattering.Trees.Vertices.FourScalarMandelstam
import QG.Scalar.Scattering.PhaseSpace.PairMass
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

/-! Exact scalar Born coefficient on every timelike conserving hard pair. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

local notation "I₄" => PairIndex 2 2

private theorem restAngleNorm (a : Angle) : ‖a.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using a.property

set_option maxHeartbeats 1000000 in
theorem pair_has_restAngle (p : Shell 2) (hP : total p ∈ futureCone) :
    ∃ a : Angle, p = boostedRestPair (total p) a := by
  let P := total p
  let m := invariantMass P
  let f : Shell 2 := fun i => (rest P (nullVec (p i))).2
  let L := inverseBoost (pairBoost P hP)
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hleg (i : Fin 2) : nullVec (f i) = L.L (nullVec (p i)) := (momentum_null L _).symm
  have ht : total f = (m, 0) := by
    simp only [total, hleg, ← map_sum]
    exact rest_totalMomentum P hP
  have ha : f 0 + f 1 = 0 := by
    simpa only [total, Fin.sum_univ_two, Prod.snd_add, nullVec] using congrArg Prod.snd ht
  have hf₁ : f 1 = -f 0 := eq_neg_of_add_eq_zero_right ha
  have he : ‖f 0‖ + ‖f 1‖ = m := by
    simpa only [total, Fin.sum_univ_two, Prod.fst_add, nullVec] using congrArg Prod.fst ht
  have hf₀ : ‖f 0‖ = m/2 := by rw [hf₁, norm_neg] at he; linarith
  let a : Angle := ⟨(m/2)⁻¹ • f 0, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, hf₀, Real.norm_of_nonneg (inv_nonneg.mpr (half_pos hm).le),
      inv_mul_cancel₀ (half_pos hm).ne']⟩
  have hrest : opposite m a.val = f := by
    funext i
    fin_cases i
    · change (m/2) • ((m/2)⁻¹ • f 0) = f 0
      rw [smul_inv_smul₀ (half_pos hm).ne']
    · change (-m/2) • ((m/2)⁻¹ • f 0) = f 1
      rw [hf₁, show -m/2 = -(m/2) by ring, neg_smul, smul_inv_smul₀ (half_pos hm).ne']
  refine ⟨a, ?_⟩
  funext i
  change p i = (boostTo P (nullVec (opposite m a.val i))).2
  rw [hrest, hleg]
  have hi : boostTo P (L.L (nullVec (p i))) = nullVec (p i) := boostTo_rest P hP _
  rw [hi]
  rfl

theorem signedLegs_boostedRestPair (P : Four) (hP : P ∈ futureCone) (a b : Angle) :
    signedLegs (boostedRestPair P a) (boostedRestPair P b) =
      fun i => (pairBoost P hP).L
        (signedLegs (opposite (invariantMass P) a.val) (opposite (invariantMass P) b.val) i) := by
  have he (n : Angle) (j : Fin 2) :
      nullVec (boostedRestPair P n j) =
        (pairBoost P hP).L (nullVec (opposite (invariantMass P) n.val j)) :=
    (momentum_null (pairBoost P hP) _).symm
  funext i
  cases i with
  | inl j => exact he a j
  | inr j => simpa only [signedLegs, Sum.elim_inr, map_neg] using congrArg Neg.neg (he b j)

theorem rest_scalar_transfers (m : ℝ) (hm : 0 < m) (a b : Angle) :
    let k := signedLegs (opposite m a.val) (opposite m b.val)
    let r := (1 - ⟪a.val, b.val⟫_ℝ) / 2
    squareMass k {Sum.inl 0, Sum.inl 1} = -m ^ 2 ∧
    squareMass k {Sum.inl 0, Sum.inr 0} = m ^ 2 * r ∧
    squareMass k {Sum.inl 1, Sum.inr 0} = m ^ 2 * (1-r) := by
  intro k r
  have ht : k (Sum.inl 0) + k (Sum.inl 1) = (m, 0) := by
    simpa [k, signedLegs, total, Fin.sum_univ_two] using opposite_total m hm a
  have hleg (w : Angle) (i : Fin 2) : ‖opposite m w.val i‖ = m/2 := by
    fin_cases i <;> norm_num [opposite, norm_smul, restAngleNorm, abs_of_pos hm]
  refine ⟨?_, ?_, ?_⟩
  · rw [squareMass, Finset.sum_pair (by decide), ht]
    simp [minkowski, pow_two]
  · rw [squareMass, Finset.sum_pair Sum.inl_ne_inr]
    simp only [k, signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec,
      minkowski, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, hleg, add_neg_cancel,
      neg_zero, zero_mul, zero_add, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right]
    norm_num [opposite]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm b.val a.val,
      norm_smul, restAngleNorm, mul_one, Real.norm_eq_abs, sq_abs, r]
    ring
  · rw [squareMass, Finset.sum_pair Sum.inl_ne_inr]
    simp only [k, signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec,
      minkowski, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, hleg, add_neg_cancel,
      neg_zero, zero_mul, zero_add, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right]
    norm_num [opposite]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm b.val a.val,
      norm_smul, restAngleNorm, mul_one, Real.norm_eq_abs, sq_abs, r]
    ring

set_option maxHeartbeats 1000000 in
theorem treeEntry_scalar_hard_shell (c : Constants) (p q : Shell 2) (i j : Spins 2)
    (hi : allScalar i) (hj : allScalar j)
    (hP : total p ∈ futureCone) (hcon : total q = total p)
    (hr : (1 - pairCos p q i j) / 2 ∈ Set.Ioo (0 : ℝ) 1) :
    let m := invariantMass (total p)
    let ξ := c.G * m ^ 2 / c.hbar
    let r := (1 - pairCos p q i j) / 2
    let d := r * (1-r)
    treeEntry c p q i j / 2 =
      ((4 * Real.pi * ξ * (d⁻¹ - 2 + d) : ℝ) : ℂ) := by
  have hi' : i = fun _ => sc := funext hi
  have hj' : j = fun _ => sc := funext hj
  subst i j
  rcases pair_has_restAngle p hP with ⟨a, ha⟩
  rcases pair_has_restAngle q (hcon ▸ hP) with ⟨b, hb⟩
  let P := total p
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hp : p = boostedRestPair P a := ha
  have hq : q = boostedRestPair P b := hb.trans (congrArg (fun T => boostedRestPair T b) hcon)
  have hc : pairCos p q (fun _ => sc) (fun _ => sc) = ⟪a.val,b.val⟫_ℝ := by
    rw [hp, hq, pairCos_boostedRestPair P hP]
    simp [lead]
  intro m' ξ r d
  let k := signedLegs p q
  let k₀ := signedLegs (opposite m a.val) (opposite m b.val)
  have hk : k = fun l => (pairBoost P hP).L (k₀ l) := by
    change signedLegs p q = _
    rw [hp, hq]
    exact signedLegs_boostedRestPair P hP a b
  have hmasses (A : Finset I₄) : squareMass k A = squareMass k₀ A := by
    rw [hk, squareMass_lorentz]
  have hr' : r = (1 - ⟪a.val,b.val⟫_ℝ) / 2 := by
    simp only [r, hc]
  have hnull (l : I₄) : minkowski (k l) (k l) = 0 := by
    cases l with
    | inl l => exact minkowski_null_self _
    | inr l => change minkowski (-nullVec (q l)) (-nullVec (q l)) = 0
               simpa [minkowski] using minkowski_null_self (q l)
  have hzero : (∑ l, k l) = 0 := by
    simp only [k, signedLegs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Finset.sum_neg_distrib]
    change total p + -total q = 0
    rw [hcon, add_neg_cancel]
  have hpair (A : Finset I₄) (hA : A.card = 2) : squareMass k A ≠ 0 := by
    rw [hmasses]
    have hwin : A ∈ internal I₄ := by
      simp [internal, hA, show Fintype.card I₄ = 4 by decide]
    have he := opposite_internal m hm a b A hwin
    rw [← hr'] at he
    change m ^ 2 * (r * (1-r)) ≤ |squareMass k₀ A| at he
    apply abs_pos.mp
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hm) (mul_pos hr.1 (sub_pos.mpr hr.2))) he
  obtain ⟨hS,hT,hU⟩ := rest_scalar_transfers m hm a b
  change squareMass k₀ {_ , _} = _ at hS
  change squareMass k₀ {_ , _} = _ at hT hU
  rw [← hr'] at hT hU
  have htree : treeEntry c p q (fun _ => sc) (fun _ => sc) = tree c k (fun _ => scalarMode) := by
    unfold treeEntry
    congr 1
    funext l
    cases l <;> rfl
  rw [htree, scalar_tree_mandelstam c k hzero hnull hpair, hmasses, hmasses, hmasses, hS, hT, hU]
  push_cast
  simp only [neg_neg]
  have he := congrArg Complex.ofReal
    (scalar_mandelstam_normalization c m r hm.ne' hr.1.ne' (sub_pos.mpr hr.2).ne')
  push_cast at he
  simpa only [neg_mul, ξ, d, m', m, P, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one] using he

end QG.Scalar.Scattering
