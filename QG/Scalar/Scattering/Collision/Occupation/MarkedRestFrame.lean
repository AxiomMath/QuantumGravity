import QG.Scalar.Scattering.Collision.Occupation.MarkedCutoff
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

/-! Regularity and the exact rest-frame comparison on the nonzero added
marked window. -/

noncomputable section
open scoped BigOperators Classical InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson

local notation "I₅" => PairIndex 2 3

private theorem total_momentumMap {n : ℕ} (L : Lorentz) (p : Shell n) :
    total (momentumMap L ∘ p) = L.L (total p) := by
  simp only [total, Function.comp_apply, ← momentum_null, map_sum]

private theorem future_of_positive_mass (p : Shell 2) (hm : 0 < invariantMass (total p)) :
    total p ∈ futureCone := by
  have h := Real.sqrt_pos.mp hm
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  have he : 0 ≤ (total p).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  exact (sq_lt_sq₀ (norm_nonneg _) he).mp (by nlinarith only [h])

private theorem restEnergy_eq (P : Four) (hP : P ∈ futureCone) (k : Space3) :
    (rest P (nullVec k)).1 =
      invariantMass P * (-minkowski P (nullVec k) / (invariantMass P)^2) := by
  let L := inverseBoost (pairBoost P hP)
  have he := L.metric P (nullVec k)
  change minkowski (rest P P) (rest P (nullVec k)) = _ at he
  rw [rest_totalMomentum _ hP] at he
  simp only [minkowski, inner_zero_left, add_zero] at he
  field_simp [(invariantMass_pos_of_future _ hP).ne']
  unfold minkowski
  linarith only [he]

private theorem directionFactor (k l : Space3) :
    minkowski (nullVec k) (nullVec l) =
      -(‖k‖ * ‖l‖ * (1 - ⟪unitDirection k, unitDirection l⟫_ℝ)) := by
  have hr (v : Space3) : ‖v‖ • unitDirection v = v := by
    by_cases hv : v = 0
    · simp [hv]
    · simp only [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have he := congrArg₂ (fun u v : Space3 => ⟪u, v⟫_ℝ) (hr k) (hr l)
  rw [real_inner_smul_left, real_inner_smul_right] at he
  simp only [minkowski, nullVec]
  rw [← he]
  ring

private theorem angle_pos_of_cut {k l : Space3} {w : ℝ}
    (h : 1 < w * (1 - ⟪unitDirection k, unitDirection l⟫_ℝ)) :
    0 < 1 - ⟪unitDirection k, unitDirection l⟫_ℝ := by
  have hle := (real_inner_le_norm (unitDirection k) (unitDirection l)).trans
    (show ‖unitDirection k‖ * ‖unitDirection l‖ ≤ 1 by
      simpa using mul_le_mul (norm_unitDirection_le_one k) (norm_unitDirection_le_one l)
        (norm_nonneg _) zero_le_one)
  by_contra! hnonpos
  have hz : 1 - ⟪unitDirection k, unitDirection l⟫_ℝ = 0 := by linarith
  norm_num [hz] at h

private theorem nullPairMass (k l : Space3) :
    minkowski (nullVec k + nullVec l) (nullVec k + nullVec l) =
      2 * minkowski (nullVec k) (nullVec l) := by
  simp only [minkowski, nullVec, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm l k]
  ring

private theorem nullDifferenceMass (k l : Space3) :
    minkowski (nullVec k - nullVec l) (nullVec k - nullVec l) =
      -(2 * minkowski (nullVec k) (nullVec l)) := by
  simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm l k]
  ring

private theorem minkowski_neg_neg (k : Four) : minkowski (-k) (-k) = minkowski k k := by
  simp [minkowski]

/-- A nonzero added marked window gives nonzero legs and pair virtualities
in the exact rest frame of the common total. -/
theorem markedWindow_rest_regular (A : CollisionData) (c : Constants)
    (pL : Shell 2) (qL : Shell 3) (a : Fin 3) (hcon : total pL = total qL)
    (hm : 0 < invariantMass (total pL)) (hn : markedWindow A c pL qL a ≠ 0) :
    let p : Shell 2 := fun l => (rest (total pL) (nullVec (pL l))).2
    let q : Shell 3 := fun l => (rest (total pL) (nullVec (qL l))).2
    (∀ l, p l ≠ 0) ∧ (∀ l, q l ≠ 0) ∧
      ∀ X : Finset I₅, X.card = 2 → squareMass (signedLegs p q) X ≠ 0 := by
  intro p q
  let P := total pL
  let m := invariantMass P
  have hP := future_of_positive_mass pL hm
  let L := inverseBoost (pairBoost P hP)
  have hp (l : Fin 2) : rest P (nullVec (pL l)) = nullVec (p l) := momentum_null L _
  have hq (l : Fin 3) : rest P (nullVec (qL l)) = nullVec (q l) := momentum_null L _
  have htp : total p = (m, 0) := (total_momentumMap L pL).trans (rest_totalMomentum P hP)
  have htq : total q = (m, 0) := by
    calc
      total q = L.L (total qL) := total_momentumMap L qL
      _ = L.L P := congrArg L.L hcon.symm
      _ = (m, 0) := rest_totalMomentum P hP
  have hcuts := markedWindow_cuts A c pL qL a hm hn
  have hpi (i : Fin 2) : m / 4 < ‖p i‖ := by
    have h := hcuts.incomingEnergy i
    change m / 4 < (rest P (nullVec (pL i))).1 at h
    rw [hp] at h
    exact h
  have hqj (j : Fin 3) (hj : j ≠ a) : m / 4 < ‖q j‖ := by
    have h := hcuts.outgoingEnergy j hj
    change m / 4 < (rest P (nullVec (qL j))).1 at h
    rw [hq] at h
    exact h
  have hsoft : 0 < ‖q a‖ := by
    have he := restEnergy_eq P hP (qL a)
    rw [hq] at he
    change ‖q a‖ = m * markedRho pL qL a at he
    have hz : 0 < markedZ c pL := mul_pos (vertex_pos c) hm
    rw [he]
    exact mul_pos hm ((pow_pos hz 6).trans hcuts.softLower)
  have hpn (i : Fin 2) : 0 < ‖p i‖ := (by positivity : 0 < m / 4).trans (hpi i)
  have hqn (j : Fin 3) : 0 < ‖q j‖ := by
    by_cases hj : j = a
    · simpa only [hj] using hsoft
    · exact (by positivity : 0 < m / 4).trans (hqj j hj)
  have hangle (i : Fin 2) (j : Fin 3) :
      0 < 1 - ⟪unitDirection (p i), unitDirection (q j)⟫_ℝ := by
    by_cases hj : j = a
    · subst j
      have h := hcuts.incomingSoftAngle i
      unfold markedAngle at h
      rw [hq, hp] at h
      rw [real_inner_comm] at h
      exact angle_pos_of_cut h
    · have h := hcuts.oppositeAngle i j hj
      unfold markedAngle at h
      rw [hp, hq] at h
      exact angle_pos_of_cut h
  have hqa (j : Fin 3) (hj : j ≠ a) :
      0 < 1 - ⟪unitDirection (q a), unitDirection (q j)⟫_ℝ := by
    have h := hcuts.outgoingSoftAngle j hj
    unfold markedAngle at h
    rw [hq, hq] at h
    exact angle_pos_of_cut h
  have hmix (i : Fin 2) (j : Fin 3) :
      0 < minkowski (nullVec (p i) - nullVec (q j)) (nullVec (p i) - nullVec (q j)) := by
    rw [nullDifferenceMass, directionFactor]
    simpa only [mul_neg, neg_neg] using
      mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos (mul_pos (hpn i) (hqn j)) (hangle i j))
  have houtSoft (j : Fin 3) (hj : j ≠ a) :
      minkowski (nullVec (q a) + nullVec (q j)) (nullVec (q a) + nullVec (q j)) < 0 := by
    rw [nullPairMass, directionFactor]
    exact mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (mul_pos (mul_pos hsoft (hqn j)) (hqa j hj)))
  have hout (i j : Fin 3) (hij : i ≠ j) :
      minkowski (nullVec (q i) + nullVec (q j)) (nullVec (q i) + nullVec (q j)) < 0 := by
    by_cases hi : i = a
    · subst i
      exact houtSoft j (Ne.symm hij)
    by_cases hj : j = a
    · subst j
      rw [add_comm]
      exact houtSoft i hij
    have huniv : ({i, j, a} : Finset (Fin 3)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_insert_of_notMem, hij, hi, hj])
    have he : nullVec (q i) + nullVec (q j) + nullVec (q a) = (m, 0) := by
      rw [add_assoc, ← Finset.sum_pair (f := fun l => nullVec (q l)) hj,
        ← Finset.sum_insert (f := fun l => nullVec (q l))
          (show i ∉ ({j, a} : Finset (Fin 3)) by simp [hij, hi]), huniv]
      exact htq
    have htime := congrArg Prod.fst he
    simp only [Prod.fst_add, nullVec] at htime
    have hsoftHalf : ‖q a‖ < m / 2 := by linarith only [htime, hqj i hi, hqj j hj]
    have hqsum := eq_sub_of_add_eq he
    rw [hqsum]
    simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, zero_sub,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    nlinarith only [mul_pos hm (sub_pos.mpr hsoftHalf)]
  have hin (i j : Fin 2) (hij : i ≠ j) :
      minkowski (nullVec (p i) + nullVec (p j)) (nullVec (p i) + nullVec (p j)) < 0 := by
    have huniv : ({i, j} : Finset (Fin 2)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_pair hij])
    rw [← Finset.sum_pair (f := fun l => nullVec (p l)) hij, huniv]
    change minkowski (total p) (total p) < 0
    rw [htp]
    simpa only [minkowski, inner_zero_left, add_zero, neg_mul] using
      neg_neg_of_pos (mul_pos hm hm)
  refine ⟨fun i => norm_pos_iff.mp (hpn i), fun j => norm_pos_iff.mp (hqn j), ?_⟩
  intro X hX
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hX
  rw [squareMass, Finset.sum_pair hxy]
  rcases x with i | i <;> rcases y with j | j
  · exact (hin i j (fun h => hxy (congrArg Sum.inl h))).ne
  · exact (hmix i j).ne'
  · rw [add_comm]
    exact (hmix j i).ne'
  · change minkowski (-nullVec (q i) + -nullVec (q j)) (-nullVec (q i) + -nullVec (q j)) ≠ 0
    rw [← neg_add, minkowski_neg_neg]
    exact (hout i j (fun h => hxy (congrArg Sum.inr h))).ne

/-- On the nonzero added marked window, the lab tree is a finite sum of rest
trees with uniformly bounded real spin coefficients. -/
theorem markedWindow_rest_expansion (A : CollisionData) (c : Constants)
    (pL : Shell 2) (qL : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hcon : total pL = total qL) (hm : 0 < invariantMass (total pL))
    (hn : markedWindow A c pL qL a ≠ 0) :
    let p : Shell 2 := fun l => (rest (total pL) (nullVec (pL l))).2
    let q : Shell 3 := fun l => (rest (total pL) (nullVec (qL l))).2
    ∃ (w : Fin 2 → Component → ℝ) (v : Fin 3 → Component → ℝ),
      (∀ l t, |w l t| ≤ 972) ∧ (∀ l t, |v l t| ≤ 972) ∧
      treeEntry c pL qL i j =
        ∑ i' : Spins 2, ∑ j' : Spins 3,
          ((∏ l, v l (j' l) : ℝ) : ℂ) * treeEntry c p q i' j' *
            ((∏ l, w l (i' l) : ℝ) : ℂ) := by
  obtain ⟨hp, hq, hmass⟩ := markedWindow_rest_regular A c pL qL a hcon hm hn
  let L := inverseBoost (pairBoost (total pL) (future_of_positive_mass pL hm))
  have hpL (l : Fin 2) : pL l ≠ 0 := by
    intro he
    exact hp l (show momentumMap L (pL l) = 0 by rw [he, momentumMap_zero])
  have hqL (l : Fin 3) : qL l ≠ 0 := by
    intro he
    exact hq l (show momentumMap L (qL l) = 0 by rw [he, momentumMap_zero])
  exact marked_tree_lorentz_expansion c L pL qL i j hpL hqL hcon hmass

/-- The actual added cutoff takes the same value in the common rest frame. -/
theorem markedWindow_eq_rest (A : CollisionData) (c : Constants)
    (pL : Shell 2) (qL : Shell 3) (a : Fin 3) (hm : 0 < invariantMass (total pL)) :
    let p : Shell 2 := fun l => (rest (total pL) (nullVec (pL l))).2
    let q : Shell 3 := fun l => (rest (total pL) (nullVec (qL l))).2
    markedWindow A c pL qL a = markedWindow A c p q a := by
  intro p q
  let P := total pL
  let m := invariantMass P
  have hP := future_of_positive_mass pL hm
  let L := inverseBoost (pairBoost P hP)
  have htp : total p = (m, 0) := (total_momentumMap L pL).trans (rest_totalMomentum P hP)
  have hp (l : Fin 2) : rest P (nullVec (pL l)) = nullVec (p l) := momentum_null L _
  have hq (l : Fin 3) : rest P (nullVec (qL l)) = nullVec (q l) := momentum_null L _
  have hmink := L.metric P (nullVec (qL a))
  change minkowski (rest P P) (rest P (nullVec (qL a))) = _ at hmink
  rw [rest_totalMomentum P hP, hq] at hmink
  unfold markedWindow
  dsimp only
  rw [htp, invariantMass_rest m hm.le, hmink]
  simp only [rest_at_rest m hm, ← hp, ← hq]
  rfl

private theorem norm_spinProduct {n : ℕ} (w : Fin n → Component → ℝ)
    (hw : ∀ l t, |w l t| ≤ 972) (i : Spins n) :
    ‖((∏ l, w l (i l) : ℝ) : ℂ)‖ ≤ (972 : ℝ) ^ n := by
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  calc
    (∏ l, |w l (i l)|) ≤ ∏ _ : Fin n, (972 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l _ => hw l (i l))
    _ = _ := by simp

/-- A bound for the cutoff-weighted tree on the entire conserving shell,
including the zero-window boundary. The multiplier is independent of the
total momentum and of the collision data. -/
theorem norm_markedWindow_tree_le_rest (A : CollisionData) (c : Constants)
    (pL : Shell 2) (qL : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hcon : total pL = total qL) (hm : 0 < invariantMass (total pL)) :
    let p : Shell 2 := fun l => (rest (total pL) (nullVec (pL l))).2
    let q : Shell 3 := fun l => (rest (total pL) (nullVec (qL l))).2
    ‖(markedWindow A c pL qL a : ℂ) * treeEntry c pL qL i j‖ ≤
      |markedWindow A c pL qL a| * ((972 : ℝ) ^ 5 *
        ∑ i' : Spins 2, ∑ j' : Spins 3, ‖treeEntry c p q i' j'‖) := by
  intro p q
  by_cases hn : markedWindow A c pL qL a = 0
  · simp [hn]
  obtain ⟨w, v, hw, hv, he⟩ := markedWindow_rest_expansion A c pL qL a i j hcon hm hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [he]
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => ?_))
  simp only [norm_mul]
  calc
    _ ≤ (972 : ℝ) ^ 3 * ‖treeEntry c p q i' j'‖ * (972 : ℝ) ^ 2 := by
      gcongr
      · exact norm_spinProduct v hv j'
      · exact norm_spinProduct w hw i'
    _ = _ := by ring

/-- The lab marked tree is bounded by a fixed multiplier times the sum of
the actual cutoff-weighted rest entries. -/
theorem norm_markedWindow_tree_le_rest_entries (A : CollisionData) (c : Constants)
    (pL : Shell 2) (qL : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hcon : total pL = total qL) (hm : 0 < invariantMass (total pL)) :
    let p : Shell 2 := fun l => (rest (total pL) (nullVec (pL l))).2
    let q : Shell 3 := fun l => (rest (total pL) (nullVec (qL l))).2
    ‖(markedWindow A c pL qL a : ℂ) * treeEntry c pL qL i j‖ ≤
      (972 : ℝ) ^ 5 * ∑ i' : Spins 2, ∑ j' : Spins 3,
        ‖(markedWindow A c p q a : ℂ) * treeEntry c p q i' j'‖ := by
  intro p q
  refine (norm_markedWindow_tree_le_rest A c pL qL a i j hcon hm).trans_eq ?_
  have hw : markedWindow A c pL qL a = markedWindow A c p q a :=
    markedWindow_eq_rest A c pL qL a hm
  rw [hw]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum]
  ring

end QG.Scalar.Scattering
