import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandDistance

/-! The two last-slot coordinates extend to the zero-mark chart. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.ActiveBands Canonical.HardShift

open private commonDirection_dilate from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandDistance
open private hardPairs_nonempty from QG.Canonical.ActiveBands
open private continuousAt_rest_joint continuousAt_unitDirection_of_ne_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private rest_null_spatial_ne_zero from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private hardShift_direction_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
open private recoil_nullVec_zero timelike_pair_leg_ne_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
open private direction_opposite from QG.Scalar.Scattering.Collision.Angular.PairAngles
open private directionFactor nullDifferenceMass minkowski_neg_neg
  from QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame

private theorem total_snoc_zero (y : Shell 2) :
    total (Fin.snoc y (0 : Space3)) = total y := by
  rw [total_shell_snoc, recoil_nullVec_zero, add_zero]

private theorem direction_snoc_zero (y : Shell 2) (hy : total y ∈ futureCone) :
    direction (Fin.snoc y (0 : Space3)) = commonDirection (total y) (y 0) := by
  have hlast : Fin.snoc (α := fun _ : Fin 3 => Space3) y 0 2 = 0 := Fin.snoc_last (α := fun _ : Fin 3 => Space3) (n := 2) 0 y
  have hfirst : Fin.snoc (α := fun _ : Fin 3 => Space3) y 0 0 = y 0 := Fin.snoc_apply_zero (α := fun _ : Fin 3 => Space3) (n := 2) 0 y
  simp only [direction, recoil, commonDirection, total_snoc_zero, hlast, hfirst, recoil_nullVec_zero,
    sub_zero, rest_totalMomentum _ hy, rest_at_rest _ (invariantMass_pos_of_future _ hy)]

private theorem originalCos_last_eq {p : Shell 2} {q : Shell 3}
    (h : total p = total q) :
    originalCos p q 2 = ⟪commonDirection (total p) (p 0), direction q⟫_ℝ := by
  change ⟪commonDirection (total p) (p 0),
    unitDirection (rest (rest (total p) (total p - nullVec (q 2)))
      (rest (total p) (nullVec (q 0)))).2⟫_ℝ = _
  have hout : unitDirection (rest (rest (total p) (total p - nullVec (q 2)))
      (rest (total p) (nullVec (q 0)))).2 = direction q := by
    rw [h]
    rfl
  rw [hout]

private theorem bandLimit_tendsto_rest {ι : Type*} {d : Filter ι} {P Q : ι → Four}
    {P₀ Q₀ : Four} (hP₀ : P₀ ∈ futureCone) (hP : Tendsto P d (𝓝 P₀))
    (hQ : Tendsto Q d (𝓝 Q₀)) :
    Tendsto (fun n => rest (P n) (Q n)) d (𝓝 (rest P₀ Q₀)) :=
  (continuousAt_rest_joint hP₀ Q₀).tendsto.comp (hP.prodMk_nhds hQ)

private theorem bandLimit_tendsto_direction {ι : Type*} {d : Filter ι}
    {P : ι → Four} {k : ι → Space3} {P₀ : Four} {k₀ : Space3} (hP₀ : P₀ ∈ futureCone)
    (hk₀ : k₀ ≠ 0) (hP : Tendsto P d (𝓝 P₀)) (hk : Tendsto k d (𝓝 k₀)) :
    Tendsto (fun n => commonDirection (P n) (k n)) d (𝓝 (commonDirection P₀ k₀)) := by
  have hnull : Continuous nullVec := by unfold nullVec; fun_prop
  have hr := bandLimit_tendsto_rest hP₀ hP (hnull.continuousAt.tendsto.comp hk)
  exact (continuousAt_unitDirection_of_ne_zero (rest_null_spatial_ne_zero hP₀ hk₀)).tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp hr)

set_option maxHeartbeats 700000 in
/-- Along conserving packets approaching a timelike pair with zero mark,
positive common dilations preserve the limiting band coordinate. -/
theorem softBandDistance_limit {ι : Type*} {d : Filter ι} {p : ι → Shell 2} {q : ι → Shell 3}
    {a : ι → ℝ} {x y : Shell 2} (h : total x = total y) (hP : total x ∈ futureCone)
    (orig : Bool) (hp : Tendsto p d (𝓝 x)) (hq : Tendsto q d (𝓝 (Fin.snoc y (0 : Space3))))
    (hcon : ∀ᶠ n in d, total (p n) = total (q n)) (ha : ∀ᶠ n in d, 0 < a n) :
    Tendsto (fun n => markDistance orig (a n • p n) (a n • q n) 2) d
      (𝓝 (markDistance orig x (Fin.snoc y 0) 2)) := by
  let y₀ : Shell 3 := Fin.snoc y 0
  have hy : total y ∈ futureCone := h ▸ hP
  have htotal (m : ℕ) : Continuous (total (n := m)) := by unfold total nullVec; fun_prop
  have hpt : Tendsto (fun n => total (p n)) d (𝓝 (total x)) :=
    (htotal 2).continuousAt.tendsto.comp hp
  have hqt : Tendsto (fun n => total (q n)) d (𝓝 (total y)) := by
    have ht : Tendsto (fun n => total (q n)) d (𝓝 (total (Fin.snoc y (0 : Space3)))) :=
      (htotal 3).continuousAt.tendsto.comp hq
    rwa [total_snoc_zero] at ht
  have hqco (j : Fin 3) : Tendsto (fun n => q n j) d (𝓝 (y₀ j)) := tendsto_pi_nhds.mp hq j
  have hnull : Continuous nullVec := by unfold nullVec; fun_prop
  have hcomplement : Tendsto (fun n => total (q n) - nullVec (q n 2)) d (𝓝 (total y)) := by
    have hlast : y₀ 2 = 0 := Fin.snoc_last (α := fun _ : Fin 3 => Space3) (n := 2) 0 y
    simpa only [Function.comp_apply, hlast, recoil_nullVec_zero, sub_zero] using
      hqt.sub (hnull.continuousAt.tendsto.comp (hqco 2))
  have hscaled : (fun n => markDistance orig (p n) (q n) 2) =ᶠ[d]
      (fun n => markDistance orig (a n • p n) (a n • q n) 2) := by
    filter_upwards [ha, hcon, hqt.eventually (isOpen_futureCone.mem_nhds hy),
      hcomplement.eventually (isOpen_futureCone.mem_nhds hy)] with n han hcn hqn hqcn
    cases orig
    · simp only [markDistance, Bool.false_eq_true, ↓reduceIte, hardDistance, hardGap,
        total_smul _ han.le, Pi.smul_apply, commonDirection_dilate han]
    · have hsc : total (a n • p n) = total (a n • q n) := by
        rw [total_smul _ han.le, total_smul _ han.le, hcn]
      simp only [markDistance, ↓reduceIte, originalDistance, originalCos_last_eq hcn,
        originalCos_last_eq hsc, hardShift_direction_smul han (q n) hqn hqcn,
        total_smul _ han.le, Pi.smul_apply, commonDirection_dilate han]
  apply Tendsto.congr' hscaled
  cases orig
  · let f (ij : Fin 2 × Fin 3) (n : ι) : ℝ := 2 * hardGap (p n) (q n) ij.1 ij.2
    let g (ij : Fin 2 × Fin 3) : ℝ := 2 * hardGap x y₀ ij.1 ij.2
    change Tendsto (fun n => (hardPairs 2).inf' (hardPairs_nonempty 2) (fun ij => f ij n)) d
      (𝓝 ((hardPairs 2).inf' (hardPairs_nonempty 2) g))
    refine Tendsto.finset_inf'_nhds_apply (L := ℝ) (f := f) (g := g) (hardPairs_nonempty 2) ?_
    intro ij hij
    have hj : ij.2 ≠ 2 := (Finset.mem_erase.mp (Finset.mem_product.mp hij).2).1
    obtain ⟨j, hj'⟩ := Fin.eq_castSucc_of_ne_last (n := 2) hj
    have hyj : y₀ ij.2 ≠ 0 := by
      rw [← hj', show y₀ j.castSucc = y j from
        Fin.snoc_castSucc (α := fun _ : Fin 3 => Space3) (n := 2) 0 y j]
      exact timelike_pair_leg_ne_zero y hy j
    have hpi : Tendsto (fun n => p n ij.1) d (𝓝 (x ij.1)) := tendsto_pi_nhds.mp hp ij.1
    have hIn := bandLimit_tendsto_direction hP (timelike_pair_leg_ne_zero x hP ij.1) hpt hpi
    have hOut := bandLimit_tendsto_direction hP hyj hpt (hqco ij.2)
    exact (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hIn.inner hOut))
  · have hm := invariantMass_pos_of_future (total y) hy
    have hR := bandLimit_tendsto_rest hy hqt hcomplement
    rw [rest_totalMomentum _ hy] at hR
    have hRestCone : (invariantMass (total y), (0 : Space3)) ∈ futureCone := by
      change ‖(0 : Space3)‖ < invariantMass (total y)
      rwa [norm_zero]
    have hfirst : y₀ 0 = y 0 := Fin.snoc_apply_zero (α := fun _ : Fin 3 => Space3) (n := 2) 0 y
    have hInnerRest := bandLimit_tendsto_rest hy hqt (hnull.continuousAt.tendsto.comp (hqco 0))
    rw [hfirst] at hInnerRest
    have hAxis := bandLimit_tendsto_rest hRestCone hR hInnerRest
    rw [rest_at_rest _ hm] at hAxis
    have rne := rest_null_spatial_ne_zero hy (timelike_pair_leg_ne_zero y hy 0)
    have hDir : Tendsto (fun n => direction (q n)) d (𝓝 (direction y₀)) := by
      rw [show direction y₀ = commonDirection (total y) (y 0) from direction_snoc_zero y hy]
      exact (continuousAt_unitDirection_of_ne_zero rne).tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hAxis)
    have hIn := bandLimit_tendsto_direction hP (timelike_pair_leg_ne_zero x hP 0) hpt
      (tendsto_pi_nhds.mp hp 0)
    have hcos : Tendsto
        (fun n => 1 - ⟪commonDirection (total (p n)) (p n 0), direction (q n)⟫_ℝ ^ 2) d
        (𝓝 (1 - ⟪commonDirection (total x) (x 0), direction y₀⟫_ℝ ^ 2)) :=
      tendsto_const_nhds.sub ((hIn.inner hDir).pow 2)
    have h0 : total x = total y₀ := by rw [total_snoc_zero, h]
    change Tendsto (fun n => originalDistance (p n) (q n) 2) d (𝓝 (originalDistance x y₀ 2))
    rw [originalDistance, originalCos_last_eq h0]
    apply hcos.congr'
    filter_upwards [hcon] with n hn
    rw [originalDistance, originalCos_last_eq hn]

private theorem pairDirection_eq {p : Shell 2} {P : Four} {u : Angle} (hP : P ∈ futureCone)
    (hp : p = boostedRestPair P u) (i : Fin 2) :
    commonDirection P (p i) = if i = 0 then u.val else -u.val := by
  rw [hp, commonDirection, rest_boostedRestPair_spatial _ hP,
    direction_opposite _ (invariantMass_pos_of_future _ hP)]

private theorem twoLeg_square_ne_zero (p : Shell 2) (hp : total p ∈ futureCone)
    {i j : Fin 2} (hij : i ≠ j) :
    minkowski (nullVec (p i) + nullVec (p j)) (nullVec (p i) + nullVec (p j)) ≠ 0 := by
  have hpair : ({i, j} : Finset (Fin 2)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [Finset.card_pair hij])
  rw [← Finset.sum_pair (f := fun l => nullVec (p l)) hij, hpair]
  change minkowski (total p) (total p) ≠ 0
  exact fun hz => (Real.sqrt_pos.mp (invariantMass_pos_of_future _ hp)).ne' (by rw [hz, neg_zero])

private theorem mixedLeg_square_ne_zero {x y : Shell 2} (hP : total x ∈ futureCone)
    (hy : total y ∈ futureCone) (i j : Fin 2)
    (hgap : 0 < hardGap x (Fin.snoc y 0) i j.castSucc) :
    minkowski (nullVec (x i) - nullVec (y j)) (nullVec (x i) - nullVec (y j)) ≠ 0 := by
  let L := inverseBoost (pairBoost (total x) hP)
  rw [nullDifferenceMass, ← L.metric (nullVec (x i)) (nullVec (y j)), momentum_null,
    momentum_null, directionFactor]
  change -(2 * -(‖momentumMap L (x i)‖ * ‖momentumMap L (y j)‖ *
    (1 - ⟪commonDirection (total x) (x i), commonDirection (total x) (y j)⟫_ℝ))) ≠ 0
  have hn : 0 < 1 - ⟪commonDirection (total x) (x i), commonDirection (total x) (y j)⟫_ℝ := by
    simpa only [hardGap, Fin.snoc_castSucc] using hgap
  have hx := norm_pos_iff.mpr (momentum_ne_zero L (timelike_pair_leg_ne_zero x hP i))
  have hy' := norm_pos_iff.mpr (momentum_ne_zero L (timelike_pair_leg_ne_zero y hy j))
  simpa only [mul_neg, neg_neg] using
    (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos (mul_pos hx hy') hn)).ne'

/-- At a matched timelike pair with zero mark, either positive band
coordinate is sufficient to make the singleton supports hard. -/
theorem softBandDistance_hard {x y : Shell 2} (h : total x = total y)
    (hP : total x ∈ futureCone) (orig : Bool)
    (hpos : 0 < markDistance orig x (Fin.snoc y 0) 2) : Hard {x} {y} := by
  classical
  have hy : total y ∈ futureCone := h ▸ hP
  let y₀ : Shell 3 := Fin.snoc y 0
  obtain ⟨u, hu⟩ := pair_has_restAngle x hP
  obtain ⟨v, hv⟩ := pair_has_restAngle y hy
  have hv' : y = boostedRestPair (total x) v := hv.trans (congrArg (fun P => boostedRestPair P v) h.symm)
  let b := ⟪u.val, v.val⟫_ℝ
  have hAxis (i j : Fin 2) :
      hardGap x y₀ i j.castSucc = if i = j then 1 - b else 1 + b := by
    unfold hardGap
    rw [show y₀ j.castSucc = y j from Fin.snoc_castSucc (α := fun _ : Fin 3 => Space3) (n := 2) 0 y j, pairDirection_eq hP hu,
      pairDirection_eq hP hv']
    fin_cases i <;> fin_cases j <;> norm_num [b, inner_neg_left, inner_neg_right]
  have hBetween : 0 < 1 - b ∧ 0 < 1 + b := by
    cases orig
    · have hmem₀ : ((0, 0) : Fin 2 × Fin 3) ∈ hardPairs 2 := by decide
      have hmem₁ : ((1, 0) : Fin 2 × Fin 3) ∈ hardPairs 2 := by decide
      have h₀ : hardDistance x y₀ 2 ≤ 2 * hardGap x y₀ 0 ((0 : Fin 2).castSucc) :=
        Finset.inf'_le _ hmem₀
      have h₁ : hardDistance x y₀ 2 ≤ 2 * hardGap x y₀ 1 ((0 : Fin 2).castSucc) :=
        Finset.inf'_le _ hmem₁
      change 0 < hardDistance x y₀ 2 at hpos
      rw [hAxis, ite_eq_left rfl] at h₀
      rw [hAxis, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h₁
      exact ⟨by linarith only [hpos, h₀], by linarith only [hpos, h₁]⟩
    · change 0 < 1 - originalCos x y₀ 2 ^ 2 at hpos
      have h0 : total x = total y₀ := by rw [total_snoc_zero, h]
      have hdir : direction y₀ = commonDirection (total y) (y 0) := direction_snoc_zero y hy
      rw [originalCos_last_eq h0, hdir, pairDirection_eq hy hv, pairDirection_eq hP hu] at hpos
      change 0 < 1 - b ^ 2 at hpos
      have hb : b ^ 2 < 1 ^ 2 := by linarith
      have habs : |b| < 1 := by rwa [← sq_abs b, sq_lt_sq₀ (abs_nonneg _) zero_le_one] at hb
      obtain ⟨hl, hr⟩ := abs_lt.mp habs
      exact ⟨by linarith only [hr], by linarith only [hl]⟩
  have hGaps (i j : Fin 2) : 0 < hardGap x y₀ i j.castSucc := by
    rw [hAxis]
    split
    · exact hBetween.1
    · exact hBetween.2
  have hSquare (B : Finset (PairIndex 2 2)) (hB : B ∈ internal (PairIndex 2 2)) :
      squareMass (signedLegs x y) B ≠ 0 := by
    have hcard : B.card = 2 := by
      have hB' : 2 ≤ B.card ∧ B.card + 2 ≤ 4 := by simpa [internal, Fintype.card_sum] using hB
      omega
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [squareMass, Finset.sum_pair hij]
    rcases i with i | i <;> rcases j with j | j
    · exact twoLeg_square_ne_zero x hP (fun he => hij (congrArg Sum.inl he))
    · exact mixedLeg_square_ne_zero hP hy i j (hGaps i j)
    · rw [add_comm]
      exact mixedLeg_square_ne_zero hP hy j i (hGaps j i)
    · change minkowski (-nullVec (y i) + -nullVec (y j)) (-nullVec (y i) + -nullVec (y j)) ≠ 0
      rw [← neg_add, minkowski_neg_neg]
      exact twoLeg_square_ne_zero y hy (fun he => hij (congrArg Sum.inr he))
  let m := invariantMass (total x)
  let F := insert m ((Finset.univ.image (fun i => ‖x i‖)) ∪
    (Finset.univ.image (fun j => ‖y j‖)) ∪
    ((internal (PairIndex 2 2)).image fun B => |squareMass (signedLegs x y) B|))
  have hF : F.Nonempty := ⟨m, Finset.mem_insert_self _ _⟩
  let δ := F.min' hF
  have hδ : 0 < δ := by
    have hm : δ ∈ F := F.min'_mem hF
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hm
    rcases hm with hm | ((⟨i, _, hi⟩ | ⟨j, _, hj⟩) | ⟨B, hB, hB'⟩)
    · rw [hm]
      exact invariantMass_pos_of_future _ hP
    · rw [← hi]
      exact norm_pos_iff.mpr (timelike_pair_leg_ne_zero x hP i)
    · rw [← hj]
      exact norm_pos_iff.mpr (timelike_pair_leg_ne_zero y hy j)
    · rw [← hB']
      exact abs_pos.mpr (hSquare B hB)
  have hδm : δ ≤ m := F.min'_le _ (Finset.mem_insert_self _ _)
  have hδmy : δ ≤ invariantMass (total y) := by
    rw [← h]
    exact hδm
  refine ⟨isCompact_singleton, isCompact_singleton, δ, hδ, ?_, ?_, ?_⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨fun i => F.min'_le _ (by simp [F]), hδm⟩
  · intro q hq
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact ⟨fun j => F.min'_le _ (by simp [F]), hδmy⟩
  · intro p hp q hq _ B hB
    obtain rfl := Set.mem_singleton_iff.mp hp
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hB)))

end QG.Scalar.Scattering
