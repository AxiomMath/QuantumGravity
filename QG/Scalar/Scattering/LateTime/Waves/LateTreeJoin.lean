import QG.Scalar.Scattering.LateTime.Waves.LateTreeProfile

/-! Pointwise box and profile bounds for a chronological contraction. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson

private theorem lateTreeJoin_momentum_lip {m : ℕ} (k l : Shell (m+1)) (p q : Space3) :
    ‖((p,k 0 - p) : Space3 × Space3) - (q,l 0 - q)‖ ≤ ‖k - l‖ + ‖p - q‖ ∧
    ‖fastTreeDaughters k p - fastTreeDaughters l q‖ ≤ ‖k - l‖ + ‖p - q‖ := by
  have hp : ‖p - q‖ ≤ ‖k - l‖ + ‖p - q‖ := le_add_of_nonneg_left (norm_nonneg _)
  have hq : ‖(k 0 - p) - (l 0 - q)‖ ≤ ‖k - l‖ + ‖p - q‖ := by
    rw [show (k 0 - p) - (l 0 - q) = (k 0 - l 0) - (p - q) by abel]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_le_pi_norm (k - l) 0) _)
  refine ⟨?_, ?_⟩
  · rw [Prod.norm_def]
    exact max_le hp hq
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro a
    refine Fin.cases hp (fun b => Fin.cases hq (fun j => ?_) b) a
    change ‖k j.succ - l j.succ‖ ≤ _
    exact (norm_le_pi_norm (k - l) j.succ).trans (le_add_of_nonneg_right (norm_nonneg _))

private theorem lateTreeJoin_integral_bound {f : Space3 → ℂ} {M : ℝ}
    (hSize : ∀ p, ‖f p‖ ≤ M) (hSupport : ∀ p, 1 < ‖p‖ → f p = 0) :
    ‖∫ p, f p‖ ≤ (volume : Measure Space3).real (Metric.closedBall 0 1) * M := by
  let U := Metric.closedBall (0 : Space3) 1
  have hZero : ∀ᵐ p ∂volume, p ∉ U → f p = 0 := by
    refine .of_forall fun p hp => hSupport p (lt_of_not_ge ?_)
    exact fun h => hp (mem_closedBall_zero_iff.mpr h)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hZero]
  have hInt : IntegrableOn (fun _ : Space3 => M) U volume := integrableOn_const measure_closedBall_lt_top.ne
  exact (norm_integral_le_of_norm_le hInt (.of_forall hSize)).trans_eq (by
    rw [setIntegral_const, smul_eq_mul])

private theorem lateTreeJoin_spin_sum {f : Component → Component → ℂ} {A : ℝ}
    (h : ∀ x y, ‖f x y‖ ≤ A) :
    ‖∑ x : Component, ∑ y : Component, f x y‖ ≤ (Fintype.card Component : ℝ)^2 * A := by
  calc
    _ ≤ ∑ _x : Component, ∑ _y : Component, A :=
      norm_sum_le_of_le _ (fun x _ => norm_sum_le_of_le _ (fun y _ => h x y))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The joined amplitude retains a hard box and inherits Lipschitz regularity
when the incoming profile has it. The bound is uniform in the spectator count. -/
theorem late_tree_join : ∃ C ≥ (0 : ℝ), ∀ {m : ℕ} {K : FastTreeKernel} {δ B D : ℝ},
    δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ B → 0 ≤ D → LateTreeRow K δ B → ∀ {u : Sector (m+2)},
      LateTreeBox u δ D →
      LateTreeBox (fastTreeJoin K u) (δ^2/16) (C*B*D) ∧
      (∀ k i, fastTreeJoin K u k i ≠ 0 → ∃ p j, u (fastTreeDaughters k p) j ≠ 0) ∧
      (LateTreeProfile u δ D → LateTreeProfile (fastTreeJoin K u) (δ^2/16) (C*B*D) ∧
        ∀ i x y k, let F := lateJoinEntry K u i x y k
          (∀ p, ‖F p‖ ≤ C*B*D) ∧
          (∀ p q, ‖F p - F q‖ ≤ C*B*D*‖p-q‖) ∧
          (∀ p, 1 < ‖p‖ → F p = 0)) := by
  let V := (volume : Measure Space3).real (Metric.closedBall 0 1)
  let S := (Fintype.card Component : ℝ)^2 * V
  let C := 2 + 2 * S
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro m K δ B D hδ hB hD hRow u hBox
  let F := lateJoinEntry K u
  let v (i : Spins (m+1)) (x y : Component) (k : Shell (m+1)) (p : Space3) :=
    u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))
  let Q := C*B*D
  have hBD : 0 ≤ B*D := mul_nonneg hB hD
  have hPrice : 2*B*D ≤ Q := by
    rw [show 2*B*D = 2*(B*D) by ring, show Q = C*(B*D) by dsimp only [Q]; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hS)) hBD
  have hPriceSum : S*(2*B*D) ≤ Q := by
    rw [show S*(2*B*D) = (2*S)*(B*D) by ring, show Q = C*(B*D) by dsimp only [Q]; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hBD
  have hLegPrice : δ^2/16 ≤ δ := by
    have hδ₂ : δ^2 ≤ δ := pow_le_of_le_one hδ.1.le hδ.2 (by decide : 2 ≠ 0)
    linarith only [hδ₂, hδ.1]
  have hValue (i x y k p) : F i x y k p = conj (K x y (i 0) (p,k 0-p)) * v i x y k p := rfl
  have hHard {i x y k p} (hv : v i x y k p ≠ 0) : δ ≤ ‖planeTriple (p,k 0-p)‖ :=
    (hBox.support _ _ hv 0).1.trans (norm_le_pi_norm (planeTriple (p,k 0-p)) (0 : Fin 3))
  have hEntrySize (i x y k p) : ‖F i x y k p‖ ≤ B*D := by
    rw [hValue]
    by_cases hv : v i x y k p = 0
    · rwa [hv, mul_zero, norm_zero]
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hRow.size _ _ _ _ (hHard hv)) (hBox.size _ _) (norm_nonneg _) hB
  have hEntrySupport (i x y k p) (hp : 1 < ‖p‖) : F i x y k p = 0 := by
    rw [hValue]
    have hv : v i x y k p = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hBox.support _ _ hn 0).2) hp
    rw [hv, mul_zero]
  have hJoin (k i) : fastTreeJoin K u k i = ∑ x : Component, ∑ y : Component, ∫ p, F i x y k p := rfl
  have hWitness (k i) (hn : fastTreeJoin K u k i ≠ 0) : ∃ x y p, F i x y k p ≠ 0 := by
    by_contra! h
    apply hn
    rw [hJoin]
    exact Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => by
      simp only [h x y, integral_zero]))
  have hFactors {i x y k p} (hn : F i x y k p ≠ 0) :
      K x y (i 0) (p,k 0-p) ≠ 0 ∧ v i x y k p ≠ 0 := by
    rw [hValue] at hn
    exact ⟨fun h => hn (by rw [h, map_zero, zero_mul]), (mul_ne_zero_iff.mp hn).2⟩
  have hJoinedBox : LateTreeBox (fastTreeJoin K u) (δ^2/16) Q := by
    constructor
    · intro k i
      rw [hJoin]
      calc
        _ ≤ (Fintype.card Component : ℝ)^2 * (V*(B*D)) :=
          lateTreeJoin_spin_sum (fun x y => lateTreeJoin_integral_bound (hEntrySize i x y k)
            (hEntrySupport i x y k))
        _ = S*(B*D) := by dsimp only [S]; ring
        _ ≤ S*(2*B*D) := mul_le_mul_of_nonneg_left (by nlinarith only [hBD]) hS
        _ ≤ Q := hPriceSum
    · intro k i hn a
      obtain ⟨x, y, p, hF⟩ := hWitness k i hn
      obtain ⟨hK, hv⟩ := hFactors hF
      refine Fin.cases ?_ (fun j => ?_) a
      · have h := hRow.support _ _ _ _ (hHard hv) hK 2
        change ‖-p - (k 0 - p)‖ ∈ Icc (δ^2/16) 1 at h
        rwa [show -p - (k 0 - p) = -(k 0) by abel, norm_neg] at h
      · have h := hBox.support _ _ hv j.succ.succ
        exact ⟨hLegPrice.trans h.1, h.2⟩
  refine ⟨hJoinedBox, ?_, ?_⟩
  · intro k i hn
    obtain ⟨x, y, p, hF⟩ := hWitness k i hn
    exact ⟨p, _, (hFactors hF).2⟩
  intro hProfile
  have hEntryLip (i x y k l p q) :
      ‖F i x y k p - F i x y l q‖ ≤ 2*B*D*(‖k-l‖ + ‖p-q‖) := by
    let a := K x y (i 0) (p,k 0-p)
    let b := K x y (i 0) (q,l 0-q)
    let r := v i x y k p
    let s := v i x y l q
    let E := ‖k-l‖ + ‖p-q‖
    have hE : 0 ≤ E := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hLipU : ‖r-s‖ ≤ D*E := (hProfile.lip _ _ _).trans
      (mul_le_mul_of_nonneg_left (lateTreeJoin_momentum_lip k l p q).2 hD)
    have hOne {z w : ℂ} (hz : z ≠ 0 → ‖w‖ ≤ B) (hLip : ‖z‖ ≤ D*E) :
        ‖conj w * z‖ ≤ 2*B*D*E := by
      by_cases h : z = 0
      · simp only [h, mul_zero, norm_zero]
        positivity
      rw [norm_mul, Complex.norm_conj]
      calc
        _ ≤ B*(D*E) := mul_le_mul (hz h) hLip (norm_nonneg _) hB
        _ ≤ _ := by nlinarith only [mul_nonneg hBD hE]
    change ‖conj a*r - conj b*s‖ ≤ 2*B*D*E
    by_cases hs : s = 0
    · rw [hs, mul_zero, sub_zero]
      exact hOne (fun hr => hRow.size _ _ _ _ (hHard hr)) (by simpa only [hs, sub_zero] using hLipU)
    have hb : ‖b‖ ≤ B := hRow.size _ _ _ _ (hHard hs)
    by_cases hr : r = 0
    · rw [hr, mul_zero, zero_sub, norm_neg]
      exact hOne (fun _ => hb) (by simpa only [hr, zero_sub, norm_neg] using hLipU)
    have ha : ‖a‖ ≤ B := hRow.size _ _ _ _ (hHard hr)
    have hLipK : ‖a-b‖ ≤ B*E :=
      (hRow.lip _ _ _ _ _ (hHard hr) (hHard hs)).trans
        (mul_le_mul_of_nonneg_left (lateTreeJoin_momentum_lip k l p q).1 hB)
    rw [show conj a*r - conj b*s = conj a * (r-s) + conj (a-b) * s by rw [map_sub]; ring]
    calc
      _ ≤ ‖conj a * (r-s)‖ + ‖conj (a-b) * s‖ := norm_add_le _ _
      _ ≤ B*(D*E) + (B*E)*D := by
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        exact add_le_add (mul_le_mul ha hLipU (norm_nonneg _) hB)
          (mul_le_mul hLipK (hBox.size _ _) (norm_nonneg _) (mul_nonneg hB hE))
      _ = _ := by ring
  have hLocalLip (i x y k p q) : ‖F i x y k p - F i x y k q‖ ≤ 2*B*D*‖p-q‖ := by
    simpa only [sub_self, norm_zero, zero_add] using hEntryLip i x y k k p q
  have hIntegrable (i x y k) : Integrable (F i x y k) := by
    have hL : LipschitzWith ⟨2*B*D, by positivity⟩ (F i x y k) :=
      LipschitzWith.of_dist_le_mul fun p q => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hLocalLip i x y k p q
    have hSupp : HasCompactSupport (F i x y k) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 1) (fun p hp =>
        hEntrySupport i x y k p (lt_of_not_ge (fun h => hp (mem_closedBall_zero_iff.mpr h))))
    exact hL.continuous.integrable_of_hasCompactSupport hSupp
  refine ⟨⟨hJoinedBox, ?_⟩, ?_⟩
  · intro k l i
    rw [hJoin, hJoin, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ (Fintype.card Component : ℝ)^2 * (V*(2*B*D*‖k-l‖)) := by
        refine lateTreeJoin_spin_sum fun x y => ?_
        rw [← integral_sub (hIntegrable i x y k) (hIntegrable i x y l)]
        refine lateTreeJoin_integral_bound (fun p => ?_) (fun p hp => ?_)
        · simpa only [sub_self, norm_zero, add_zero] using hEntryLip i x y k l p p
        · rw [hEntrySupport i x y k p hp, hEntrySupport i x y l p hp, sub_zero]
      _ = (S*(2*B*D))*‖k-l‖ := by dsimp only [S]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPriceSum (norm_nonneg _)
  · intro i x y k
    refine ⟨fun p => (hEntrySize i x y k p).trans (le_trans ?_ hPrice),
      fun p q => (hLocalLip i x y k p q).trans (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)),
      hEntrySupport i x y k⟩
    nlinarith only [hBD]

end QG.Scalar.Scattering
