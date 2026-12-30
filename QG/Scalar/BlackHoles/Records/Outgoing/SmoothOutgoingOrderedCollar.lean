import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingLegCoordinates

/-! Isolate the unique measured pair in every ordered term of the
centered eight-leg packet. -/

noncomputable section

set_option maxHeartbeats 1500000

open Set Filter MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Canonical
open private unitBump orderedProfile orderedProfile_support legBump_smooth from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
open private frequency_scale pairPhysical cis_add from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine

private abbrev leftIndex (a : Fin 4) : Fin 8 := Fin.castAdd 4 a
private abbrev rightIndex (a : Fin 4) : Fin 8 := Fin.natAdd 4 a

private theorem left_ne_right (a d : Fin 4) : leftIndex a ≠ rightIndex d := by
  intro h
  have hv := congrArg Fin.val h
  change (a : ℕ) = 4 + (d : ℕ) at hv
  omega

private theorem measured_pair (i : Fin 8) (π : Equiv.Perm (Fin 8)) :
    ∃ a : Fin 4, π (leftIndex a) = i ∨ π (rightIndex a) = i := by
  have h := Fin.addCases (motive := fun j : Fin (4+4) =>
    ∃ a : Fin 4, leftIndex a = j ∨ rightIndex a = j)
    (fun a => ⟨a, Or.inl rfl⟩) (fun a => ⟨a, Or.inr rfl⟩) (π.symm i)
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.elim (fun e => Or.inl ((congrArg π e).trans (π.apply_symm_apply i)))
    (fun e => Or.inr ((congrArg π e).trans (π.apply_symm_apply i)))⟩

private theorem splice_other (i j : Fin 8) (h : j ≠ i) (q : Shell 7) (k : Space3) :
    splice i (k,q) j = splice i (0,q) j := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h
  rw [← hl, splice_succAbove, splice_succAbove]

private def factors (c : Constants) (m δ : ℝ) (k l : Space3) : ℝ :=
  legBump c m δ k * legBump c m δ l * pairMomentumBump c δ k l

private theorem factors_comm (c : Constants) (m δ : ℝ) (k l : Space3) :
    factors c m δ k l = factors c m δ l k := by
  simp only [factors, pairMomentumBump, add_comm k l, mul_comm (legBump c m δ k)]

private theorem bump_mem (z : ℝ) : unitBump z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem mul_le_one_real {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b ≤ 1) :
    a * b ≤ 1 := (mul_le_of_le_one_right ha hb).trans ha'

private theorem factors_mem (c : Constants) (m δ : ℝ) (k l : Space3) :
    factors c m δ k l ∈ Icc (0 : ℝ) 1 := by
  have f (z : Space3) : legBump c m δ z ∈ Icc (0 : ℝ) 1 := bump_mem _
  have g : pairMomentumBump c δ k l ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact ⟨mul_nonneg (mul_nonneg (f k).1 (f l).1) g.1,
    mul_le_one_real (mul_nonneg (f k).1 (f l).1) (mul_le_one_real (f k).1 (f k).2 (f l).2) g.2⟩

private def orderedLeg (c : Constants) (b : Radius) (m δ s : ℝ) (i : Fin 8)
    (π : Equiv.Perm (Fin 8)) (x : Space3) (q : Shell 7) (k : Space3) : ℂ :=
  cis (c.length * ⟪k,x⟫_ℝ + b.b * Body.energy c (splice i (k,q)) ^ 2 / 2) *
    (orderedProfile c m δ ((s⁻¹ • splice i (k,q)) ∘ π) : ℂ)

private theorem radial_of_ordered {c : Constants} {m δ : ℝ} (hδ : 0 < δ)
    {p : Shell 8} {π : Equiv.Perm (Fin 8)} (hp : orderedProfile c m δ (p ∘ π) ≠ 0)
    (i : Fin 8) : |frequency c (p i) - m / 8| < δ := by
  obtain ⟨a,h|h⟩ := measured_pair i π
  · simpa only [Function.comp_apply, h] using (orderedProfile_support hδ hp a).1
  · simpa only [Function.comp_apply, h] using (orderedProfile_support hδ hp a).2.1

private theorem ordered_factorization (c : Constants) (b : Radius) (m δ s : ℝ)
    (i : Fin 8) (π : Equiv.Perm (Fin 8)) (x : Space3) (q : Shell 7) :
    ∃ j : Fin 8, j ≠ i ∧ ∃ H ∈ Icc (0 : ℝ) 1, ∀ k,
      orderedLeg c b m δ s i π x q k = (H : ℂ) *
        pairPhysical c b x (splice i (0,q) j) (∑ l, frequency c (q l)) m δ s k := by
  obtain ⟨a,ha⟩ := measured_pair i π
  let j := if π (leftIndex a) = i then π (rightIndex a) else π (leftIndex a)
  have hne : π (leftIndex a) ≠ π (rightIndex a) := π.injective.ne (left_ne_right a a)
  have hj : j ≠ i := by
    unfold j
    split_ifs with h
    · exact h ▸ Ne.symm hne
    · exact h
  let t (k : Space3) (d : Fin 4) := factors c m δ
    (s⁻¹ • splice i (k,q) (π (leftIndex d))) (s⁻¹ • splice i (k,q) (π (rightIndex d)))
  let j₀ := splice i (0,q) j
  let S := ∑ l, frequency c (q l)
  let H := legBump c m δ (s⁻¹ • j₀) * ∏ d ∈ Finset.univ.erase a, t 0 d
  have hf (d : Fin 4) (k : Space3) : t k d ∈ Icc (0 : ℝ) 1 := factors_mem _ _ _ _ _
  have hl : legBump c m δ (s⁻¹ • j₀) ∈ Icc (0 : ℝ) 1 := bump_mem _
  have hn : ∀ d ∈ Finset.univ.erase a, 0 ≤ t 0 d := fun d _ => (hf d 0).1
  have hle : ∀ d ∈ Finset.univ.erase a, t 0 d ≤ 1 := fun d _ => (hf d 0).2
  refine ⟨j, hj, H, ⟨mul_nonneg hl.1 (Finset.prod_nonneg hn),
    mul_le_one_real hl.1 hl.2 (Finset.prod_le_one₀ hn hle)⟩, ?_⟩
  intro k
  have hrest (d : Fin 4) (hd : d ∈ Finset.univ.erase a) : t k d = t 0 d := by
    have hda := (Finset.mem_erase.mp hd).1
    have hleft : π (leftIndex d) ≠ i := by
      rcases ha with h | h
      · rw [← h]
        exact π.injective.ne ((Fin.castAdd_injective 4 4).ne hda)
      · rw [← h]
        exact π.injective.ne (left_ne_right d a)
    have hright : π (rightIndex d) ≠ i := by
      rcases ha with h | h
      · rw [← h]
        exact π.injective.ne (Ne.symm (left_ne_right a d))
      · rw [← h]
        apply π.injective.ne
        intro hh
        apply hda
        apply Fin.ext
        have hv := congrArg Fin.val hh
        change 4 + (d : ℕ) = 4 + (a : ℕ) at hv
        omega
    unfold t
    rw [splice_other i _ hleft, splice_other i _ hright]
  have hfirst : t k a = factors c m δ (s⁻¹ • k) (s⁻¹ • j₀) := by
    by_cases h : π (leftIndex a) = i
    · have hright : π (rightIndex a) = j := by simp [j,h]
      simp only [t, h, hright, splice_same, splice_other i j hj, j₀]
    · have hright := ha.resolve_left h
      have hleft : π (leftIndex a) = j := by simp [j,h]
      simp only [t, hleft, hright, splice_same, splice_other i j hj, j₀]
      exact factors_comm _ _ _ _ _
  have hp : orderedProfile c m δ ((s⁻¹ • splice i (k,q)) ∘ π) =
      (factors c m δ (s⁻¹ • k) (s⁻¹ • j₀)) * ∏ d ∈ Finset.univ.erase a, t 0 d := by
    change (∏ d, t k d) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hfirst, Finset.prod_congr rfl hrest]
  have hE : Body.energy c (splice i (k,q)) = frequency c k + S := by
    unfold Body.energy
    rw [Fin.sum_univ_succAbove _ i]
    simp only [splice_same, splice_succAbove, S]
  rw [orderedLeg, hp, hE]
  change _ = (H : ℂ) * pairPhysical c b x j₀ S m δ s k
  simp only [pairPhysical, H, factors, Complex.ofReal_mul]
  ring

private theorem radial_scaled {c : Constants} {m δ s : ℝ} (hs : 0 < s) {k : Space3}
    (hk : |frequency c (s⁻¹ • k) - m / 8| ≤ δ) :
    |frequency c k - s * (m / 8)| ≤ s * δ := by
  rw [frequency_scale c k (inv_nonneg.mpr hs.le)] at hk
  calc
    _ = |s * (s⁻¹ * frequency c k - m / 8)| := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    _ ≤ _ := by rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hk hs.le

private theorem base_energy_near {c : Constants} {m δ s : ℝ} {q : Shell 7} {j₀ : Space3}
    (hj : |frequency c j₀ - s * (m / 8)| ≤ s * δ)
    (hq : ∀ l, |frequency c (q l) - s * (m / 8)| ≤ s * δ) :
    |frequency c j₀ + ∑ l, frequency c (q l) - s*m| ≤ 8*(s*δ) := by
  have hsum : (∑ l : Fin 7, (frequency c (q l) - s * (m / 8))) =
      (∑ l : Fin 7, frequency c (q l)) - 7 * (s * (m / 8)) := by
    rw [Finset.sum_sub_distrib]
    simp
  have h := (Finset.abs_sum_le_sum_abs (fun l : Fin 7 => frequency c (q l) - s * (m / 8)) Finset.univ).trans
    (Finset.sum_le_sum fun l _ => hq l)
  rw [hsum] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  calc
    _ = |(frequency c j₀ - s * (m / 8)) + ((∑ l : Fin 7, frequency c (q l)) - 7 * (s * (m / 8)))| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem ordered_collar_bound (c : Constants) (b : Radius) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ {m δ s : ℝ}, 0 < m → 0 < δ → δ / m ≤ ζ →
      s ∈ Icc (1/2 : ℝ) 2 → |s - 1| ≤ 16 * δ / m →
      ∀ i π x q, η ≤ |‖x‖ / m - b.b| →
        ‖∫ k, orderedLeg c b m δ s i π x q k‖ ≤
          C * (s * δ / c.length) ^ 3 / (s * δ * (m + ‖x‖)) ^ n := by
  have hb : 0 < b.b := (by norm_num : (0 : ℝ) < 0.5364).trans_le b.shot.1.1.1
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨ζ, hζ, C, hC, hphysical⟩ := pair_physical_bound c b hη n
  let Z := min (ζ / 2) (min (1 / 32) (η / (64 * b.b)))
  refine ⟨Z, lt_min (by positivity) (lt_min (by norm_num) (by positivity)), C, hC, ?_⟩
  intro m δ s hm hδ hsmall hs hsclose i π x q hout
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 1/2).trans_le hs.1
  have hw : 0 < s*δ := mul_pos hs₀ hδ
  have hdsmall : δ ≤ m / 32 := by
    have hh := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [(div_le_iff₀ hm).mp hh]
  have hζ' : |s*δ/m| ≤ ζ := by
    rw [abs_of_pos (div_pos hw hm), mul_div_assoc]
    calc
      _ ≤ 2 * (δ/m) := mul_le_mul_of_nonneg_right hs.2 (div_nonneg hδ.le hm.le)
      _ ≤ _ := by linarith only [hsmall.trans (min_le_left _ _)]
  have hnorm₀ : 0 ≤ C * (s * δ / c.length) ^ 3 / (s * δ * (m + ‖x‖)) ^ n := by positivity
  by_cases H : ∃ k, orderedProfile c m δ ((s⁻¹ • splice i (k,q)) ∘ π) ≠ 0
  · obtain ⟨k,hk⟩ := H
    obtain ⟨j,hj,T,hT,ht⟩ := ordered_factorization c b m δ s i π x q
    let j₀ := splice i (0,q) j
    let E := ∑ l, frequency c (q l)
    have hrad (l : Fin 8) : |frequency c (splice i (k,q) l) - s * (m / 8)| ≤ s * δ :=
      radial_scaled hs₀ (by simpa only [Pi.smul_apply] using (radial_of_ordered hδ hk l).le)
    have hradj : |frequency c j₀ - s*(m/8)| ≤ s*δ := by
      simpa only [splice_other i j hj, j₀] using hrad j
    have hradq (l : Fin 7) : |frequency c (q l) - s*(m/8)| ≤ s*δ := by
      simpa only [splice_succAbove] using hrad (i.succAbove l)
    have hE : |frequency c j₀ + E - m| ≤ 32 * δ := by
      have hsc : |s*m-m| ≤ 16*δ := by
        rw [show s*m-m = (s-1)*m by ring, abs_mul, abs_of_pos hm, ← le_div_iff₀ hm]
        exact hsclose
      rw [show frequency c j₀ + E - m = (frequency c j₀ + E - s*m) + (s*m - m) by ring]
      apply (abs_add_le _ _).trans
      have hh := base_energy_near hradj hradq
      have hprod := mul_le_mul_of_nonneg_right hs.2 hδ.le
      dsimp [E]
      linarith only [hh, hsc, hprod]
    have hpos (p : Space3) : 0 ≤ frequency c p := mul_nonneg hc.le (norm_nonneg _)
    have hE₀ : 0 ≤ frequency c j₀ + E := add_nonneg (hpos _) (Finset.sum_nonneg fun _ _ => hpos _)
    have hE₁ : frequency c j₀ + E ≤ 2*m := by linarith [(abs_le.mp hE).2]
    have hclose : b.b * |frequency c j₀ + E - m| ≤ η*m/2 := by
      have he : 64 * b.b * δ ≤ η*m := by
        have ht' := (div_le_iff₀ hm).mp (show δ / m ≤ η / (64*b.b) from
          hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
        field_simp at ht'
        nlinarith only [ht']
      nlinarith only [mul_le_mul_of_nonneg_left hE hb.le, he]
    have hP : ‖-(m⁻¹ • (c.length • j₀))‖ ∈ Icc (1/32 : ℝ) 1 := by
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
        Real.norm_of_nonneg hc.le, ← frequency, ← div_eq_inv_mul]
      refine ⟨(le_div_iff₀ hm).mpr ?_, (div_le_iff₀ hm).mpr ?_⟩
      · have hh := mul_le_mul_of_nonneg_left
          (show m/16 ≤ m/8 - δ by linarith) hs₀.le
        have hlow := mul_le_mul_of_nonneg_right hs.1 (show 0 ≤ m/16 by positivity)
        linarith only [(abs_le.mp hradj).1, hh, hlow]
      · have hh := mul_le_mul_of_nonneg_left
          (show m/8 + δ ≤ m/4 by linarith) hs₀.le
        have hup := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ m/4 by positivity)
        nlinarith only [(abs_le.mp hradj).2, hh, hup, hm]
    simp_rw [ht, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hT.2).trans
      (hphysical hm hδ hs₀ hζ' hP hradj hE₀ hE₁ hclose hout)
  · have he : (∫ k, orderedLeg c b m δ s i π x q k) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with k
      have hz : orderedProfile c m δ ((s⁻¹ • splice i (k,q)) ∘ π) = 0 :=
        not_ne_iff.mp (fun hh => H ⟨k,hh⟩)
      simp [orderedLeg, hz]
    rw [he, norm_zero]
    exact hnorm₀

end QG.Scalar.Records.SmoothOutgoingHard
