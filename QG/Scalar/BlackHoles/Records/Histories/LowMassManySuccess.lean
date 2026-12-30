import QG.Scalar.BlackHoles.Records.Histories.LowMassBandSuccess
import QG.Scalar.BlackHoles.Records.Histories.ThermalContactLaw

/-! Success at an ordinary terminal-band monopole contact, using the
incoming occupation tail at a threshold of order `1 / (B * ω)`. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- On the incoming tail above an affordable occupation `N`, the
conditional probability of no transmission is at most `(1 - T)^N`. -/
theorem contactLaw_nonempty_ge_occupationTail (hR : 0 < R) (u : t.Port)
    {s N : ℕ} (hs : s ≠ 0) (hD : 1 < D d R s) (hN : N * t.freq u ≤ s) :
    (1 - (1 - contactThermalTransmission t u s) ^ N) *
      ((D d R (s - N * t.freq u) : ℝ) / D d R s) ≤ 1 - contactLaw t u s 0 := by
  let j := t.freq u
  let q := s / j
  let T := contactThermalTransmission t u s
  let w := finiteOccupationWeight d R s j
  let S := finiteOccupationSurvival d R s j
  change N * j ≤ s at hN
  have hj : 0 < j := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  have hq : N ≤ q := (Nat.le_div_iff_mul_le hj).mpr hN
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hz : 0 < massLevel d R s * massLevel d R j :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) hg)
      (mul_pos (Nat.cast_pos.mpr hj) hg)
  have hγ : 0 < T ∧ T ≤ 1 :=
    QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high hz
  have hT₀ : 0 ≤ 1 - T := sub_nonneg.mpr hγ.2
  have hT₁ : 1 - T ≤ 1 := sub_le_self _ hγ.1.le
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hnorm : ∑ n ∈ Finset.range (q + 1), w n = 1 := by
    simp only [w, finiteOccupationWeight, q, ← Finset.sum_div]
    rw [multiplicity_sum d hR hj, div_self (Nat.cast_pos.mpr (dim_pos d R s)).ne']
  have hsupport (n : ℕ) (hn : n ∉ Finset.range (q + 1)) : w n = 0 := by
    have hnj : ¬ n * j ≤ s := fun h => hn (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hj).mpr h)))
    simp [w, finiteOccupationWeight, Driven.multiplicity, hnj]
  have hzero : contactLaw t u s 0 =
      ∑ n ∈ Finset.range (q + 1), w n * (1 - T) ^ n := by
    rw [contactLaw_eq_thinnedOccupationWeight t u hs (fun h => hD.ne' h.2.2.2)]
    unfold thinnedOccupationWeight
    rw [tsum_eq_sum (s := Finset.range (q + 1))]
    · simp only [occupationThinningKernel, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        Nat.sub_zero, one_mul, w, j, T]
    · intro n hn
      change w n * _ = _
      rw [hsupport n hn, zero_mul]
  have htail : ∑ n ∈ Finset.Ico N (q + 1), w n = S N := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub (n : ℕ) : w (N + n) = S (N + n) - S (N + (n + 1)) := by
      simpa only [Nat.add_assoc, w, S] using
        finiteOccupationWeight_eq_survival_sub d hR s j (N + n)
    simp only [hsub]
    rw [Finset.sum_range_sub' (fun n => S (N + n)), Nat.add_zero]
    have hlast : N + (q + 1 - N) = q + 1 := by omega
    have hnone : ¬ (q + 1) * j ≤ s := fun h =>
      (Nat.not_succ_le_self q) ((Nat.le_div_iff_mul_le hj).mpr h)
    rw [hlast]
    simp [S, finiteOccupationSurvival, hnone]
  have hterm (n : ℕ) : 0 ≤ w n * (1 - (1 - T) ^ n) :=
    mul_nonneg (hw n) (sub_nonneg.mpr (pow_le_one₀ hT₀ hT₁))
  change (1 - (1 - T) ^ N) * ((D d R (s - N * j) : ℝ) / D d R s) ≤ _
  calc
    _ = ∑ n ∈ Finset.Ico N (q + 1), w n * (1 - (1 - T) ^ N) := by
      rw [← Finset.sum_mul, htail, mul_comm]
      simp [S, finiteOccupationSurvival, hN]
    _ ≤ ∑ n ∈ Finset.Ico N (q + 1), w n * (1 - (1 - T) ^ n) := by
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (sub_le_sub_left (pow_le_pow_of_le_one hT₀ hT₁ (Finset.mem_Ico.mp hn).1) _) (hw n)
    _ ≤ ∑ n ∈ Finset.range (q + 1), w n * (1 - (1 - T) ^ n) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => hterm n)
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    _ = (∑ n ∈ Finset.range (q + 1), w n) -
        ∑ n ∈ Finset.range (q + 1), w n * (1 - T) ^ n := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    _ = _ := by rw [hnorm, hzero]

/-- The lower and upper bounds on the rounded occupation multiplied by
the cap-frequency product. -/
theorem lowMassManyOccupation_bounds {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    c ≤ (⌈c / x⌉₊ : ℝ) * x ∧ (⌈c / x⌉₊ : ℝ) * x ≤ c + x := by
  have h₁ := (div_le_iff₀ hx).mp (Nat.le_ceil (c / x))
  have h₂ := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hc.le hx.le)).le hx.le
  rw [add_mul, div_mul_cancel₀ _ hx.ne', one_mul] at h₂
  exact ⟨h₁, h₂⟩

/-- The mesh-dependent coefficient of `B * ω` in the terminal success floor. -/
def lowMassManySuccessRate (d : Mesh) (c zmax : ℝ) : ℝ :=
  (2 * c / (1 + 2 * c * zmax)) * (Real.exp (-(2 * d.rate * (c + zmax))) / 2)

theorem lowMassManySuccessRate_pos (d : Mesh) {c zmax : ℝ} (hc : 0 < c) (hzmax : 0 ≤ zmax) :
    0 < lowMassManySuccessRate d c zmax := by
  unfold lowMassManySuccessRate
  positivity

/-- At a nondegenerate monopole contact in the layer `[B/2,B]`, the
threshold `ceil(c/(B*ω))` is affordable and yields a linear success floor.
In every layer with `B ≥ c₀`, the mass budget follows from
`c + zmax ≤ c₀^2 / 2`. -/
theorem monopole_contactLaw_nonempty_ge_many (hR : 0 < R) (u : t.Port)
    (hline : t.lineAt u = monopole) {s : ℕ} (hD : 1 < D d R s)
    {B c zmax : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hlo : B / 2 ≤ massLevel d R s) (hhi : massLevel d R s ≤ B)
    (hprod : B * price t u ≤ zmax) (hsmall : zmax ≤ 1 / 4)
    (hsize : c + zmax ≤ B ^ 2 / 2) :
    lowMassManySuccessRate d c zmax * (B * price t u) ≤ 1 - contactLaw t u s 0 := by
  let E := massLevel d R s
  let ω := price t u
  let x := B * ω
  let z := E * ω
  let N := ⌈c / x⌉₊
  let T := contactThermalTransmission t u s
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hj : 0 < t.freq u := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hj) hg
  have hx : 0 < x := mul_pos hB hω
  have hxz : x / 2 ≤ z := by
    have hh := mul_le_mul_of_nonneg_right hlo hω.le
    dsimp only [x, z, E, ω]
    linarith only [hh]
  have hz : 0 < z := (half_pos hx).trans_le hxz
  have hzx : z ≤ x := mul_le_mul_of_nonneg_right hhi hω.le
  have hcap : z ≤ 1 / 4 := hzx.trans (hprod.trans hsmall)
  have hN₁ : c ≤ (N : ℝ) * x := (lowMassManyOccupation_bounds hc hx).1
  have hN₂ : (N : ℝ) * x ≤ c + zmax :=
    (lowMassManyOccupation_bounds hc hx).2.trans (add_le_add (le_refl c) hprod)
  have hdebit : (N : ℝ) * ω ≤ B / 2 := by
    apply (mul_le_mul_iff_right₀ hB).mp
    calc
      _ = (N : ℝ) * x := by dsimp only [x]; ring
      _ ≤ c + zmax := hN₂
      _ ≤ B ^ 2 / 2 := hsize
      _ = _ := by ring
  have hN : N * t.freq u ≤ s := by
    have hpay : (N : ℝ) * ((t.freq u : ℝ) * gap d R) ≤ (s : ℝ) * gap d R :=
      hdebit.trans hlo
    rw [← mul_assoc, ← Nat.cast_mul] at hpay
    exact_mod_cast (le_of_mul_le_mul_right hpay hg)
  have hpp : 0 < T ∧ T ≤ 1 :=
    QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high hz
  have hΓ : 2 * x ^ 2 ≤ T := by
    calc
      _ ≤ 8 * z ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (half_pos hx).le hxz 2]
      _ ≤ 16 * z ^ 2 / (1 + 16 * z ^ 2) := by
        have hden : 1 + 16 * z ^ 2 ≤ 2 := by
          nlinarith only [pow_le_pow_left₀ hz.le hcap 2]
        apply (le_div_iff₀ (by positivity)).mpr
        simpa only [mul_comm (8 * z ^ 2), ← mul_assoc, show (2 : ℝ) * 8 = 16 by norm_num] using
          mul_le_mul_of_nonneg_left hden (show 0 ≤ 8 * z ^ 2 by positivity)
      _ ≤ _ := by
        dsimp only [T, contactThermalTransmission]
        change _ ≤ Γ F (t.lineAt u).type (t.lineAt u).degree z
        rw [hline]
        exact QG.Scalar.Barriers.gamma_monopole_static F hz
  have htransmission : (2 * c) * x ≤ (N : ℝ) * T := by
    have h := mul_le_mul_of_nonneg_right hN₁ (show 0 ≤ 2 * x by positivity)
    exact (show (2 * c) * x ≤ N * (2 * x ^ 2) by nlinarith only [h]).trans
      (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _))
  let y := 2 * c * x
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hyz : y ≤ 2 * c * zmax := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hpow : (1 - T) ^ N ≤ Real.exp (-y) := by
    calc
      _ ≤ Real.exp (-T) ^ N := by
        refine pow_le_pow_left₀ (sub_nonneg.mpr hpp.2) ?_ _
        linarith only [Real.add_one_le_exp (-T)]
      _ = Real.exp (-((N : ℝ) * T)) := by rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg htransmission)
  have hrat : y / (1 + y) ≤ 1 - Real.exp (-y) := by
    have hden : 0 < 1 + y := by positivity
    have hquad : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hden (by linarith only [Real.add_one_le_exp y])
    calc
      _ = 1 - 1 / (1 + y) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hquad _
  have hthinning : (2 * c / (1 + 2 * c * zmax)) * x ≤ 1 - (1 - T) ^ N := by
    calc
      _ = y / (1 + 2 * c * zmax) := by dsimp only [y]; ring
      _ ≤ y / (1 + y) := div_le_div_of_nonneg_left hy (by positivity) (by linarith only [hyz])
      _ ≤ _ := hrat.trans (sub_le_sub_left hpow _)
  have hr := d.positive.2.2.2.2.2.1.le
  have hsurvival : Real.exp (-(2 * d.rate * (c + zmax))) / 2 ≤
      (D d R (s - N * t.freq u) : ℝ) / D d R s := by
    refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num)).trans
      (dimensionRatio_survival_ge d hN)
    have hbound : massLevel d R s * massLevel d R (N * t.freq u) ≤ c + zmax := by
      have h := mul_le_mul_of_nonneg_left hzx (Nat.cast_nonneg N)
      have hωN : massLevel d R (N * t.freq u) = (N : ℝ) * ω := by
        simp only [massLevel, Nat.cast_mul, ω, price, mul_assoc]
      rw [hωN]
      calc
        _ = (N : ℝ) * z := by dsimp only [z, E]; ring
        _ ≤ (N : ℝ) * x := h
        _ ≤ _ := hN₂
    nlinarith only [mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ 2 * d.rate by positivity)]
  have hs : s ≠ 0 := fun h => by simp [h, zeroLevel] at hD
  change lowMassManySuccessRate d c zmax * x ≤ _
  calc
    _ = ((2 * c / (1 + 2 * c * zmax)) * x) *
        (Real.exp (-(2 * d.rate * (c + zmax))) / 2) := by
      unfold lowMassManySuccessRate
      ring
    _ ≤ (1 - (1 - T) ^ N) * ((D d R (s - N * t.freq u) : ℝ) / D d R s) :=
      mul_le_mul hthinning hsurvival (by positivity)
        (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hpp.2) (sub_le_self _ hpp.1.le)))
    _ ≤ _ := contactLaw_nonempty_ge_occupationTail t hR u hs hD hN

/-- The actual high half of the capped grid gives a common success floor
for all surviving states in the layer. The lower nondegenerate mass scale
is `sqrt (log 2 / d.rate)`. -/
theorem monopole_contactLaw_nonempty_ge_highHalf (hR : 0 < R) (u : t.Port)
    (hline : t.lineAt u = monopole) (hband : jMax d R ≤ 2 * t.freq u)
    {cap s : ℕ} (hs : s ≤ cap) (hl : lowMassHalvingAlive d R cap s)
    {c zmax : ℝ} (hc : 0 < c)
    (hprod : massLevel d R cap * massLevel d R (jMax d R) ≤ zmax)
    (hsmall : zmax ≤ 1 / 4) (hsize : c + zmax ≤ (Real.log 2 / d.rate) / 2) :
    lowMassManySuccessRate d c zmax *
      (massLevel d R cap * massLevel d R (jMax d R) / 2) ≤ 1 - contactLaw t u s 0 := by
  let B := massLevel d R cap
  let Ω := massLevel d R (jMax d R)
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hmass : Monotone (massLevel d R) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hg.le
  have hs₀ : s ≠ 0 := fun h => by have hd := hl.2; simp [h, zeroLevel] at hd
  have hB : 0 < B :=
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs₀)) hg).trans_le (hmass hs)
  have hωlo : Ω / 2 ≤ price t u := by
    have hJ : (jMax d R : ℝ) ≤ 2 * (t.freq u : ℝ) := by exact_mod_cast hband
    have h := mul_le_mul_of_nonneg_right hJ hg.le
    dsimp only [Ω, price, massLevel]
    nlinarith only [h]
  have hωhi : price t u ≤ Ω :=
    hmass (t.whole.mapsTo (Set.mem_univ (t.index u))).2.2
  have hsq := (massLevel_sq_ge_of_one_lt_dimension d hl.2).trans
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg s) hg.le) (hmass hs) 2)
  have hbudget : c + zmax ≤ B ^ 2 / 2 :=
    hsize.trans (div_le_div_of_nonneg_right hsq (by norm_num))
  have hzmax : 0 ≤ zmax := (mul_nonneg hB.le (mul_nonneg (Nat.cast_nonneg _) hg.le)).trans hprod
  calc
    _ ≤ lowMassManySuccessRate d c zmax * (B * price t u) := by
      have h := mul_le_mul_of_nonneg_left hωlo hB.le
      refine mul_le_mul_of_nonneg_left ?_ (lowMassManySuccessRate_pos d hc hzmax).le
      change B * Ω / 2 ≤ B * price t u
      linarith only [h]
    _ ≤ _ := monopole_contactLaw_nonempty_ge_many t hR u hline hl.2 hB hc hl.1 (hmass hs)
      ((mul_le_mul_of_nonneg_left hωhi hB.le).trans hprod) hsmall hbudget

/-- All monopoles with indices in `[lo, hi]` in the completed rounds from
`r` to `m`. -/
def lowMassMonopolePorts (r m lo hi : ℕ) : Finset t.Port :=
  ((Finset.univ.filter (fun k : Fin t.rounds => r ≤ k.val ∧ k.val < m)) ×ˢ
    (Finset.univ.filter (fun i : Fin t.slots => t.line i = monopole ∧ lo ≤ t.j i ∧ t.j i ≤ hi))).map
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm t.rounds t.slots))).toEmbedding

theorem lowMassMonopolePorts_spec {r m lo hi : ℕ} {u : t.Port}
    (hu : u ∈ lowMassMonopolePorts t r m lo hi) :
    (t.slots * r ≤ u.val ∧ u.val < t.slots * m) ∧
      t.lineAt u = monopole ∧ lo ≤ t.freq u ∧ t.freq u ≤ hi := by
  obtain ⟨⟨k, i⟩, hk, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨hround, hslot⟩ := Finset.mem_product.mp hk
  obtain ⟨hr, hm⟩ := (Finset.mem_filter.mp hround).2
  have hband := (Finset.mem_filter.mp hslot).2
  change (t.slots * r ≤ (thermalRoundPort t k i).val ∧
      (thermalRoundPort t k i).val < t.slots * m) ∧
    t.lineAt (thermalRoundPort t k i) = monopole ∧
      lo ≤ t.freq (thermalRoundPort t k i) ∧ t.freq (thermalRoundPort t k i) ≤ hi
  have hport : (thermalRoundPort t k i).val < t.slots * (k.val + 1) := by
    rw [thermalRoundPort_val, Nat.mul_succ]
    have hi := i.isLt
    omega
  refine ⟨⟨(Nat.mul_le_mul_left _ hr).trans ?_, hport.trans_le (Nat.mul_le_mul_left _ hm)⟩, ?_⟩
  · rw [thermalRoundPort_val]
    exact Nat.le_add_left _ _
  · simpa only [Schedule.lineAt, Schedule.freq, thermalRoundPort_index] using hband

/-- The number of actual selected ports in the specified interval. -/
theorem lowMassMonopolePorts_card {r m lo hi : ℕ} (hm : m ≤ t.rounds)
    (hlo : 1 ≤ lo) (hhi : hi ≤ jMax d R) :
    (lowMassMonopolePorts t r m lo hi).card = (m - r) * (hi + 1 - lo) := by
  have hr : (Finset.univ.filter (fun k : Fin t.rounds => r ≤ k.val ∧ k.val < m)).card =
      (Finset.Ico r m).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro k hk
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2
    · intro k hk
      have h := Finset.mem_Ico.mp hk
      exact ⟨⟨k, h.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hslots : (Finset.univ.filter (fun i : Fin t.slots =>
      t.line i = monopole ∧ lo ≤ t.j i ∧ t.j i ≤ hi)).card = (Finset.Icc lo hi).card := by
    refine Finset.card_bij (fun i _ => t.j i) ?_ ?_ ?_
    · intro i hi'
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi').2.2
    · intro i hi' k hk heq
      have h₁ := (Finset.mem_filter.mp hi').2.1
      have h₂ := (Finset.mem_filter.mp hk).2.1
      exact t.whole.injOn (Set.mem_univ i) (Set.mem_univ k) (Prod.ext (h₁.trans h₂.symm) heq)
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hmem : (monopole, j) ∈ (d.list : Set ModeIndex) ×ˢ Set.Icc 1 (jMax d R) :=
        ⟨d.positive.1.1, hlo.trans hj'.1, hj'.2.trans hhi⟩
      obtain ⟨i, _, hi'⟩ := t.whole.surjOn hmem
      have hj₀ : t.j i = j := congrArg Prod.snd hi'
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hi',
        by simpa only [hj₀] using hj'⟩, hj₀⟩
  simp only [lowMassMonopolePorts, Finset.card_map, Finset.card_product, hr, hslots,
    Nat.card_Ico, Nat.card_Icc]

/-- All high-half monopoles in the completed rounds from `r` to `m`. -/
def lowMassManyPorts (r m : ℕ) : Finset t.Port :=
  lowMassMonopolePorts t r m (max 1 ((jMax d R + 1) / 2)) (jMax d R)

theorem lowMassManyPorts_spec {r m : ℕ} {u : t.Port} (hu : u ∈ lowMassManyPorts t r m) :
    (t.slots * r ≤ u.val ∧ u.val < t.slots * m) ∧
      t.lineAt u = monopole ∧ jMax d R ≤ 2 * t.freq u := by
  obtain ⟨hround, hline, hn, _⟩ := lowMassMonopolePorts_spec t hu
  have hn' := (le_max_right 1 ((jMax d R + 1) / 2)).trans hn
  exact ⟨hround, hline, by omega⟩

theorem lowMassManyPorts_card {r m : ℕ} (hm : m ≤ t.rounds) :
    (lowMassManyPorts t r m).card =
      (m - r) * (jMax d R + 1 - max 1 ((jMax d R + 1) / 2)) :=
  lowMassMonopolePorts_card t hm (le_max_left _ _) le_rfl

/-- The largest available grid frequency is between half the design
bandwidth and the design bandwidth, whenever the grid is nonempty. -/
theorem lowMassMany_topFrequency_bounds (hR : 0 < R) (hJ : 1 ≤ jMax d R) :
    bandwidth R / 2 ≤ massLevel d R (jMax d R) ∧
      massLevel d R (jMax d R) ≤ bandwidth R := by
  let A := Real.log R ^ 2 / d.δ
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hδ := d.positive.2.1
  have h₁ : (1 : ℝ) ≤ (jMax d R : ℝ) := by exact_mod_cast hJ
  have h₂ : (jMax d R : ℝ) ≤ A := Nat.floor_le (by positivity)
  have h₃ : A < (jMax d R : ℝ) + 1 := Nat.lt_floor_add_one A
  have hband : A * gap d R = bandwidth R := by
    dsimp only [A, gap, bandwidth]
    field_simp [hδ.ne', hR.ne']
  change bandwidth R / 2 ≤ (jMax d R : ℝ) * gap d R ∧
    (jMax d R : ℝ) * gap d R ≤ bandwidth R
  rw [← hband]
  exact ⟨by
    have hhalf : A / 2 ≤ (jMax d R : ℝ) := by linarith only [h₁, h₃]
    have h := mul_le_mul_of_nonneg_right hhalf hg.le
    linarith only [h],
    mul_le_mul_of_nonneg_right h₂ hg.le⟩

/-- The lattice interval from `q` to `2q` has at least `q/2` grid
points once the lower endpoint is at least two grid steps from zero. -/
theorem lowMassOctave_roundSlots_ge {q : ℝ} (hq : 2 ≤ q) :
    q / 2 ≤ ((⌊2 * q⌋₊ + 1 - ⌈q⌉₊ : ℕ) : ℝ) := by
  have hlo : (⌈q⌉₊ : ℝ) < q + 1 := Nat.ceil_lt_add_one (by linarith only [hq])
  have hhi := Nat.lt_floor_add_one (2 * q)
  have hsub : ⌈q⌉₊ ≤ ⌊2 * q⌋₊ + 1 := by
    exact_mod_cast (show (⌈q⌉₊ : ℝ) ≤ (⌊2 * q⌋₊ : ℝ) + 1 by linarith only [hlo, hhi, hq])
  rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
  linarith only [hq, hlo, hhi]

/-- The fixed positive octave `[z*/B, 2*z*/B]` on the actual monopole
menu. Its integer endpoints are obtained by rounding inward. -/
theorem lowMassOctave_event_le_exp_of_round_budget (hR : 0 < R) {r m cap : ℕ}
    (hr : r ≤ m) (hm : m ≤ t.rounds) (hcap : 0 < cap) {z L : ℝ}
    (hz : 0 < z) (hL : 0 ≤ L)
    (hfit : 4 * z ≤ massLevel d R cap ^ 2)
    (hreach : 2 * z ≤ massLevel d R cap * massLevel d R (jMax d R))
    (hbudget : let B := massLevel d R cap
      let q := z / (B * gap d R)
      4 / lowMassOctaveSuccessFloor d (z / 2) (2 * z) * (B ^ 2 / (2 * z) + L) ≤
        ((m - r) * (⌊2 * q⌋₊ + 1 - ⌈q⌉₊) : ℕ)) :
    pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
      lowMassHalvingAlive d R cap (prior t π (t.slots * m))) ≤
      Real.exp (-L) * pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap) := by
  let B := massLevel d R cap
  let q := z / (B * gap d R)
  let μ := z / B
  let p := lowMassOctaveSuccessFloor d (z / 2) (2 * z)
  let S := lowMassMonopolePorts t r m ⌈q⌉₊ ⌊2 * q⌋₊
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hcap) hg
  have hBg := mul_pos hB hg
  have hq : 0 < q := div_pos hz hBg
  have hμ : 0 < μ := div_pos hz hB
  have hlo : 1 ≤ ⌈q⌉₊ := Nat.pos_of_ne_zero fun h => by
    have hh := Nat.le_ceil q
    rw [h, Nat.cast_zero] at hh
    exact hq.not_ge hh
  have hfloor : ⌊2 * q⌋₊ ≤ jMax d R := by
    have htop : 2 * q ≤ (jMax d R : ℝ) := by
      dsimp only [q]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hBg).mpr
      change 2 * z ≤ B * ((jMax d R : ℝ) * gap d R) at hreach
      nlinarith only [hreach]
    simpa only [Nat.floor_natCast] using (Nat.floor_mono htop)
  have hports (u : t.Port) (hu : u ∈ S) := (lowMassMonopolePorts_spec t hu).1
  have hslot (u : t.Port) (hu : u ∈ S) :
      t.lineAt u = monopole ∧ μ ≤ price t u ∧ price t u ≤ B / 2 ∧
        z / 2 ≤ B / 2 * price t u ∧ B * price t u ≤ 2 * z := by
    obtain ⟨_, hline, hlow, hhi⟩ := lowMassMonopolePorts_spec t hu
    have hlow' : q ≤ (t.freq u : ℝ) := (Nat.le_ceil q).trans (Nat.cast_le.mpr hlow)
    have hhi' : (t.freq u : ℝ) ≤ 2 * q :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (show 0 ≤ 2 * q by positivity))
    have hmin : z ≤ B * price t u := by
      have hh := (div_le_iff₀ hBg).mp hlow'
      change z ≤ B * ((t.freq u : ℝ) * gap d R)
      nlinarith only [hh]
    have hmax : B * price t u ≤ 2 * z := by
      rw [show 2 * q = (2 * z) / (B * gap d R) by dsimp only [q]; ring] at hhi'
      have hh := (le_div_iff₀ hBg).mp hhi'
      change B * ((t.freq u : ℝ) * gap d R) ≤ 2 * z
      nlinarith only [hh]
    refine ⟨hline, (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hmin), ?_, ?_, hmax⟩
    · exact (mul_le_mul_iff_right₀ hB).mp (hmax.trans (by
        change 2 * z ≤ B * (B / 2)
        nlinarith only [hfit]))
    · linarith only [hmin]
  have hp : 0 < p :=
    (lowMassOctaveSuccessFloor_pos_le d (half_pos hz) (by linarith only [hz])).1
  have hthreshold : B ^ 2 / (2 * z) + L ≤ p / 4 * (S.card : ℝ) := by
    change 4 / p * (B ^ 2 / (2 * z) + L) ≤ _ at hbudget
    rw [← lowMassMonopolePorts_card t hm hlo hfloor] at hbudget
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbudget (show 0 ≤ p / 4 by positivity))
    have hc : p / 4 * (4 / p * (B ^ 2 / (2 * z) + L)) = B ^ 2 / (2 * z) + L := by
      field_simp [hp.ne']
    exact hc.ge
  have hpay : B / (2 * μ) = B ^ 2 / (2 * z) := by
    dsimp only [μ]
    field_simp [hB.ne', hz.ne']
  have henergy : B / (2 * μ) ≤ p / 4 * (S.card : ℝ) := by
    rw [hpay]
    linarith only [hL, hthreshold]
  refine (lowMassOctave_event_le_exp_of_slot_bounds t hR S (Nat.mul_le_mul_left _ hr)
    (Nat.mul_le_mul_left _ hm) (half_pos hz) (by linarith only [hz]) hμ hports hslot henergy).trans ?_
  apply mul_le_mul_of_nonneg_right
  · have hnonneg : 0 ≤ B ^ 2 / (2 * z) := by positivity
    exact Real.exp_le_exp.mpr (by linarith only [hthreshold, hnonneg])
  · unfold pathEventWeight
    apply Finset.sum_nonneg
    intro π _
    split_ifs
    · exact path_probability_nonneg t hR π
    · rfl

/-- The terminal high-half band reaches the next cap or dimension one
with failure at most `exp(-L)` times the entry-cutoff probability. The
number of required slots is a constant times `Ω⁻² + L / (B*Ω)`. -/
theorem lowMassMany_event_le_exp_of_round_budget (hR : 0 < R) {r m cap : ℕ}
    (hr : r ≤ m) (hm : m ≤ t.rounds) (hcap : 0 < cap) {c zmax L : ℝ} (hc : 0 < c)
    (hprod : massLevel d R cap * massLevel d R (jMax d R) ≤ zmax)
    (hsmall : zmax ≤ 1 / 4) (hsize : c + zmax ≤ (Real.log 2 / d.rate) / 2)
    (hbudget : let B := massLevel d R cap
      let Ω := massLevel d R (jMax d R)
      4 / lowMassManySuccessRate d c zmax * (1 / Ω ^ 2 + L / (B * Ω)) ≤
        ((m - r) * (jMax d R + 1 - max 1 ((jMax d R + 1) / 2)) : ℕ)) :
    pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
      lowMassHalvingAlive d R cap (prior t π (t.slots * m))) ≤
      Real.exp (-L) * pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap) := by
  let B := massLevel d R cap
  let Ω := massLevel d R (jMax d R)
  let κ := lowMassManySuccessRate d c zmax
  let p := κ * (B * Ω / 2)
  let S := lowMassManyPorts t r m
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hcap) hg
  have hJ : 0 < jMax d R := by
    let i : Fin t.slots := ⟨0, t.nonempty⟩
    have h := (t.whole.mapsTo (Set.mem_univ i)).2
    exact h.1.trans h.2
  have hΩ : 0 < Ω := mul_pos (Nat.cast_pos.mpr hJ) hg
  have hx : 0 ≤ B * Ω / 2 := by positivity
  have hzmax : 0 ≤ zmax := (mul_pos hB hΩ).le.trans hprod
  have hκ : 0 < κ := lowMassManySuccessRate_pos d hc hzmax
  have hp₀ : 0 ≤ p := mul_nonneg hκ.le hx
  have hp₁ : p ≤ 1 := by
    have hden : 0 < 1 + 2 * c * zmax := by positivity
    have hratio : 2 * c / (1 + 2 * c * zmax) * (B * Ω / 2) ≤ 1 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_one hden).mpr
      have h := mul_le_mul_of_nonneg_left hprod hc.le
      dsimp only [B, Ω]
      nlinarith only [h, mul_nonneg hc.le hzmax]
    have hexp : Real.exp (-(2 * d.rate * (c + zmax))) / 2 ≤ 1 := by
      have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.positive.2.2.2.2.2.1.le)
          (add_nonneg hc.le hzmax)))
      linarith only [hh]
    dsimp only [p, κ, lowMassManySuccessRate]
    rw [mul_right_comm]
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hratio
  have hports (u : t.Port) (hu : u ∈ S) := (lowMassManyPorts_spec t hu).1
  have hprice (u : t.Port) (hu : u ∈ S) : Ω / 2 ≤ price t u := by
    have hj : (jMax d R : ℝ) ≤ 2 * (t.freq u : ℝ) := by
      exact_mod_cast (lowMassManyPorts_spec t hu).2.2
    have hh := mul_le_mul_of_nonneg_right hj hg.le
    dsimp only [Ω, price, massLevel]
    nlinarith only [hh]
  have hsuccess (u : t.Port) (hu : u ∈ S) (s : ℕ) (hs : s ≤ cap)
      (hl : lowMassHalvingAlive d R cap s) : p ≤ 1 - contactLaw t u s 0 :=
    monopole_contactLaw_nonempty_ge_highHalf t hR u (lowMassManyPorts_spec t hu).2.1
      (lowMassManyPorts_spec t hu).2.2 hs hl hc hprod hsmall hsize
  have hthreshold : B / Ω + L ≤ p / 2 * (S.card : ℝ) := by
    change 4 / κ * (1 / Ω ^ 2 + L / (B * Ω)) ≤ _ at hbudget
    rw [← lowMassManyPorts_card t hm] at hbudget
    have hp : 0 ≤ p / 2 := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbudget hp)
    have heq : p / 2 * (4 / κ * (1 / Ω ^ 2 + L / (B * Ω))) = B / Ω + L := by
      dsimp only [p]
      field_simp [hΩ.ne', hB.ne', hκ.ne']; ring
    exact heq.ge
  apply (lowMassSuccess_event_le_exp t hR S (Nat.mul_le_mul_left _ hr)
    (Nat.mul_le_mul_left _ hm) hp₀ hp₁ (half_pos hΩ) hports hprice hsuccess).trans
  apply mul_le_mul_of_nonneg_right
  · apply Real.exp_le_exp.mpr
    change B / (2 * (Ω / 2)) - p / 2 * (S.card : ℝ) ≤ -L
    rw [show 2 * (Ω / 2) = Ω by ring]
    linarith only [hthreshold]
  · unfold pathEventWeight
    apply Finset.sum_nonneg
    intro π _
    split_ifs
    · exact path_probability_nonneg t hR π
    · rfl

end QG.Scalar.Records
