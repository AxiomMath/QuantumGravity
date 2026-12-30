import QG.Scalar.BlackHoles.Records.Histories.ThermalSuffixFreeze
import QG.Scalar.BlackHoles.Records.Memory.PeakConcentration
import QG.Scalar.BlackHoles.Records.Histories.BottomContact

/-! Anti-concentration from the frequency-one monopole contacts of a frozen suffix. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The coordinates of a full-period suffix, expressed by the period and
the schedule slot after accounting for the cut's cyclic shift. -/
def thermalSuffixCoordinates (cut k : ℕ) : Fin (k * t.slots) ≃ Fin k × Fin t.slots :=
  letI : NeZero t.slots := ⟨t.nonempty.ne'⟩
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight
    (⟨(cut - k * t.slots) % t.slots, Nat.mod_lt _ t.nonempty⟩ : Fin t.slots)))

theorem thermalSuffixCoordinates_slot (cut k : ℕ) (hc : cut ≤ t.slots * t.rounds)
    (hk : k * t.slots ≤ cut) (i : Fin (k * t.slots)) :
    (thermalSuffixCoordinates t cut k i).2 = t.index (thermalSuffixPort t cut k hc hk i) := by
  let r := (finProdFinEquiv.symm i : Fin k × Fin t.slots)
  have hi : i.val = r.2.val + t.slots * r.1.val := by
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply i).symm
  apply Fin.ext
  change (r.2.val + (cut - k * t.slots) % t.slots) % t.slots =
    (cut - k * t.slots + i.val) % t.slots
  rw [hi, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  rw [Nat.add_comm (cut - k * t.slots), Nat.add_mod_mod]

/-- Every slot occurs exactly once in each suffix period, even when the
suffix ends at a cut in the middle of a schedule round. -/
def thermalSuffixSlotEquiv (cut k : ℕ) (hc : cut ≤ t.slots * t.rounds)
    (hk : k * t.slots ≤ cut) (j : Fin t.slots) :
    Fin k ≃ {i : Fin (k * t.slots) // t.index (thermalSuffixPort t cut k hc hk i) = j} where
  toFun r := ⟨(thermalSuffixCoordinates t cut k).symm (r, j), by
    rw [← thermalSuffixCoordinates_slot, Equiv.apply_symm_apply]⟩
  invFun i := (thermalSuffixCoordinates t cut k i.val).1
  left_inv r := by simp
  right_inv i := by
    apply Subtype.ext
    apply (thermalSuffixCoordinates t cut k).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (i.property.symm.trans (thermalSuffixCoordinates_slot t cut k hc hk i.val).symm)

/-- There are precisely k frequency-one monopole ports in the last k
complete periods at any eligible cut. -/
def thermalSuffixMonopoleEquiv (cut k : ℕ) (hc : cut ≤ t.slots * t.rounds)
    (hk : k * t.slots ≤ cut) (hj : 1 ≤ jMax d R) :
    Fin k ≃ {i : Fin (k * t.slots) //
      t.lineAt (thermalSuffixPort t cut k hc hk i) = monopole ∧
      t.freq (thermalSuffixPort t cut k hc hk i) = 1} := by
  let j := Classical.choose (bottomSlot_unique t hj)
  have hj' := Classical.choose_spec (bottomSlot_unique t hj)
  exact (thermalSuffixSlotEquiv t cut k hc hk j).trans
    (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi => by change t.line _ = monopole ∧ t.j _ = 1; rw [hi]; exact hj'.1,
        fun hi => hj'.2 _ hi⟩)

private theorem product_window_with_remaining {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {k K : ℕ} (hk : 0 < k) (e : Fin k ⊕ ι ≃ κ)
    (p : κ → Fin (K + 2) → ℝ) (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j ≤ 1)
    (slope : κ → ℝ) {v r a c : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hc : 0 < c)
    (h₀ : ∀ i, a ≤ p (e (Sum.inl i)) 0) (h₁ : ∀ i, a ≤ p (e (Sum.inl i)) 1)
    (hcommon : ∀ i, slope (e (Sum.inl i)) = c) :
    (∑ x : κ → Fin (K + 2), if |v + ∑ i, slope i * (x i).val| ≤ r then
      ∏ i, p i (x i) else 0) ≤
      (2 * r / c + 1) * (Real.sqrt (Real.pi / ((k : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi)) := by
  let X := Fin k → Fin (K + 2)
  let Y := ι → Fin (K + 2)
  let P (x : X) := ∏ i, p (e (Sum.inl i)) (x i)
  let Q (y : Y) := ∏ i, p (e (Sum.inr i)) (y i)
  let v' (y : Y) := v + ∑ i, slope (e (Sum.inr i)) * (y i).val
  let E : X × Y ≃ (κ → Fin (K + 2)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl _))
  have he₁ (x : X) (y : Y) (i : Fin k) : E (x, y) (e (Sum.inl i)) = x i := by
    simp [E]
    exact Equiv.sumArrowEquivProdArrow_symm_apply_inl x y i
  have he₂ (x : X) (y : Y) (i : ι) : E (x, y) (e (Sum.inr i)) = y i := by
    simp [E]
    exact Equiv.sumArrowEquivProdArrow_symm_apply_inr x y i
  have hscore (x : X) (y : Y) :
      v + ∑ i, slope i * (E (x,y) i).val = v' y + c * ∑ i, ((x i).val : ℝ) := by
    rw [← e.sum_comp (fun i => slope i * ((E (x,y) i).val : ℝ)), Fintype.sum_sum_type]
    simp only [he₁, he₂, hcommon, ← Finset.mul_sum, v']
    ring
  have hprod (x : X) (y : Y) : (∏ i, p i (E (x,y) i)) = P x * Q y := by
    rw [← e.prod_comp (fun i => p i (E (x,y) i)), Fintype.prod_sum_type]
    simp only [he₁, he₂, P, Q]
  have hQ₀ y : 0 ≤ Q y := Finset.prod_nonneg fun _ _ => hp _ _
  have hQ : (∑ y : Y, Q y) ≤ 1 := by
    dsimp only [Q]
    rw [← Fintype.prod_sum]
    calc
      _ ≤ ∏ _ : ι, (1 : ℝ) := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun j _ => hp (e (Sum.inr i)) j))
        (fun i _ => hs _)
      _ = 1 := Finset.prod_const_one
  let B := (2 * r / c + 1) * (Real.sqrt (Real.pi / ((k : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [← E.sum_comp (fun x => if |v + ∑ i, slope i * (x i).val| ≤ r then ∏ i, p i (x i) else 0),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hscore, hprod]
  calc
    _ = ∑ y : Y, (∑ x : X, if |v' y + c * (∑ i, ((x i).val : ℝ))| ≤ r then P x else 0) * Q y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [ite_mul, zero_mul]
    _ ≤ ∑ y : Y, B * Q y := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hQ₀ y)
      exact occupationProduct_window_le hk (fun i => p (e (Sum.inl i))) (fun i => hp _) (fun i => hs _)
        ha h₀ h₁ hc hr
    _ ≤ B := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hB hQ


private def thermalTieParameter (d : Mesh) (F : Barrier) (x : ℝ) (i : ModeIndex) (j : ℕ) : ℝ :=
  nThermal d F x i j / (1 + nThermal d F x i j)

private theorem thermalTieParameter_bounds {x : ℝ} (hx : 0 < x) (i : ModeIndex) (j : ℕ) :
    0 < thermalTieParameter d F x i j ∧ thermalTieParameter d F x i j < 1 := by
  have hm := nThermal_pos d F hx i j
  exact ⟨div_pos hm (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- At the fixed fundamental mode, both the zero and one weights have a
uniform positive lower bound on any positive compact mass interval. -/
theorem thermalTieMonopole_weights_uniform (d : Mesh) (F : Barrier) {x₀ X : ℝ}
    (hx₀ : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc x₀ X, ∀ k : ℕ, k ≤ 1 →
      a ≤ geometricOccupationWeight (thermalTieParameter d F x monopole 0) k := by
  let q x := thermalTieParameter d F x monopole 0
  let w₀ x := 1 - q x
  let w₁ x := w₀ x * q x
  have hx (x : ℝ) (h : x ∈ Set.Icc x₀ X) : 0 < x := hx₀.trans_le h.1
  have hμ := (nThermal_continuousOn d F monopole 0).mono
    (show Set.Icc x₀ X ⊆ Set.Ioi 0 from fun x h => hx x h)
  have hden : ContinuousOn (fun x => 1 + nThermal d F x monopole 0) (Set.Icc x₀ X) :=
    continuousOn_const.add hμ
  have hq : ContinuousOn q (Set.Icc x₀ X) :=
    hμ.div hden (fun x h => by
      have hm := nThermal_pos d F (hx x h) monopole 0
      linarith)
  have hw₀ : ContinuousOn w₀ (Set.Icc x₀ X) := continuousOn_const.sub hq
  have hw₁ : ContinuousOn w₁ (Set.Icc x₀ X) := hw₀.mul hq
  have hn : (Set.Icc x₀ X).Nonempty := ⟨x₀, le_rfl, hX⟩
  obtain ⟨z₀, hz₀, hmin₀⟩ := isCompact_Icc.exists_isMinOn hn hw₀
  obtain ⟨z₁, hz₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hn hw₁
  have hqz₀ := (thermalTieParameter_bounds (d := d) (F := F) (hx z₀ hz₀) monopole 0).2
  obtain ⟨hqz₁₀, hqz₁₁⟩ := thermalTieParameter_bounds (d := d) (F := F) (hx z₁ hz₁) monopole 0
  refine ⟨min (w₀ z₀) (w₁ z₁), lt_min (sub_pos.mpr hqz₀) (mul_pos (sub_pos.mpr hqz₁₁) hqz₁₀), ?_⟩
  intro x hxx k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simpa only [geometricOccupationWeight, pow_zero, mul_one] using
      (min_le_left (w₀ z₀) (w₁ z₁)).trans (hmin₀ hxx)
  · simpa only [geometricOccupationWeight, pow_one] using
      (min_le_right (w₀ z₀) (w₁ z₁)).trans (hmin₁ hxx)

private def frozenTieQ (s : ℕ) (u : t.Port) : ℝ :=
  thermalTieParameter d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1)

/-- Frozen capacity release with a fixed shift from the old record and the conditioning
prefix. The score adds suffix surprisal to this expression. -/
def frozenTieCapacity {n : ℕ} (u : Fin n → t.Port) (s : ℕ) (v : ℝ)
    (a : Fin n → Fin (s₀ + 1)) : ℝ :=
  v + ∑ i, (2 * d.rate * (massLevel d R s / R) * (d.δ * t.freq (u i))) * (a i).val

/-- The score contribution of one frozen occupation. -/
def frozenTieSlope (s : ℕ) (u : t.Port) : ℝ :=
  2 * d.rate * (massLevel d R s / R) * (d.δ * t.freq u) - Real.log (frozenTieQ t s u)

/-- The shared score contribution of all the frequency-one monopoles. -/
def monopoleTieSlope (d : Mesh) (F : Barrier) (x : ℝ) : ℝ :=
  2 * d.rate * x * d.δ - Real.log (thermalTieParameter d F x monopole 0)

theorem frozenTieSlope_monopole (s : ℕ) (u : t.Port) (hi : t.lineAt u = monopole)
    (hj : t.freq u = 1) :
    frozenTieSlope t s u = monopoleTieSlope d F (massLevel d R s / R) := by
  simp [frozenTieSlope, monopoleTieSlope, frozenTieQ, hi, hj]

theorem monopoleTieSlope_lower (d : Mesh) (F : Barrier) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    2 * d.rate * x₀ * d.δ ≤ monopoleTieSlope d F x := by
  obtain ⟨hq₀, hq₁⟩ := thermalTieParameter_bounds (d := d) (F := F) (hx₀.trans_le hx) monopole 0
  have hr := d.positive.2.2.2.2.2.1
  have hδ := d.positive.2.1
  have h : 2 * d.rate * x₀ * d.δ ≤ 2 * d.rate * x * d.δ := by gcongr
  dsimp only [monopoleTieSlope]
  linarith only [h, Real.log_nonpos hq₀.le hq₁.le]

private theorem frozenTie_mass_pos (hR : 0 < R) {s : ℕ} (hs : s ≠ 0) :
    0 < massLevel d R s / R := by
  have hδ := d.positive.2.1
  have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  simp only [massLevel, gap]
  positivity

private theorem frozenTieWeight_pos (hR : 0 < R) {s : ℕ} (hs : s ≠ 0) (u : t.Port) (j : ℕ) :
    0 < contactThermalWeight t u s j := by
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  exact mul_pos (sub_pos.mpr hv₁) (pow_pos hv₀ _)

private theorem frozenTieWeight_sum_le (hR : 0 < R) {s : ℕ} (hs : s ≠ 0) (u : t.Port) :
    (∑ k : Fin (s₀ + 1), contactThermalWeight t u s k.val) ≤ 1 := by
  obtain ⟨hq₀, hq₁⟩ := thermalTieParameter_bounds (d := d) (F := F) (frozenTie_mass_pos (d := d) hR hs)
    (t.lineAt u) (t.freq u - 1)
  simp_rw [contactThermalWeight_eq_geometric_mean t hR u hs]
  change (∑ k : Fin (s₀ + 1), geometricOccupationWeight (frozenTieQ t s u) k.val) ≤ 1
  rw [Fin.sum_univ_eq_sum_range (geometricOccupationWeight (frozenTieQ t s u))]
  have hg := hasSum_geometricOccupationWeight hq₀.le hq₁
  exact (hg.summable.sum_le_tsum _ (fun k _ => mul_nonneg (sub_nonneg.mpr hq₁.le)
    (pow_nonneg hq₀.le k))).trans_eq hg.tsum_eq

/-- Under the frozen product, subtracting log likelihood converts the
capacity term into a sum of fixed coefficients times the counts. -/
theorem frozenTieCapacity_sub_log_eq (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port)
    {s : ℕ} (hs : s ≠ 0) (v : ℝ) (a : Fin n → Fin (s₀ + 1)) :
    frozenTieCapacity t u s v a - Real.log (frozenSuffixOccupationLaw t u s a) =
      (v - ∑ i, Real.log (1 - frozenTieQ t s (u i))) +
        ∑ i, frozenTieSlope t s (u i) * (a i).val := by
  have hlog i : Real.log (contactThermalWeight t (u i) s (a i).val) =
      Real.log (1 - frozenTieQ t s (u i)) + (a i).val * Real.log (frozenTieQ t s (u i)) := by
    obtain ⟨hq₀, hq₁⟩ := thermalTieParameter_bounds (d := d) (F := F) (frozenTie_mass_pos (d := d) hR hs)
      (t.lineAt (u i)) (t.freq (u i) - 1)
    rw [contactThermalWeight_eq_geometric_mean t hR (u i) hs]
    change Real.log ((1 - frozenTieQ t s (u i)) * (frozenTieQ t s (u i)) ^ (a i).val) = _
    change 0 < frozenTieQ t s (u i) at hq₀
    change frozenTieQ t s (u i) < 1 at hq₁
    rw [Real.log_mul (sub_pos.mpr hq₁).ne' (pow_ne_zero _ hq₀.ne'), Real.log_pow]
  rw [frozenSuffixOccupationLaw, Real.log_prod (fun i _ => (frozenTieWeight_pos t hR hs (u i) _).ne')]
  simp only [hlog, Finset.sum_add_distrib, frozenTieCapacity, frozenTieSlope, sub_mul]
  rw [Finset.sum_sub_distrib]
  simp_rw [mul_comm (Real.log (frozenTieQ t s _))]
  ring


/-- Uniform frozen score window at any eligible cut and any independent
shift. The bound uses k copies of the actual frequency-one monopole. -/
theorem frozenThermalTie_window_le (d : Mesh) (F : Barrier) {x₀ X : ℝ}
    (hx₀ : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
      1 ≤ jMax d R → ∀ (cut k : ℕ) (hcut : cut ≤ t.slots * t.rounds)
        (hfit : k * t.slots ≤ cut), 0 < k → ∀ {start : ℕ}, start ≤ s₀ →
        massLevel d R start / R ∈ Set.Icc x₀ X → ∀ (v r : ℝ), 0 ≤ r →
      let u := thermalSuffixPort t cut k hcut hfit
      (∑ a, if |frozenTieCapacity t u start v a - Real.log (frozenSuffixOccupationLaw t u start a)| ≤ r
        then frozenSuffixOccupationLaw t u start a else 0) ≤ C * (r + 1) / Real.sqrt (k : ℝ) := by
  obtain ⟨a, ha, hweights⟩ := thermalTieMonopole_weights_uniform d F hx₀ hX
  let cmin := 2 * d.rate * x₀ * d.δ
  let B := Real.sqrt (Real.pi / (a / Real.pi ^ 2)) / (2 * Real.pi)
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hcmin : 0 < cmin := by dsimp only [cmin]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨(2 / cmin + 1) * B, by positivity, ?_⟩
  intro R s₀ t hR hj cut k hcut hfit hk start hstart hx v r hr₀
  have hs : start ≠ 0 := by
    rintro rfl
    simp only [massLevel, Nat.cast_zero, zero_mul, zero_div] at hx
    exact hx₀.not_ge hx.1
  have hs₀ : s₀ ≠ 0 := fun hz => hs (Nat.eq_zero_of_le_zero (hz ▸ hstart))
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs₀
  let u := thermalSuffixPort t cut k hcut hfit
  let mono (i : Fin (k * t.slots)) := t.lineAt (u i) = monopole ∧ t.freq (u i) = 1
  let em := thermalSuffixMonopoleEquiv t cut k hcut hfit hj
  let e : Fin k ⊕ {i // ¬ mono i} ≃ Fin (k * t.slots) :=
    (Equiv.sumCongr em (Equiv.refl _)).trans (Equiv.sumCompl mono)
  let p (i : Fin (k * t.slots)) (j : Fin (K + 2)) := contactThermalWeight t (u i) start j.val
  let x := massLevel d R start / R
  let c := monopoleTieSlope d F x
  have hc : cmin ≤ c := monopoleTieSlope_lower d F hx₀ hx.1
  have hmono (i : Fin k) : mono (e (Sum.inl i)) := (em i).property
  have hweight (i : Fin k) (j : Fin (K + 2)) (h : j.val ≤ 1) : a ≤ p (e (Sum.inl i)) j := by
    have hu := hmono i
    change a ≤ contactThermalWeight t (u (e (Sum.inl i))) start j.val
    rw [contactThermalWeight_eq_geometric_mean t hR _ hs]
    change t.lineAt (u (e (Sum.inl i))) = monopole ∧ t.freq (u (e (Sum.inl i))) = 1 at hu
    simp only [hu.1, hu.2, Nat.sub_self]
    exact hweights x hx j.val h
  have hwindow := product_window_with_remaining hk e p
    (fun i j => (frozenTieWeight_pos t hR hs (u i) j.val).le)
    (fun i => frozenTieWeight_sum_le t hR hs (u i)) (frozenTieSlope t start ∘ u) hr₀ ha
    (hcmin.trans_le hc) (fun i => hweight i 0 (by simp)) (fun i => hweight i 1 (by simp))
    (fun i => frozenTieSlope_monopole t start _ (hmono i).1 (hmono i).2)
    (v := v - ∑ i, Real.log (1 - frozenTieQ t start (u i)))
  change (∑ a, if |frozenTieCapacity t u start v a - Real.log (frozenSuffixOccupationLaw t u start a)| ≤ r
    then frozenSuffixOccupationLaw t u start a else 0) ≤ _
  simp_rw [frozenTieCapacity_sub_log_eq t hR u hs v]
  refine hwindow.trans ?_
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqrt : Real.sqrt (Real.pi / ((k : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi) =
      B / Real.sqrt (k : ℝ) := by
    rw [show Real.pi / ((k : ℝ) * a / Real.pi ^ 2) =
      (Real.pi / (a / Real.pi ^ 2)) / (k : ℝ) by ring, Real.sqrt_div (by positivity)]
    dsimp only [B]
    ring
  rw [hsqrt]
  have hwidth : 2 * r / c + 1 ≤ (2 / cmin + 1) * (r + 1) := calc
    _ ≤ 2 * r / cmin + 1 := add_le_add_left
      (div_le_div_of_nonneg_left (mul_nonneg zero_le_two hr₀) hcmin hc) _
    _ = (2 / cmin) * r + 1 := by ring
    _ ≤ _ := by
      have h₁ : 0 ≤ 2 / cmin := by positivity
      nlinarith only [h₁, hr₀]
  exact (mul_le_mul_of_nonneg_right hwidth (by positivity)).trans_eq (by ring)

private theorem tieSurprisal_transfer_exception {Ω : Type*} [Fintype Ω] (p q A B : Ω → ℝ)
    (good : Ω → Prop) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) {r e : ℝ} (he : 0 ≤ e)
    (hscore : ∀ x, good x → 0 < p x → 0 < q x → |A x - B x| ≤ e) :
    (∑ x, if |A x - Real.log (p x)| ≤ r then p x else 0) ≤
      (∑ x, if |B x - Real.log (q x)| ≤ r + e + 1 then q x else 0) +
        (∑ x, |p x - q x|) / (1 - Real.exp (-1)) + (∑ x, if good x then 0 else p x) := by
  let A' x := if good x then A x else B x
  have hA' (x : Ω) (hpx : 0 < p x) (hqx : 0 < q x) : |A' x - B x| ≤ e := by
    by_cases hg : good x
    · simpa only [A', ite_eq_left hg] using hscore x hg hpx hqx
    · simpa only [A', ite_eq_right hg, sub_self, abs_zero] using he
  have hp' := surprisalWindow_transfer p q A' B hp hq (r := r) hA'
  refine le_trans ?_ (add_le_add_left hp' _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hg : good x
  · simp [A', hg]
  · simp only [A', ite_eq_right hg]
    by_cases hx : |A x - Real.log (p x)| ≤ r
    · rw [ite_eq_left hx]
      exact le_add_of_nonneg_left (by split_ifs; exacts [hp x, le_rfl])
    · rw [ite_eq_right hx]
      exact add_nonneg (by split_ifs; exacts [hp x, le_rfl]) (hp x)

/-- The actual suffix surprisal window, with the capacity approximation
required only on good words. Exceptional path mass and the likelihood
defect are explicit additive terms. -/
theorem thermalTie_conditional_window_le (d : Mesh) (F : Barrier) {x₀ X : ℝ}
    (hx₀ : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
      1 ≤ jMax d R → ∀ (cut k : ℕ) (hcut : cut ≤ t.slots * t.rounds)
        (hfit : k * t.slots ≤ cut), 0 < k → ∀ {start : ℕ}, start ≤ s₀ →
        massLevel d R start / R ∈ Set.Icc x₀ X → ∀ (v r e : ℝ), 0 ≤ r → 0 ≤ e →
      let u := thermalSuffixPort t cut k hcut hfit
      let p := suffixOccupationLaw t u start
      let q := frozenSuffixOccupationLaw t u start
      ∀ (A : (Fin (k * t.slots) → Fin (s₀ + 1)) → ℝ) (good : (Fin (k * t.slots) → Fin (s₀ + 1)) → Prop),
        (∀ y, good y → 0 < p y → |A y - frozenTieCapacity t u start v y| ≤ e) →
        (∑ y, if |A y - Real.log (p y)| ≤ r then p y else 0) ≤
          C * (r + e + 2) / Real.sqrt (k : ℝ) +
          (∑ y, |p y - q y|) / (1 - Real.exp (-1)) + (∑ y, if good y then 0 else p y) := by
  obtain ⟨C, hC, hbound⟩ := frozenThermalTie_window_le d F hx₀ hX
  refine ⟨C, hC, ?_⟩
  intro R s₀ t hR hj cut k hcut hfit hk start hs₀ hx v r e hr he u p q A good hscore
  have hs : start ≠ 0 := by
    rintro rfl
    simp only [massLevel, Nat.cast_zero, zero_mul, zero_div] at hx
    exact hx₀.not_ge hx.1
  refine (tieSurprisal_transfer_exception p q A (frozenTieCapacity t u start v) good
    (suffixOccupationLaw_nonneg t hR u start) (frozenSuffixOccupationLaw_nonneg t hR u hs) he
    (fun y hy hp _ => hscore y hy hp)).trans ?_
  apply add_le_add_left (add_le_add_left _ _) _
  convert hbound t hR hj cut k hcut hfit hk hs₀ hx v (r + e + 1) (by positivity) using 1; ring


/-- Total integer debit of a suffix word at its scheduled frequencies. -/
def suffixTieDebit {n : ℕ} (u : Fin n → t.Port) (a : Fin n → Fin (s₀ + 1)) : ℕ :=
  ∑ i, (a i).val * t.freq (u i)

theorem suffixTieDebit_le_start (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port)
    {s : ℕ} (a : Fin n → Fin (s₀ + 1)) (h : 0 < suffixOccupationLaw t u s a) :
    suffixTieDebit t u a ≤ s := by
  induction n generalizing s with
  | zero => simp [suffixTieDebit]
  | succ n ih =>
    let A := (a 0).val * t.freq (u 0)
    have h' : 0 < contactLaw t (u 0) s (a 0).val *
        suffixOccupationLaw t (Fin.tail u) (s - A) (Fin.tail a) := h
    have hn := contactLaw_nonneg t hR (u 0) s (a 0).val
    have hp := (mul_pos_iff.mp h').resolve_right (fun hneg => hn.not_gt hneg.1)
    have hA : A ≤ s := contactLaw_support t (u 0) hp.1.ne'
    have ht := ih (Fin.tail u) (a := Fin.tail a) hp.2
    have hsum : suffixTieDebit t u a = A + suffixTieDebit t (Fin.tail u) (Fin.tail a) := by
      rw [suffixTieDebit, Fin.sum_univ_succ]
      rfl
    omega

theorem suffixTieDebit_prefix (path : Path t) {m n : ℕ} (h : m + n ≤ t.slots * t.rounds) :
    prior t path (m + n) =
      prior t path m - suffixTieDebit t (suffixPort t h) (fun i => path (suffixPort t h i)) := by
  induction n generalizing m with
  | zero => simp [suffixTieDebit]
  | succ n ih =>
    have hm : m < t.slots * t.rounds := by omega
    let v : t.Port := ⟨m, hm⟩
    have h' : m + 1 + n ≤ t.slots * t.rounds := by omega
    have he : m + (n + 1) = m + 1 + n := by omega
    have hsplit :
        suffixTieDebit t (suffixPort t h) (fun i => path (suffixPort t h i)) =
          (path v).val * t.freq v +
            suffixTieDebit t (suffixPort t h') (fun i => path (suffixPort t h' i)) := by
      rw [suffixTieDebit, Fin.sum_univ_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hi : suffixPort t h i.succ = suffixPort t h' i := Fin.ext (by
        change m + (i.val + 1) = m + 1 + i.val
        omega)
      rw [hi]
    have hprior : prior t path (m + 1) = prior t path m - (path v).val * t.freq v :=
      prior_succ t path v
    rw [he, ih h', hprior, hsplit, Nat.sub_sub]

/-- The numerical suffix capacity release, using the integer dimensions at
the incoming and debited levels. -/
def actualTieCapacity {n : ℕ} (u : Fin n → t.Port) (s : ℕ) (v : ℝ)
    (a : Fin n → Fin (s₀ + 1)) : ℝ :=
  v + Real.log (D d R s : ℝ) - Real.log (D d R (s - suffixTieDebit t u a) : ℝ)

private theorem tie_log_dimension_rounding (d : Mesh) (R : ℝ) (s : ℕ) :
    |Real.log (D d R s : ℝ) - d.rate * massLevel d R s ^ 2| ≤
      2 * Real.exp (-(d.rate * massLevel d R s ^ 2)) := by
  let z := d.rate * massLevel d R s ^ 2
  let W := (D d R s : ℝ)
  have hW : 0 < W := Nat.cast_pos.mpr (dim_pos d R s)
  have hround : W = (⌊Real.exp z⌋₊ : ℝ) := rfl
  have hhi : W ≤ Real.exp z := hround ▸ Nat.floor_le (Real.exp_nonneg z)
  have hsmall : Real.exp z - W ≤ 1 := by rw [hround]; linarith [Nat.lt_floor_add_one (Real.exp z)]
  have hwide : Real.exp z / 2 ≤ W := by
    have hOne : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr (dim_pos d R s)
    linarith
  change |Real.log W - z| ≤ 2 * Real.exp (-z)
  rw [abs_of_nonpos (sub_nonpos.mpr (by
    simpa only [Real.log_exp] using Real.log_le_log hW hhi)), neg_sub]
  calc
    _ = Real.log (Real.exp z / W) := by rw [Real.log_div (Real.exp_pos z).ne' hW.ne', Real.log_exp]
    _ ≤ Real.exp z / W - 1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos z) hW)
    _ = (Real.exp z - W) / W := by rw [sub_div, div_self hW.ne']
    _ ≤ 1 / (Real.exp z / 2) := (div_le_div_of_nonneg_right hsmall hW.le).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hwide)
    _ = _ := by rw [Real.exp_neg]; ring

/-- On positive-weight words below the cutoff, the true integer capacity
release differs from its frozen linear score by a quadratic debit and
the exponentially small dimension rounding errors. -/
theorem actualTieCapacity_sub_frozen_le (hR : 0 < R) {n K s : ℕ} (u : Fin n → t.Port)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hfloor : 2 * x₀ ≤ massLevel d R s / R)
    (hbudget : suffixFractionBudget d R n K ≤ x₀)
    (v : ℝ) (a : Fin n → Fin (s₀ + 1)) (hgood : ∀ i, (a i).val ≤ K)
    (ha : 0 < suffixOccupationLaw t u s a) :
    |actualTieCapacity t u s v a - frozenTieCapacity t u s v a| ≤
      d.rate * (R * suffixFractionBudget d R n K) ^ 2 +
        4 * Real.exp (-(d.rate * (x₀ * R) ^ 2)) := by
  let debit := suffixTieDebit t u a
  let endLevel := s - debit
  let E := massLevel d R s
  let e := massLevel d R debit
  let E' := massLevel d R endLevel
  let Δ := suffixFractionBudget d R n K
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hde := suffixTieDebit_le_start t hR u a ha
  have hE : E' = E - e := by
    dsimp only [E', E, e, endLevel, massLevel]
    rw [Nat.cast_sub hde, sub_mul]
  have he₀ : 0 ≤ e := by dsimp only [e, massLevel, gap]; positivity
  have hdebit : debit ≤ n * (K * jMax d R) := by
    dsimp only [debit, suffixTieDebit]
    calc
      _ ≤ ∑ _ : Fin n, K * jMax d R := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (hgood i) (show t.freq (u i) ≤ _ from
          (t.whole.mapsTo (Set.mem_univ (t.index (u i)))).2.2)
      _ = _ := by simp
  have he : e ≤ R * Δ := calc
    _ ≤ (↑(n * (K * jMax d R)) : ℝ) * (d.δ / R) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdebit) (by positivity)
    _ = _ := by dsimp only [Δ, suffixFractionBudget]; push_cast; field_simp
  have hfl : 2 * x₀ * R ≤ E := (le_div_iff₀ hR).mp hfloor
  have hfinal : x₀ * R ≤ E' := by
    rw [hE]
    have h := mul_le_mul_of_nonneg_left hbudget hR.le
    change R * Δ ≤ R * x₀ at h
    linarith only [h, he, hfl]
  have hinitial : x₀ * R ≤ E := by nlinarith only [hfl, mul_nonneg hx₀.le hR.le]
  have hround (l : ℕ) (hl : x₀ * R ≤ massLevel d R l) :
      |Real.log (D d R l : ℝ) - d.rate * massLevel d R l ^ 2| ≤
        2 * Real.exp (-(d.rate * (x₀ * R) ^ 2)) :=
    (tie_log_dimension_rounding d R l).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hl 2) hr.le))) zero_le_two)
  have hlinear :
      (∑ i, (2 * d.rate * (E / R) * (d.δ * t.freq (u i))) * ((a i).val : ℝ)) =
        2 * d.rate * E * e := by
    simp only [e, massLevel, gap, debit, suffixTieDebit, Nat.cast_sum, Nat.cast_mul]
    calc
      _ = ∑ i, ((2 * d.rate * E * (d.δ / R)) * (((a i).val : ℝ) * (t.freq (u i) : ℝ))) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hsq : d.rate * e ^ 2 ≤ d.rate * (R * Δ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he₀ he 2) hr.le
  unfold actualTieCapacity frozenTieCapacity
  change |v + Real.log (D d R s : ℝ) - Real.log (D d R endLevel : ℝ) -
    (v + ∑ i, (2 * d.rate * (E / R) * (d.δ * t.freq (u i))) * ((a i).val : ℝ))| ≤ _
  rw [hlinear]
  calc
    _ = |(Real.log (D d R s : ℝ) - d.rate * E ^ 2) -
        (Real.log (D d R endLevel : ℝ) - d.rate * E' ^ 2) - d.rate * e ^ 2| := by
      congr 1
      rw [hE]
      ring
    _ ≤ |(Real.log (D d R s : ℝ) - d.rate * E ^ 2) -
        (Real.log (D d R endLevel : ℝ) - d.rate * E' ^ 2)| + d.rate * e ^ 2 := by
      rw [sub_eq_add_neg _ (d.rate * e ^ 2)]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg (mul_nonneg hr.le (sq_nonneg e))])
    _ ≤ _ := by
      have hro := (abs_sub_le (Real.log (D d R s : ℝ) - d.rate * E ^ 2)
        0 (Real.log (D d R endLevel : ℝ) - d.rate * E' ^ 2))
      simp only [sub_zero, zero_sub, abs_neg] at hro
      linarith only [hro, hround s hinitial, hround endLevel hfinal, hsq]


/-- Reading the full prefix score through the conditioned suffix. The old
shift and the earlier prefix surprisal are constants under this conditioning. -/
theorem actualTieCapacity_sub_log_eq_prefix (path : Path t) {m n : ℕ}
    (h : m + n ≤ t.slots * t.rounds) (v : ℝ)
    (hpre : 0 < pathLaw t path m)
    (ha : 0 < suffixOccupationLaw t (suffixPort t h) (prior t path m) (fun i => path (suffixPort t h i))) :
    actualTieCapacity t (suffixPort t h) (prior t path m)
        (v - Real.log (pathLaw t path m) - Real.log (D d R (prior t path m) : ℝ))
        (fun i => path (suffixPort t h i)) -
      Real.log (suffixOccupationLaw t (suffixPort t h) (prior t path m) (fun i => path (suffixPort t h i))) =
        v - Real.log (pathLaw t path (m + n)) - Real.log (D d R (prior t path (m + n)) : ℝ) := by
  rw [pathLaw_eq_prefix_mul_suffix t path h, Real.log_mul hpre.ne' ha.ne', actualTieCapacity,
    suffixTieDebit_prefix t path h]
  ring

private theorem tie_badWeight_eq {n N K : ℕ} (p : (Fin n → Fin N) → ℝ) :
    (∑ y, @ite ℝ (∀ i, (y i).val ≤ K) (Classical.propDecidable _) 0 (p y)) =
      ∑ y, if ∃ i, K < (y i).val then p y else 0 := by
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ∃ i, K < (y i).val
  · obtain ⟨i, hi⟩ := h
    have hn : ¬ ∀ j, (y j).val ≤ K := fun hall => (hall i).not_gt hi
    rw [ite_eq_right hn, ite_eq_left ⟨i, hi⟩]
  · have hall : ∀ i, (y i).val ≤ K := fun i => Nat.le_of_not_gt fun hi => h ⟨i, hi⟩
    rw [ite_eq_left hall, ite_eq_right h]

/-- Finite conditional version of the tie window with the actual integer-log capacity. The
cutoff and incoming mass guard are explicit. -/
theorem actualThermalTie_conditional_window_le (d : Mesh) (F : Barrier) {x₀ X : ℝ}
    (hx₀ : 0 < x₀) (hX : 2 * x₀ ≤ X) :
    ∃ C A L : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ L ∧
      ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
        Real.log 2 ≤ d.rate * (x₀ * R) ^ 2 → 1 ≤ jMax d R →
        ∀ (cut k K : ℕ) (hcut : cut ≤ t.slots * t.rounds) (hfit : k * t.slots ≤ cut), 0 < k →
          ∀ {start : ℕ}, start ≤ s₀ → massLevel d R start / R ∈ Set.Icc (2 * x₀) X →
          suffixFractionBudget d R (k * t.slots) K ≤ x₀ → ∀ v r : ℝ, 0 ≤ r →
          let u := thermalSuffixPort t cut k hcut hfit
          let p := suffixOccupationLaw t u start
          let Δ := suffixFractionBudget d R (k * t.slots) K
          let g := Real.exp (-(d.rate * x₀ * d.δ))
          let T := 2 * g ^ (K + 1) / (1 - g)
          let E := d.rate * (R * Δ) ^ 2 + 4 * Real.exp (-(d.rate * (x₀ * R) ^ 2))
          (∑ y, if |actualTieCapacity t u start v y - Real.log (p y)| ≤ r then p y else 0) ≤
            C * (r + E + 2) / Real.sqrt (k : ℝ) +
              ((k * t.slots : ℕ) : ℝ) * (A / R ^ 2 + L * Δ + 2 * T) / (1 - Real.exp (-1)) +
              ((k * t.slots : ℕ) : ℝ) * T := by
  have hxX : x₀ ≤ X := (show x₀ ≤ 2 * x₀ by linarith).trans hX
  obtain ⟨C, hC, hwindow⟩ := thermalTie_conditional_window_le d F hx₀ hxX
  obtain ⟨A, L, hA, hL, hfreeze⟩ := suffixOccupationLaw_compact_l1 d F hx₀
  refine ⟨C, A, L, hC, hA, hL, ?_⟩
  intro R s₀ t hR hlarge hj cut k K hcut hfit hk start hs hx hbudget v r hr u p Δ g T E
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact add_nonneg (mul_nonneg d.positive.2.2.2.2.2.1.le (sq_nonneg _)) (by positivity)
  have hx' : massLevel d R start / R ∈ Set.Icc x₀ X :=
    ⟨(show x₀ ≤ 2 * x₀ by linarith).trans hx.1, hx.2⟩
  obtain ⟨htail, hdist⟩ := hfreeze t hR hlarge u hs hx.1 hbudget
  have hgood := hwindow t hR hj cut k hcut hfit hk hs hx' v r E hr hE
    (actualTieCapacity t u start v) (fun y => ∀ i, (y i).val ≤ K)
    (fun y hy hp => actualTieCapacity_sub_frozen_le t hR u hx₀ hx.1 hbudget v y hy hp)
  refine hgood.trans ?_
  have he : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  refine add_le_add (add_le_add (le_refl (C * (r + E + 2) / Real.sqrt (k : ℝ)))
    (div_le_div_of_nonneg_right hdist he)) ?_
  rw [tie_badWeight_eq]
  exact htail


open Filter
open scoped Topology

/-- Conditional short-suffix tie estimate at the scale. The tested score uses the actual
rounded capacity and the actual conditional surprisal. -/
theorem actualThermalTie_eventually_window_le (d : Mesh) (F : Barrier) {x₀ X ε : ℝ}
    (hx₀ : 0 < x₀) (hX : 2 * x₀ ≤ X) (hε : 0 < ε) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀) (cut : ℕ)
        (hcut : cut ≤ t.slots * t.rounds)
        (hfit : ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut)
        {start : ℕ}, start ≤ s₀ → massLevel d R start / R ∈ Set.Icc (2 * x₀) X →
        ∀ v r : ℝ, 0 ≤ r →
          let u := thermalSuffixPort t cut ⌊R ^ (4 / 5 : ℝ)⌋₊ hcut hfit
          let p := suffixOccupationLaw t u start
          (∑ y, if |actualTieCapacity t u start v y - Real.log (p y)| ≤ r then p y else 0) ≤
            C * (r + 1) * R ^ (-2 / 5 : ℝ) + B * R ^ (-2 / 5 + ε) := by
  have hxX : x₀ ≤ X := (show x₀ ≤ 2 * x₀ by linarith).trans hX
  obtain ⟨C, hC, hwin⟩ := thermalTie_conditional_window_le d F hx₀ hxX
  obtain ⟨_, _, _, _, htail⟩ := suffixOccupationLaw_compact_l1 d F hx₀
  obtain ⟨B, hB, htv⟩ := thermalSuffixOccupation_eventually_l1 d F hx₀ hε
  let H := (d.list.card : ℝ) / d.δ
  let c := d.rate * x₀ * d.δ
  let G := 2 / (1 - Real.exp (-c))
  let E := d.rate * H ^ 2 + 4
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hc : 0 < c := mul_pos (mul_pos hr hx₀) hδ
  have hG : 0 ≤ G := div_nonneg zero_le_two
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hgap : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C * (E + 2) * Real.sqrt 2, B / (1 - Real.exp (-1)) + H * G,
    by positivity, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 20 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (H / x₀),
    eventually_ge_atTop (Real.log 2 / (d.rate * x₀ ^ 2)), eventually_jMax_pos d,
    hsmall.eventually (eventually_lt_nhds zero_lt_one),
    (tendsto_rpow_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).eventually (eventually_ge_atTop (2 : ℝ)),
    suffixOccupation_tail_eventually (P := 3) hc, htv]
    with R hR hRΔ hRlog hj hsmallR hRk htailR htvR
  intro s₀ t cut hcut hfit start hs hx v r hr₀ u p
  let k := ⌊R ^ (4 / 5 : ℝ)⌋₊
  let N := k * t.slots
  let K := ⌊(Real.log R) ^ 2⌋₊
  let Δ := suffixFractionBudget d R N K
  have hR₀ := zero_lt_one.trans_le hR
  have hlog : (Real.log R) ^ 2 ≤ R ^ (1 / 20 : ℝ) := by
    change Real.log R ^ (2 : ℝ) / R ^ (1 / 20 : ℝ) < 1 at hsmallR
    rw [Real.rpow_two] at hsmallR
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hR₀ _)).mp hsmallR).le.trans_eq (one_mul _)
  have hlarge : Real.log 2 ≤ d.rate * (x₀ * R) ^ 2 := by
    have h := (div_le_iff₀ (mul_pos hr (sq_pos_of_pos hx₀))).mp hRlog
    have hR' : R ≤ R ^ 2 := by nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hR)]
    calc
      _ ≤ R * (d.rate * x₀ ^ 2) := h
      _ ≤ R ^ 2 * (d.rate * x₀ ^ 2) := mul_le_mul_of_nonneg_right hR' (by positivity)
      _ = _ := by ring
  have hJ : (jMax d R : ℝ) * d.δ ≤ R ^ (1 / 20 : ℝ) :=
    ((le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le))).trans hlog
  have hK : (K : ℝ) ≤ R ^ (1 / 20 : ℝ) := (Nat.floor_le (sq_nonneg _)).trans hlog
  have hN : (N : ℝ) ≤ H * R ^ (17 / 20 : ℝ) := by
    have hk' : (k : ℝ) ≤ R ^ (4 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hR₀.le _)
    have hj' := (le_div_iff₀ hδ).mpr hJ
    dsimp only [N]
    rw [thermalSlots_card]
    push_cast
    calc
      _ ≤ R ^ (4 / 5 : ℝ) * ((d.list.card : ℝ) * (R ^ (1 / 20 : ℝ) / d.δ)) :=
        mul_le_mul hk' (mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = _ := by
        rw [show (17 / 20 : ℝ) = 4 / 5 + 1 / 20 by norm_num, Real.rpow_add hR₀]
        dsimp only [H]
        ring
  have hΔ : Δ ≤ H / R := calc
    _ = (N : ℝ) * K * ((jMax d R : ℝ) * d.δ) / R ^ 2 := by
      dsimp only [Δ, suffixFractionBudget]; ring
    _ ≤ (H * R ^ (17 / 20 : ℝ)) * R ^ (1 / 20 : ℝ) * R ^ (1 / 20 : ℝ) / R ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      apply mul_le_mul _ hJ (by positivity) (by positivity)
      exact mul_le_mul hN hK (Nat.cast_nonneg _) (by positivity)
    _ = H * R ^ (-21 / 20 : ℝ) := by
      rw [mul_assoc H, ← Real.rpow_add hR₀, mul_assoc H, ← Real.rpow_add hR₀,
        mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub hR₀]
      congr 2
      norm_num
    _ ≤ H * R ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (show (-21 / 20 : ℝ) ≤ -1 by norm_num)) hH
    _ = H / R := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hguard : Δ ≤ x₀ := hΔ.trans ((div_le_iff₀ hR₀).mpr (by
    have h := (div_le_iff₀ hx₀).mp hRΔ
    linarith only [h]))
  have hE' : d.rate * (R * Δ) ^ 2 + 4 * Real.exp (-(d.rate * (x₀ * R) ^ 2)) ≤ E := by
    have hb : R * Δ ≤ H := (mul_le_mul_of_nonneg_left hΔ hR₀.le).trans_eq (by field_simp)
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ R * Δ by dsimp only [Δ, suffixFractionBudget]; positivity) hb 2) hr.le
    have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le (sq_nonneg (x₀ * R))))
    dsimp only [E]
    linarith only [h₁, h₂]
  have hk' : R ^ (4 / 5 : ℝ) / 2 ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one (R ^ (4 / 5 : ℝ))
    change R ^ (4 / 5 : ℝ) < (k : ℝ) + 1 at h
    linarith only [h, hRk]
  have hk₀ := (div_pos (Real.rpow_pos_of_pos hR₀ (4 / 5)) zero_lt_two).trans_le hk'
  have hkpos : 0 < k := Nat.cast_pos.mp hk₀
  have hroot : (Real.sqrt (k : ℝ))⁻¹ ≤ Real.sqrt 2 * R ^ (-2 / 5 : ℝ) := calc
    _ ≤ (Real.sqrt (R ^ (4 / 5 : ℝ) / 2))⁻¹ := inv_anti₀
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hk')
    _ = Real.sqrt 2 * R ^ (-2 / 5 : ℝ) := by
      rw [Real.sqrt_div (by positivity), inv_div, Real.sqrt_eq_rpow (R ^ (4 / 5 : ℝ)), ← Real.rpow_mul hR₀.le]
      rw [div_eq_mul_inv, ← Real.rpow_neg hR₀.le]
      norm_num
  have hx' : massLevel d R start / R ∈ Set.Icc x₀ X :=
    ⟨(show x₀ ≤ 2 * x₀ by linarith).trans hx.1, hx.2⟩
  have hwinR := hwin t hR₀ hj cut k hcut hfit hkpos hs hx' v r E hr₀ hE
    (actualTieCapacity t u start v) (fun y => ∀ i, (y i).val ≤ K)
    (fun y hy hp => (actualTieCapacity_sub_frozen_le t hR₀ u hx₀ hx.1 hguard v y hy hp).trans hE')
  have hex := (htail t hR₀ hlarge u hs hx.1 hguard).1
  have hex' : (∑ y, if ∃ i, K < (y i).val then p y else 0) ≤
      H * G * R ^ (-2 / 5 + ε) := by
    have hT : 2 * Real.exp (-c) ^ (K + 1) / (1 - Real.exp (-c)) ≤ G * R ^ (-3 : ℝ) := calc
      _ = G * Real.exp (-c) ^ (K + 1) := by dsimp only [G]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htailR hG
    refine (show (∑ y, if ∃ i, K < (y i).val then p y else 0) ≤
      (N : ℝ) * (2 * Real.exp (-c) ^ (K + 1) / (1 - Real.exp (-c))) from hex).trans ?_
    calc
      _ ≤ (H * R ^ (17 / 20 : ℝ)) * (G * R ^ (-3 : ℝ)) :=
        mul_le_mul hN hT (by
          have h : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
          positivity) (by positivity)
      _ = H * G * R ^ (-43 / 20 : ℝ) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hR₀]
        congr 2
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity)
  have hcap : C * (r + E + 2) / Real.sqrt (k : ℝ) ≤
      C * (E + 2) * Real.sqrt 2 * (r + 1) * R ^ (-2 / 5 : ℝ) := calc
    _ ≤ C * (r + E + 2) * (Real.sqrt 2 * R ^ (-2 / 5 : ℝ)) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ _ := by
      have hh : r + E + 2 ≤ (E + 2) * (r + 1) := by nlinarith only [mul_nonneg hE hr₀, hr₀]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) (by positivity)).trans_eq (by ring)
  have htvr := div_le_div_of_nonneg_right (htvR t cut hcut hfit hs hx.1) hgap.le
  refine hwinR.trans ?_
  rw [tie_badWeight_eq]
  refine (add_le_add (add_le_add hcap htvr) hex').trans_eq ?_
  ring


/-- The particular radius gives the conditional R^(-3/10) tie bound. -/
theorem actualThermalTie_narrow_eventually (d : Mesh) (F : Barrier) {x₀ X : ℝ}
    (hx₀ : 0 < x₀) (hX : 2 * x₀ ≤ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀) (cut : ℕ)
        (hcut : cut ≤ t.slots * t.rounds)
        (hfit : ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut)
        {start : ℕ}, start ≤ s₀ → massLevel d R start / R ∈ Set.Icc (2 * x₀) X →
        ∀ v : ℝ,
          let u := thermalSuffixPort t cut ⌊R ^ (4 / 5 : ℝ)⌋₊ hcut hfit
          let p := suffixOccupationLaw t u start
          (∑ y, if |actualTieCapacity t u start v y - Real.log (p y)| ≤ 2 * R ^ (1 / 10 : ℝ) + 10
            then p y else 0) ≤ C * R ^ (-3 / 10 : ℝ) := by
  obtain ⟨C, B, hC, hB, hwin⟩ := actualThermalTie_eventually_window_le d F hx₀ hX
    (ε := 1 / 20) (by norm_num)
  refine ⟨13 * C + B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hwin] with R hR hwinR
  intro s₀ t cut hcut hfit start hs hx v u p
  have hR₀ := zero_lt_one.trans_le hR
  have hP : 1 ≤ R ^ (1 / 10 : ℝ) := calc
    1 = R ^ (0 : ℝ) := (Real.rpow_zero R).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hw : (2 * R ^ (1 / 10 : ℝ) + 10) + 1 ≤ 13 * R ^ (1 / 10 : ℝ) := by linarith
  refine (hwinR t cut hcut hfit hs hx v (2 * R ^ (1 / 10 : ℝ) + 10) (by positivity)).trans ?_
  calc
    _ ≤ C * (13 * R ^ (1 / 10 : ℝ)) * R ^ (-2 / 5 : ℝ) + B * R ^ (-3 / 10 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR
          (show (-2 / 5 + 1 / 20 : ℝ) ≤ -3 / 10 by norm_num)) hB)
    _ = _ := by
      rw [mul_left_comm C 13, mul_assoc 13, mul_assoc C, ← Real.rpow_add hR₀]
      norm_num
      ring

end QG.Scalar.Records
