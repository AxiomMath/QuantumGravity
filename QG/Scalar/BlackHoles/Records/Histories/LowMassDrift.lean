import QG.Scalar.BlackHoles.Records.Histories.FloorDrift
import QG.Scalar.BlackHoles.Barriers.RadialWaves.MonopoleComparison

/-! A lower bound for the actual finite debit at an ordinary monopole contact. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

/-- Up to the factor of two from integer rounding, the finite dimension
ratio dominates the exponential with its linear mass decrement. -/
theorem dimensionRatio_survival_ge (d : Mesh) {R : ℝ} {s a : ℕ}
    (ha : a ≤ s) :
    Real.exp (-(2 * d.rate * massLevel d R s * massLevel d R a)) / 2 ≤
      (D d R (s - a) : ℝ) / D d R s := by
  let E := massLevel d R s
  let e := massLevel d R a
  let A := Real.exp (d.rate * (E - e) ^ 2)
  let B := Real.exp (d.rate * E ^ 2)
  have hr := d.positive.2.2.2.2.2.1.le
  have hsub : massLevel d R (s - a) = E - e := by
    simp only [massLevel, E, e, Nat.cast_sub ha, sub_mul]
  have hA : (D d R (s - a) : ℝ) = ⌊A⌋₊ := by
    change (⌊Real.exp (d.rate * massLevel d R (s - a) ^ 2)⌋₊ : ℝ) = _
    rw [hsub]
  have hA₁ : (1 : ℝ) ≤ ⌊A⌋₊ := by
    exact_mod_cast Nat.le_floor (n := 1)
      (by simpa only [Nat.cast_one] using Real.one_le_exp (mul_nonneg hr (sq_nonneg (E - e))))
  have hA₂ : A / 2 ≤ (D d R (s - a) : ℝ) := by
    rw [hA]
    linarith [Nat.lt_floor_add_one A]
  have hB : (D d R s : ℝ) ≤ B := Nat.floor_le (Real.exp_nonneg _)
  have hpos : 0 < (D d R s : ℝ) := Nat.cast_pos.mpr (dim_pos d R s)
  have hcurve : -(2 * d.rate * E * e) ≤ d.rate * (E - e) ^ 2 - d.rate * E ^ 2 := by
    nlinarith only [mul_nonneg hr (sq_nonneg e)]
  calc
    _ ≤ Real.exp (d.rate * (E - e)^2 - d.rate * E^2) / 2 :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hcurve) (by norm_num)
    _ = (A / 2) / B := by rw [Real.exp_sub]; change A / B / 2 = _; ring
    _ ≤ (D d R (s - a) : ℝ) / D d R s :=
      (div_le_div_of_nonneg_right hA₂ (Real.exp_pos _).le).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hB)

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Expected debit in integer levels at a contact with vacuum incidence. -/
def contactMeanDebit (u : t.Port) (s : ℕ) : ℝ :=
  ∑ k : Fin (s₀ + 1), ((k.val * t.freq u : ℕ) : ℝ) * contactLaw t u s k.val

theorem contactMeanDebit_eq_occupation (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) (hs₀ : s ≠ 0) (he : ¬ exception t u s) :
    let j := t.freq u
    let z := massLevel d R s * massLevel d R j
    contactMeanDebit t u s = (j : ℝ) * Γ F (t.lineAt u).type (t.lineAt u).degree z *
      ∑ k ∈ Finset.range (s / j), (D d R (s - (k + 1) * j) : ℝ) / D d R s := by
  dsimp only
  have hf (k : Fin (s₀ + 1)) :
      ((k.val * t.freq u : ℕ) : ℝ) * contactLaw t u s k.val =
      (t.freq u : ℝ) * ((k.val : ℝ) * contactLaw t u s k.val) := by
    push_cast
    ring
  simp only [contactMeanDebit, hf, ← Finset.mul_sum]
  rw [contactLaw_mean_occupation t hR u hs hs₀ he, mul_assoc]

/-- Count any N affordable incoming occupations whose linearized entropy
loss is at most one. Each contributes at least exp(-1)/2 to the mean. -/
theorem contactMeanDebit_ge_count (hR : 0 < R) (u : t.Port) {s N : ℕ}
    (hs : s ≤ s₀) (hs₀ : s ≠ 0) (he : ¬ exception t u s)
    (hN : N ≤ s / t.freq u)
    (hsmall : 2 * d.rate * (massLevel d R s * massLevel d R (t.freq u)) * N ≤ 1) :
    let j := t.freq u
    let z := massLevel d R s * massLevel d R j
    (j : ℝ) * Γ F (t.lineAt u).type (t.lineAt u).degree z * (Real.exp (-1) / 2) * N ≤
      contactMeanDebit t u s := by
  let j := t.freq u
  let E := massLevel d R s
  let ω := massLevel d R j
  let w (k : ℕ) := (D d R (s - (k + 1) * j) : ℝ) / D d R s
  have hj : 0 < j := (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hgap := div_pos d.positive.2.1 hR
  have hz : 0 ≤ 2 * d.rate * (E * ω) :=
    mul_nonneg (mul_nonneg (by norm_num) d.positive.2.2.2.2.2.1.le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hgap.le) (mul_nonneg (Nat.cast_nonneg _) hgap.le))
  have hw (k : ℕ) (hk : k ∈ Finset.range N) : Real.exp (-1) / 2 ≤ w k := by
    have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
    have hks : (k + 1) * j ≤ s := (Nat.le_div_iff_mul_le hj).mp (hkN.trans hN)
    have hkz := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkN) hz).trans hsmall
    have heq : massLevel d R ((k + 1) * j) = ((k + 1 : ℕ) : ℝ) * ω := by
      simp only [massLevel, Nat.cast_mul, ω]
      ring
    refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num)).trans
      (dimensionRatio_survival_ge d hks)
    rw [heq]
    change (-1 : ℝ) ≤ -(2 * d.rate * E * (((k + 1 : ℕ) : ℝ) * ω))
    nlinarith only [hkz]
  have hsum : (Real.exp (-1) / 2) * N ≤ ∑ k ∈ Finset.range (s / j), w k := by
    calc
      _ = ∑ _ ∈ Finset.range N, Real.exp (-1) / 2 := by simp [mul_comm]
      _ ≤ ∑ k ∈ Finset.range N, w k := Finset.sum_le_sum hw
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hN)
        (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  dsimp only
  rw [contactMeanDebit_eq_occupation t hR u hs hs₀ he, mul_assoc _ (Real.exp (-1) / 2)]
  exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- At any positive nondegenerate scalar monopole level, a lower bound
linear in the smaller of the affordable and thermal occupation cutoffs.
The hypothesis that the cutoff is at least two pays for downward rounding. -/
theorem monopole_contactMeanDebit_ge (hR : 0 < R) (u : t.Port) (hline : t.lineAt u = monopole)
    {s : ℕ} (hs : s ≤ s₀) (hD : 1 < D d R s)
    (hmin : 2 ≤ min ((s : ℝ) / t.freq u)
      (1 / (2 * d.rate * (massLevel d R s * massLevel d R (t.freq u))))) :
    let j := t.freq u
    let z := massLevel d R s * massLevel d R j
    (j : ℝ) * (16 * z ^ 2 / (1 + 16 * z ^ 2)) * (Real.exp (-1) / 4) *
      min ((s : ℝ) / j) (1 / (2 * d.rate * z)) ≤ contactMeanDebit t u s := by
  let j := t.freq u
  let z := massLevel d R s * massLevel d R j
  let M := min ((s : ℝ) / j) (1 / (2 * d.rate * z))
  let N := ⌊M⌋₊
  have hs₀ : s ≠ 0 := fun hz => by simp [hz, zeroLevel] at hD
  have hordinary : ¬ exception t u s := fun h => hD.ne' h.2.2.2
  have hj : 0 < j := (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hgap := div_pos d.positive.2.1 hR
  have hz : 0 < z := mul_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs₀)) hgap)
    (mul_pos (Nat.cast_pos.mpr hj) hgap)
  have hq := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) d.positive.2.2.2.2.2.1) hz
  have hM₂ : 2 ≤ M := hmin
  have hNM : (N : ℝ) ≤ M := Nat.floor_le (by linarith only [hM₂])
  have hMN : M / 2 ≤ (N : ℝ) := by
    have hstep : M < (N : ℝ) + 1 := Nat.lt_floor_add_one M
    linarith only [hstep, hM₂]
  have hN : N ≤ s / j := (Nat.le_div_iff_mul_le hj).mpr (by
    exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hj)).mp (hNM.trans (min_le_left _ _)))
  have hsmall : 2 * d.rate * z * N ≤ 1 := by
    rw [mul_comm (2 * d.rate * z)]
    exact (le_div_iff₀ hq).mp (hNM.trans (min_le_right _ _))
  have hΓ : 16 * z ^ 2 / (1 + 16 * z ^ 2) ≤
      Γ F (t.lineAt u).type (t.lineAt u).degree z := by
    rw [hline]
    exact QG.Scalar.Barriers.gamma_monopole_static F hz
  have hlo : 0 ≤ 16 * z ^ 2 / (1 + 16 * z ^ 2) := by positivity
  have hexp : 0 ≤ Real.exp (-1) / 2 := div_nonneg (Real.exp_nonneg _) (by norm_num)
  dsimp only
  calc
    _ = (j : ℝ) * (16 * z ^ 2 / (1 + 16 * z ^ 2)) * (Real.exp (-1) / 2) * (M / 2) := by
      change (j : ℝ) * (16 * z ^ 2 / (1 + 16 * z ^ 2)) * (Real.exp (-1) / 4) * M = _
      ring
    _ ≤ (j : ℝ) * (16 * z ^ 2 / (1 + 16 * z ^ 2)) * (Real.exp (-1) / 2) * N :=
      mul_le_mul_of_nonneg_left hMN (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlo) hexp)
    _ ≤ (j : ℝ) * Γ F (t.lineAt u).type (t.lineAt u).degree z * (Real.exp (-1) / 2) * N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) hexp)
        (Nat.cast_nonneg _)
    _ ≤ _ := contactMeanDebit_ge_count t hR u hs hs₀ hordinary hN hsmall

/-- Dimension greater than one gives a positive lower energy bound at each
fixed mesh. This is the exact lower bound supplied by the integer floor. -/
theorem massLevel_sq_ge_of_one_lt_dimension (d : Mesh) {R : ℝ} {s : ℕ}
    (hD : 1 < D d R s) : Real.log 2 / d.rate ≤ massLevel d R s ^ 2 := by
  have hr := d.positive.2.2.2.2.2.1
  have h₁ : (2 : ℝ) ≤ (D d R s : ℝ) := by exact_mod_cast hD
  have h₂ : (D d R s : ℝ) ≤ Real.exp (d.rate * massLevel d R s ^ 2) :=
    Nat.floor_le (Real.exp_nonneg _)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (h₁.trans h₂)
  rw [Real.log_exp] at hlog
  exact (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hlog)

/-- At small energy-frequency product, each nondegenerate monopole port
pays a physical mean debit proportional to Eω². The cutoff and constant
depend only on the mesh rate. -/
theorem monopole_contactMeanMassDebit_smallProduct (hR : 0 < R) (u : t.Port)
    (hline : t.lineAt u = monopole) {s : ℕ} (hs : s ≤ s₀) (hD : 1 < D d R s)
    (hsmall : massLevel d R s * massLevel d R (t.freq u) ≤ 1 / 4)
    (hsize : 2 * (massLevel d R s * massLevel d R (t.freq u)) ≤
      min (Real.log 2 / d.rate) (1 / (2 * d.rate))) :
    let E := massLevel d R s
    let ω := massLevel d R (t.freq u)
    let c := min (Real.log 2 / d.rate) (1 / (2 * d.rate))
    2 * Real.exp (-1) * c * E * ω ^ 2 ≤ gap d R * contactMeanDebit t u s := by
  let j := t.freq u
  let E := massLevel d R s
  let ω := massLevel d R j
  let z := E * ω
  let c := min (Real.log 2 / d.rate) (1 / (2 * d.rate))
  let M := min ((s : ℝ) / j) (1 / (2 * d.rate * z))
  have hr := d.positive.2.2.2.2.2.1
  have hgap := div_pos d.positive.2.1 hR
  have hj : 0 < j := (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hs₀ : s ≠ 0 := fun h => by simp [h, zeroLevel] at hD
  have hz : 0 < z :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs₀)) hgap) (mul_pos hj' hgap)
  have hmass := massLevel_sq_ge_of_one_lt_dimension d hD
  have hcM : c ≤ z * M := by
    have hE : z * ((s : ℝ) / j) = E ^ 2 := by
      dsimp [z, ω, E, massLevel]
      field_simp [hj'.ne']
    have hcut : z * (1 / (2 * d.rate * z)) = 1 / (2 * d.rate) := by
      field_simp [hz.ne', hr.ne']
    dsimp only [M]
    rw [mul_min_of_nonneg _ _ hz.le, hE, hcut]
    exact min_le_min hmass le_rfl
  have hM₂ : 2 ≤ M := (mul_le_mul_iff_right₀ hz).mp
    (by simpa only [mul_comm z (2 : ℝ)] using hsize.trans hcM)
  have htrans : 8 * z ^ 2 ≤ 16 * z ^ 2 / (1 + 16 * z ^ 2) := by
    have hz2 : z ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hz.le hsmall 2
    have hden : 1 + 16 * z ^ 2 ≤ 2 := by linarith
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (8 * z ^ 2) * 2 := mul_le_mul_of_nonneg_left hden (by positivity)
      _ = _ := by ring
  have hbase : (j : ℝ) * (8 * z ^ 2) * (Real.exp (-1) / 4) * M ≤ contactMeanDebit t u s :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htrans hj'.le) (by positivity))
      (show 0 ≤ M by linarith only [hM₂])).trans
      (monopole_contactMeanDebit_ge t hR u hline hs hD hM₂)
  have hjω : (j : ℝ) * gap d R = ω := rfl
  change 2 * Real.exp (-1) * c * E * ω ^ 2 ≤ _
  calc
    _ = (2 * Real.exp (-1) * z * ω) * c := by dsimp only [z]; ring
    _ ≤ (2 * Real.exp (-1) * z * ω) * (z * M) :=
      mul_le_mul_of_nonneg_left hcM (mul_nonneg (mul_nonneg (by positivity) hz.le)
        (mul_nonneg hj'.le hgap.le))
    _ = gap d R * ((j : ℝ) * (8 * z ^ 2) * (Real.exp (-1) / 4) * M) := by
      rw [← hjω]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase hgap.le

end QG.Scalar.Records
