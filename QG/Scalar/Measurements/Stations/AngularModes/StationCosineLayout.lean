import QG.Scalar.Measurements.Stations.AngularModes.StationCosine

/-! Smooth two-period weights and their passive radial completion. -/

noncomputable section

open Set QG.ScalarModel.Shares
open scoped BigOperators InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def stationCosineAngle (t : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition (2 * t - 1 / 2)

/-- A smooth weight in units of one period. It joins the first period's
sine to the second period's cosine and vanishes near the outer endpoints. -/
def stationCosineWeight (t : ℝ) : ℝ :=
  Real.sin (stationCosineAngle t) * Real.cos (stationCosineAngle (t - 1))

theorem stationCosineWeight_smooth {n : ℕ∞} : ContDiff ℝ n stationCosineWeight := by
  unfold stationCosineWeight stationCosineAngle
  fun_prop

theorem stationCosineWeight_support :
    tsupport stationCosineWeight ⊆ Icc (1 / 4 : ℝ) (7 / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra h
  change stationCosineWeight t ≠ 0 at ht
  simp only [mem_Icc, not_and_or, not_le] at h
  apply ht
  rcases h with h | h
  · have hs : 2*t - 1/2 ≤ 0 := by linarith
    unfold stationCosineWeight stationCosineAngle
    rw [Real.smoothTransition.zero_of_nonpos hs, mul_zero, Real.sin_zero, zero_mul]
  · have ho : 1 ≤ 2*(t-1) - 1/2 := by linarith
    unfold stationCosineWeight stationCosineAngle
    rw [Real.smoothTransition.one_of_one_le ho, mul_one, Real.cos_pi_div_two, mul_zero]

theorem stationCosineWeight_lower :
    ∃ c > (0 : ℝ), ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), c ≤ stationCosineWeight t := by
  have htPos (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
      0 < stationCosineWeight t := by
    have hs : 0 < 2 * t - 1 / 2 := by linarith only [ht.1]
    have ho : 2 * (t-1) - 1 / 2 < 1 := by linarith only [ht.2]
    have hs₁ := Real.smoothTransition.le_one (2*t-1/2)
    have ho₀ := Real.smoothTransition.nonneg (2*(t-1)-1/2)
    have hπ := Real.pi_div_two_pos
    unfold stationCosineWeight stationCosineAngle
    apply mul_pos
    · exact Real.sin_pos_of_pos_of_lt_pi
        (mul_pos hπ (Real.smoothTransition.pos_of_pos hs))
        ((mul_le_mul_of_nonneg_left hs₁ hπ.le).trans_lt (by linarith))
    · apply Real.cos_pos_of_mem_Ioo
      constructor
      · exact (neg_neg_of_pos hπ).trans_le (mul_nonneg hπ.le ho₀)
      · simpa only [mul_one] using
          mul_lt_mul_of_pos_left (Real.smoothTransition.lt_one_of_lt_one ho) hπ
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (1 / 2 : ℝ) (3 / 2)).Nonempty from ⟨1, by norm_num⟩)
    (stationCosineWeight_smooth (n := 0)).continuous.continuousOn
  exact ⟨stationCosineWeight t, htPos t ht, fun _ hs => hmin hs⟩

theorem stationCosineWeight_pair {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stationCosineWeight t ^ 2 + stationCosineWeight (t + 1) ^ 2 = 1 := by
  have hs : 2 * (t-1) - 1/2 ≤ 0 := by linarith only [ht.2]
  have ho : 1 ≤ 2 * (t+1) - 1/2 := by linarith only [ht.1]
  have hz : stationCosineAngle (t-1) = 0 := by
    unfold stationCosineAngle
    rw [Real.smoothTransition.zero_of_nonpos hs, mul_zero]
  have hπ : stationCosineAngle (t+1) = Real.pi / 2 := by
    unfold stationCosineAngle
    rw [Real.smoothTransition.one_of_one_le ho, mul_one]
  simp only [stationCosineWeight, hz, hπ, Real.cos_zero, Real.sin_pi_div_two,
    mul_one, one_mul, add_sub_cancel_right, Real.sin_sq_add_cos_sq]

/-- The selected real coefficient is P⁻¹/² times the sampled smooth
weight and cosine, with the factor √2 absorbed into the normalization. -/
def stationCosineCoefficient (P : ℕ) (l x : ℝ) : ℝ :=
  Real.sqrt (2 / P) * stationCosineWeight (x / P) * stationCosine P l x

/-- The sine and cosine weights on adjacent periods add to one in
squares at each residue. The selected weighted columns have unit Gram. -/
theorem stationCosine_weighted_gram {N : ℕ} (k : Scale N) (i j : Fin k.rows) :
    let P := stationCosinePeriod k
    ∑ r : Fin (P+P), stationCosineCoefficient P (stationCosineFrequency i) r.val *
      stationCosineCoefficient P (stationCosineFrequency j) r.val =
      if i = j then 1 else 0 := by
  classical
  let P := stationCosinePeriod k
  have hP : 0 < P := Nat.mul_pos (by decide) k.usable.2.2.1
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  let f (r : Fin (P+P)) :=
    stationCosineCoefficient P (stationCosineFrequency i) r.val *
      stationCosineCoefficient P (stationCosineFrequency j) r.val
  change ∑ r, f r = _
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  have hTerm (r : Fin P) :
      f (Fin.castAdd P r) + f (Fin.natAdd P r) =
        (2 / (P : ℝ)) *
          (stationCosine P (stationCosineFrequency i) r.val *
           stationCosine P (stationCosineFrequency j) r.val) := by
    have ht : (r.val : ℝ) / P ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr
        (Nat.cast_le.mpr r.isLt.le)⟩
    have hShift : ((P : ℝ) + r.val) / P = (r.val : ℝ) / P + 1 := by
      rw [add_div, div_self hp.ne', add_comm]
    have hPhase (q : Fin k.rows) :
        stationCosine P (stationCosineFrequency q) ((P : ℝ) + r.val) =
          stationCosine P (stationCosineFrequency q) r.val := by
      rw [add_comm]
      exact_mod_cast stationCosine_add_period P hP (stationCosineFrequency q : ℤ) r.val
    let a := Real.sqrt (2 / P)
    let u := stationCosineWeight ((r.val : ℝ) / P)
    let v := stationCosineWeight ((r.val : ℝ) / P + 1)
    have hNorm : a ^ 2 = 2 / P := Real.sq_sqrt (div_nonneg (by norm_num) hp.le)
    have hu : u ^ 2 + v ^ 2 = 1 := stationCosineWeight_pair ht
    simp only [f, Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add, stationCosineCoefficient]
    rw [hShift, hPhase, hPhase]
    have hFactor (x y : ℝ) :
        (a * u * x) * (a * u * y) + (a * v * x) * (a * v * y) =
          (2 / (P : ℝ)) * (x * y) := by
      calc
        _ = a^2 * (u^2+v^2) * (x*y) := by ring
        _ = _ := by rw [hNorm, hu, mul_one]
    exact hFactor _ _
  simp_rw [hTerm, ← Finset.mul_sum]
  have hGram := stationCosine_period_gram k i j
  change (∑ r : Fin P, stationCosine P (stationCosineFrequency i) r.val *
    stationCosine P (stationCosineFrequency j) r.val) =
      (if i = j then (P : ℝ) / 2 else 0) at hGram
  rw [hGram]
  split_ifs
  · field_simp
  · simp

private theorem extend_stationColumns {R m : ℕ} (select : Fin m ↪ Fin R)
    (col : Fin m → EuclideanSpace ℝ (Fin R))
    (hCol : Orthonormal ℝ col) :
    ∃ U : Matrix (Fin R) (Fin R) ℝ,
      Uᵀ * U = 1 ∧ ∀ r i, U r (select i) = col i r := by
  classical
  let v := Function.extend select col (fun _ => 0)
  let s : Set (Fin R) := range select
  let e : Fin m ≃ s := Equiv.ofInjective select select.injective
  have hv (i : Fin m) : v (select i) = col i := select.injective.extend_apply _ _ _
  have hRestrict : Orthonormal ℝ (s.domRestrict v) := by
    have he : s.domRestrict v = col ∘ e.symm := by
      funext x
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      exact hv i
    rw [he]
    exact hCol.comp _ e.symm.injective
  obtain ⟨basis, hbasis⟩ := hRestrict.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  let U : Matrix (Fin R) (Fin R) ℝ := Matrix.of (fun r i => basis i r)
  refine ⟨U, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := (orthonormal_iff_ite.mp basis.orthonormal) i j
    simpa only [U, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using h
  · intro r i
    change basis (select i) r = col i r
    rw [hbasis (select i) ⟨i, rfl⟩, hv]

/-- The same real passive matrix applies on every disk and band. Every
selected column retains the explicit smooth, high-frequency samples. -/
theorem stationCosine_layout_exists {N : ℕ} (k : Scale N) :
    ∃ A : Canonical.StationRows.Layout k,
      A.rows = stationCosinePeriod k + stationCosinePeriod k ∧
      (∀ j d r i, A.mixing j d r (A.select i) =
        stationCosineCoefficient (stationCosinePeriod k) (stationCosineFrequency i) r.val) ∧
      (∀ j d j' d', A.mixing j d = A.mixing j' d') := by
  classical
  let P := stationCosinePeriod k
  let R := P+P
  have hR : k.rows < R := by
    have hm := k.usable.2.2.1
    dsimp only [R, P, stationCosinePeriod]
    omega
  let select : Fin k.rows ↪ Fin R := Fin.castLEEmb hR.le
  let col (i : Fin k.rows) : EuclideanSpace ℝ (Fin R) := WithLp.toLp 2
    (fun r => stationCosineCoefficient P (stationCosineFrequency i) r.val)
  have hCol : Orthonormal ℝ col := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa only [col, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      WithLp.ofLp_toLp, mul_comm] using stationCosine_weighted_gram k i j
  obtain ⟨U, hU, hSelect⟩ := extend_stationColumns select col hCol
  exact ⟨⟨R, hR, select, fun _ _ => U, fun _ _ => hU⟩, rfl, fun _ _ => hSelect,
    fun _ _ _ _ => rfl⟩

end QG.Scalar.Measurements.Stations
