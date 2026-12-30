import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenProjection

/-! Occupation and energy support of the upper frozen-count events. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {x : Realized c}

/-- At bounded physical energy the frozen count bounds the occupation up to
a uniform additive error. -/
theorem upperFrozenCount_sector_le_add_of_boundedEnergy {u : ℝ} (hu : 1 ≤ u)
    {v : x.H.E} (hv : boundedEnergy x (c.mass * u) v) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      n ≤ upperFrozenCount c u (c.hbar • k) + ⌈(1+u)^66⌉₊ := by
  let K := ⌈(1+u)^66⌉₊
  have hbase : 1 ≤ 1 + u := by linarith
  by_cases hn : 2 ≤ n
  · have hK : u * (1+u)^64 ≤ (K : ℝ) := calc
      _ ≤ (1+u) * (1+u)^64 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1+u)^65 := (pow_succ' (1+u) 64).symm
      _ ≤ (1+u)^66 := pow_le_pow_right₀ hbase (by norm_num)
      _ ≤ _ := Nat.le_ceil _
    have hmass : ∀ᵐ k : Shell n ∂volume, massShell (c.hbar • k) :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne').ae
        (ae_shell_massShell c hn)
    have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    filter_upwards [(boundedEnergy_iff (c.mass * u) v).mp hv n, hmass] with k henergy hshell hne
    have htime : (total (c.hbar • k)).1 ≤ c.mass * u := by
      rw [← freeTotal_eq_total c]
      exact le_of_not_gt (fun h => hne (henergy h))
    have he : (total (c.hbar • k)).1 / c.mass ≤ u :=
      (div_le_iff₀ hc).mpr (htime.trans_eq (mul_comm _ _))
    have hreal := (upperFrozenCount_complement_le c (c.hbar • k)
      (future_total_of_massShell hshell) he).trans hK
    have hnat : n - upperFrozenCount c u (c.hbar • k) ≤ K := by exact_mod_cast hreal
    change n ≤ upperFrozenCount c u (c.hbar • k) + K
    omega
  · have hreal : (1 : ℝ) ≤ (K : ℝ) := (one_le_pow₀ hbase).trans (Nat.le_ceil _)
    have hK : 1 ≤ K := by exact_mod_cast hreal
    exact Eventually.of_forall fun k _ => by
      change n ≤ upperFrozenCount c u (c.hbar • k) + K
      omega

theorem upperFrozenSpectral_singleton_finiteCount {u : ℝ} (hu : 1 ≤ u)
    {v : x.H.E} (hv : boundedEnergy x (c.mass * u) v) (i : ℕ) :
    finiteCount x (i + ⌈(1+u)^66⌉₊) ((upperFrozenSpectral x u).P {i} v) := by
  apply (finiteCount_iff _ _).mpr
  intro n hn
  filter_upwards [upperFrozenSpectral_wave x u {i} n v,
    upperFrozenCount_sector_le_add_of_boundedEnergy hu hv n] with k hw hbound
  rw [hw]
  split
  next hi =>
    by_contra hz
    have h := hbound (by simpa only [Pi.zero_apply] using hz)
    rw [mem_singleton_iff] at hi
    rw [hi] at h
    exact (not_le_of_gt hn) h
  next _ => rfl

theorem upperFrozenSpectral_Iic_apply_of_finiteCount (u : ℝ) {N : ℕ} {v : x.H.E}
    (hv : finiteCount x N v) :
    (upperFrozenSpectral x u).P (Iic N) v = v := by
  apply wave_extensionality x.F
  intro n
  by_cases hn : n ≤ N
  · filter_upwards [upperFrozenSpectral_wave x u (Iic N) n v] with k hw
    have hcount : upperFrozenCount c u (c.hbar • k) ≤ n := by
      unfold upperFrozenCount
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
    have hmem : upperFrozenCount c u (c.hbar • k) ∈ Iic N := hcount.trans hn
    exact hw.trans (ite_eq_left hmem)
  · filter_upwards [upperFrozenSpectral_wave x u (Iic N) n v,
      (finiteCount_iff N v).mp hv n (lt_of_not_ge hn)] with k hw hz
    rw [hw, hz]
    simp only [Pi.zero_apply, ite_self]

private theorem upperFrozenSpectral_energy_commute (x : Realized c) (u : ℝ) (B : Set ℕ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Commute ((upperFrozenSpectral x u).P B) (x.F.energy.P E) := by
  rw [x.F.totalEnergy E hE]
  exact upperFrozenSpectral_charge_commute x u B (measurable_fst hE)

theorem upperFrozenSpectral_boundedEnergy (u : ℝ) (B : Set ℕ) {D : ℝ} {v : x.H.E}
    (hv : boundedEnergy x D v) :
    boundedEnergy x D ((upperFrozenSpectral x u).P B v) := by
  have h := DFunLike.congr_fun
    (upperFrozenSpectral_energy_commute x u B (measurableSet_Iic (a := D))).symm.eq v
  change x.F.energy.P (Iic D) ((upperFrozenSpectral x u).P B v) =
    (upperFrozenSpectral x u).P B (x.F.energy.P (Iic D) v) at h
  exact h.trans (congrArg ((upperFrozenSpectral x u).P B) hv)

theorem upperFrozenSpectral_finiteCount (u : ℝ) (B : Set ℕ) {N : ℕ} {v : x.H.E}
    (hv : finiteCount x N v) :
    finiteCount x N ((upperFrozenSpectral x u).P B v) := by
  have h := DFunLike.congr_fun
    (upperFrozenSpectral_number_commute x u B (measurableSet_Iic (a := (N : ℝ)))).symm.eq v
  change x.F.number.P (Iic (N : ℝ)) ((upperFrozenSpectral x u).P B v) =
    (upperFrozenSpectral x u).P B (x.F.number.P (Iic (N : ℝ)) v) at h
  exact h.trans (congrArg ((upperFrozenSpectral x u).P B) hv)

theorem upperFrozenSpectral_cellProjection_commute (x : Realized c) (u : ℝ)
    (B : Set ℕ) (M : UpperMesh) (j : ℕ) :
    Commute ((upperFrozenSpectral x u).P B) (cellProjection x M j) :=
  upperFrozenSpectral_energy_commute x u B
    ((continuous_id.div_const c.mass).measurable measurableSet_Ico)

end QG.Scalar.Scattering
