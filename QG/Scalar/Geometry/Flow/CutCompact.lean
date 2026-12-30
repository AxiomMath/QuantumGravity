import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Interpolation upgrades physical Cauchy control under uniform higher bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

theorem xNorm_sub_le_add {m : ℕ} {u v : Amp} (hu : X m u) (hv : X m v) :
    xNorm m (u - v) ≤ xNorm m u + xNorm m v := by
  change normAmp (xWeight m (u - v)) ≤ normAmp (xWeight m u) + normAmp (xWeight m v)
  rw [xWeight_sub]
  exact normAmp_sub_le_add hu hv

/-- Splitting at a positive bracket scale controls a weighted norm by
the low-order norm and a small multiple of the next-order norm. -/
theorem xNorm_split_bound {m : ℕ} {y : Amp} {A : ℝ} (hA : 0 < A) (hy : X (m + 1) y) :
    xNorm m y ≤ A ^ m * normAmp y + A⁻¹ * xNorm (m + 1) y := by
  let S := {k : Space3 | bracket k ≤ A}
  let w (k : Space3) := bracket k ^ m
  let wL := S.indicator w
  let wH := Sᶜ.indicator w
  have hb (k : Space3) : 0 < bracket k := by unfold bracket; positivity
  have hbr : Measurable bracket := by unfold bracket; fun_prop
  have hS : MeasurableSet S := measurableSet_le hbr measurable_const
  have hw : Measurable w := hbr.pow_const m
  have hL (k : Space3) : |wL k| ≤ A ^ m * bracket k ^ 0 := by
    change |S.indicator w k| ≤ _
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk, pow_zero, mul_one]
      exact (abs_of_nonneg (pow_nonneg (hb k).le _)).le.trans
        (pow_le_pow_left₀ (hb k).le hk _)
    · rw [indicator_of_notMem hk, abs_zero]
      positivity
  have hH (k : Space3) : |wH k| ≤ A⁻¹ * bracket k ^ (m + 1) := by
    change |Sᶜ.indicator w k| ≤ _
    by_cases hk : k ∈ S
    · have hk' : k ∉ Sᶜ := notMem_compl_iff.mpr hk
      rw [indicator_of_notMem hk', abs_zero]
      exact mul_nonneg (inv_nonneg.mpr hA.le) (pow_nonneg (hb k).le _)
    · have hk' : k ∈ Sᶜ := hk
      have hAk : A ≤ bracket k := le_of_not_ge hk
      rw [indicator_of_mem hk', abs_of_nonneg (pow_nonneg (hb k).le _)]
      change bracket k ^ m ≤ A⁻¹ * bracket k ^ (m + 1)
      rw [← div_eq_inv_mul, le_div_iff₀ hA, pow_succ]
      exact mul_le_mul_of_nonneg_left hAk (pow_nonneg (hb k).le _)
  have h0 := (lower_X (n := 0) (Nat.zero_le _) hy).1
  have hl := weighted_amplitude_of_X h0 (hw.indicator hS) hL
  have hh := weighted_amplitude_of_X hy (hw.indicator hS.compl) hH
  have he : xWeight m y = weightedAmp y wL + weightedAmp y wH := by
    funext k
    by_cases hk : k ∈ S <;> simp [xWeight, weightedAmp, wL, wH, w, hk]
  have hz : xWeight 0 y = y := by
    funext k
    simp [xWeight, weightedAmp]
  rw [xNorm, he, ← ampLp_norm (amplitude_add hl.1 hh.1), ampLp_add hl.1 hh.1]
  refine (norm_add_le _ _).trans ?_
  rw [ampLp_norm hl.1, ampLp_norm hh.1]
  exact add_le_add (hl.2.trans_eq (by simp only [xNorm, hz])) hh.2

/-- Uniform physical Cauchy control, together with one uniform higher-order
bound per order, implies uniform Cauchy control in all phase coordinates. -/
theorem coordinate_cauchy_of_physical_cauchy {ι : Type} {S : Set ι} {u : ℕ → ι → Amp}
    (hu : ∀ n t, t ∈ S → SmoothEnergy (u n t))
    (hB : ∀ m, ∃ K : ℝ, ∀ n t, t ∈ S → xNorm m (u n t) ≤ K)
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ S,
      normAmp (u n t - u j t) ≤ ε) :
    ∀ m, UniformCauchySeqOn (fun n t => coordinates m (u n t)) atTop S := by
  intro m
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := hB (m + 1)
  let L := max 1 K
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  let A := 1 + 8 * L / ε
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (by norm_num) hL) hε.le)
  have hscale : A⁻¹ * (2 * L) ≤ ε / 4 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hA]
    have hEq : (ε / 4) * A = ε / 4 + 2 * L := by
      dsimp only [A]
      field_simp [hε.ne']
      ring
    rw [hEq]
    linarith only [hε]
  let δ := (ε / 4) / A ^ m
  have hδ : 0 < δ := div_pos (div_pos hε (by norm_num)) (pow_pos hA _)
  obtain ⟨N, hN⟩ := hc δ hδ
  refine ⟨N, ?_⟩
  intro n hn j hj t ht
  have hnx := hu n t ht
  have hjx := hu j t ht
  have hxHi := x_sub (hnx (m + 1)) (hjx (m + 1))
  have hxLo := x_sub (hnx m) (hjx m)
  have hh : xNorm (m + 1) (u n t - u j t) ≤ 2 * L :=
    (xNorm_sub_le_add (hnx _) (hjx _)).trans
      (by linarith only [(hK n t ht).trans (le_max_right 1 K), (hK j t ht).trans (le_max_right 1 K)])
  have hδ' : A ^ m * δ = ε / 4 := by
    rw [mul_comm, show δ = (ε / 4) / A ^ m from rfl,
      div_mul_cancel₀ _ (pow_ne_zero _ hA.ne')]
  rw [dist_eq_norm, ← coordinates_sub (hnx m) (hjx m)]
  calc
    _ ≤ xNorm m (u n t - u j t) := coordinates_norm_le_xNorm hxLo
    _ ≤ A ^ m * normAmp (u n t - u j t) + A⁻¹ * xNorm (m + 1) (u n t - u j t) :=
      xNorm_split_bound hA hxHi
    _ ≤ A ^ m * δ + A⁻¹ * (2 * L) := add_le_add
      (mul_le_mul_of_nonneg_left (hN n hn j hj t ht) (pow_nonneg hA.le _))
      (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hA.le))
    _ < ε := by rw [hδ']; linarith only [hscale, hε]

theorem xNorm_le_of_coordinates_tendsto {m : ℕ} {u : ℕ → Amp} {v : Amp} {K : ℝ}
    (hu : ∀ n, X m (u n)) (hv : X m v)
    (hK : ∀ n, xNorm m (u n) ≤ K)
    (h : Tendsto (fun n => coordinates m (u n)) atTop (𝓝 (coordinates m v))) :
    xNorm m v ≤ K := by
  have hlim : Tendsto (fun n => xNorm m (u n - v) + K) atTop (𝓝 K) := by
    simpa only [zero_add] using (xNorm_sub_tendsto_of_coordinates hv (Eventually.of_forall hu) h).add_const K
  apply ge_of_tendsto' hlim
  intro n
  calc
    xNorm m v = xNorm m (u n - (u n - v)) := by rw [sub_sub_cancel]
    _ ≤ xNorm m (u n) + xNorm m (u n - v) := xNorm_sub_le_add (hu n) (x_sub (hu n) hv)
    _ ≤ _ := by linarith only [hK n]

end QG.Scalar.Geometry.Dirichlet
