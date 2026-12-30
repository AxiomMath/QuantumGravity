import QG.Approximation.FiniteNets.PlainSpectrum

/-! Approximation by a common open frequency annulus. The inner boundary excludes the low-frequency singularity. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

theorem momentum_norm (u : MomentumLp) : ‖u‖ ^ 2 = ∫ k, ‖u k‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun k => (norm_sq_eq_re_inner (𝕜 := ℂ) (u k)).symm)

theorem momentum_zero {f : ℕ → MomentumLp} (u : MomentumLp)
    (hb : ∀ n, ∀ᵐ k ∂volume, ‖f n k‖ ≤ ‖u k‖)
    (hz : ∀ᵐ k ∂volume, ∀ᶠ n in atTop, f n k = 0) :
    Tendsto (fun n => ‖f n‖) atTop (𝓝 0) := by
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hv : Tendsto (fun n => ‖f n‖^2) atTop (𝓝 0) := by
    simp_rw [momentum_norm]
    have hlim : Tendsto (fun n => ∫ k, ‖f n k‖^2) atTop (𝓝 (∫ _ : Space3, (0:ℝ))) := by
      apply tendsto_integral_of_dominated_convergence _ _ hu
      · intro n
        filter_upwards [hb n] with k hk
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hk 2
      · filter_upwards [hz] with k hk
        exact tendsto_const_nhds.congr' (hk.mono fun n hn => by simp [hn])
      exact fun n => ((Lp.aestronglyMeasurable (f n)).norm.pow 2)
    simpa using hlim
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hv.sqrt

def innerRadius (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)

def outerRadius (n : ℕ) : ℝ := (n:ℝ)+2

def openRing (n : ℕ) := {k : Space3 | innerRadius n < ‖k‖ ∧ ‖k‖ < outerRadius n}

theorem measurable_openRing (n : ℕ) : MeasurableSet (openRing n) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

theorem innerRadius_pos (n : ℕ) : 0 < innerRadius n := by unfold innerRadius; positivity

theorem innerRadius_small (n : ℕ) : innerRadius n < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem innerRadius_limit : Tendsto innerRadius atTop (𝓝 0) := by
  unfold innerRadius
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem openRing_late {k : Space3} (hk : k ≠ 0) : ∀ᶠ n in atTop, k ∈ openRing n := by
  filter_upwards [innerRadius_limit.eventually (eventually_lt_nhds (norm_pos_iff.mpr hk)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖k‖)] with n hl hu
  exact ⟨hl,hu.trans (lt_add_of_pos_right _ two_pos)⟩

def restrictShell (n : ℕ) (u : MomentumLp) : MomentumLp :=
  ((Lp.memLp u).indicator (measurable_openRing n).nullMeasurableSet).toLp _

theorem restrictShell_ae (n : ℕ) (u : MomentumLp) :
    (restrictShell n u : Space3 → ℂ) =ᵐ[volume] (openRing n).indicator u :=
  MemLp.coeFn_toLp _

theorem restrictShell_dist (n : ℕ) (u v : MomentumLp) :
    dist (restrictShell n u) (restrictShell n v) ≤ dist u v := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (restrictShell n u) (restrictShell n v),
    restrictShell_ae n u,restrictShell_ae n v,Lp.coeFn_sub u v] with k he hu hv hw
  rw [he,hw,Pi.sub_apply,Pi.sub_apply,hu,hv]
  by_cases h : k ∈ openRing n <;> simp [h]

theorem restrictShell_limit (u : MomentumLp) :
    Tendsto (fun n => restrictShell n u) atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm]
  have he (n) : ∀ᵐ k ∂volume,
      (restrictShell n u - u) k = (openRing n).indicator u k - u k := by
    filter_upwards [restrictShell_ae n u,Lp.coeFn_sub (restrictShell n u) u] with k hk he
    rw [he,Pi.sub_apply,hk]
  apply momentum_zero u
  · intro n
    filter_upwards [he n] with k hk
    rw [hk]
    by_cases h : k ∈ openRing n <;> simp [h]
  filter_upwards [ae_all_iff.mpr he,Measure.ae_ne volume (0:Space3)] with k hk h0
  filter_upwards [openRing_late h0] with n hn
  rw [hk,indicator_of_mem hn,sub_self]

end QG.Approximation
