import QG.Scalar.Geometry.CalibrationNative.NativeCountCutoff
import QG.Canonical.BlackHoles.MassClock
import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
import QG.Spectral.Atoms

/-! The quadratic fraction and applied count window. The separate Poisson estimate exhibits
the obstruction at linear count scale. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.NativeFractionWindowScale

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH NativeCountCutoff NativeCountLaw QG.Spectral
open QG.Scalar.Fields

open private poissonExp_integral poissonExp_integrable from QG.Scalar.Geometry.CalibrationNative.NativePoissonTail
open private normalized_norm from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane

theorem poisson_lower_tail (rate : ℝ≥0) {t a : ℝ} (ht : 0 ≤ t) :
    ((poissonMeasure rate).map (Nat.cast : ℕ → ℝ)).real (Iic a) ≤
      Real.exp ((rate : ℝ) * (Real.exp (-t) - 1) + t * a) := by
  let A : Set ℕ := (Nat.cast : ℕ → ℝ) ⁻¹' Iic a
  have hA : MeasurableSet A := (measurable_of_countable (Nat.cast : ℕ → ℝ)) measurableSet_Iic
  have hIndicator : (∫ n, A.indicator (fun _ => (1 : ℝ)) n ∂poissonMeasure rate) =
      ((poissonMeasure rate).map (Nat.cast : ℕ → ℝ)).real (Iic a) := by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one, measureReal_def,
      measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
  rw [← hIndicator]
  have hInt := (poissonExp_integrable rate (-t)).const_mul (Real.exp (t * a))
  have hEst : ∀ n : ℕ, A.indicator (fun _ => (1 : ℝ)) n ≤
      Real.exp (t * a) * Real.exp (-t * n) := by
    intro n
    by_cases hn : n ∈ A
    · have ha : (n : ℝ) ≤ a := hn
      rw [indicator_of_mem hn, ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ha)])
    · rw [indicator_of_notMem hn]
      positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _))
    hInt (Eventually.of_forall hEst)).trans_eq ?_
  rw [integral_const_mul, poissonExp_integral, ← Real.exp_add, add_comm]

variable {c : Constants} {x : Realized c} {s : Schedule} {f : Factors x} {J : ℝ}

/-- The installed fraction has one count taper at scale r² on each side. -/
theorem fraction_quadratic_window {b : Guard.Cut x s J} (w : Canonical.BH.Windows b)
    (j : ℕ) (hj : s.floor ≤ j) :
    bothSides (w.counts.window x.F.number j ((r j) ^ 2)) (w.Z j) :=
  (w.fraction j).2 hj

/-- The empty product uses that same taper on the displaced input. -/
theorem appliedWindow_empty_count (d : Canonical.BH.HighClock x f J) {R ε : ℝ} {y : Amp}
    {j p m : ℕ} (h : appliedWindow d R y j p m ε) {v : x.H.E}
    (hv : residualBall x R p v) (hActive : active R j) :
    let u := x.F.D (R • dilate (length c R) (toAmp units y)) v
    ‖d.data.windows.counts.window x.F.number j ((r j) ^ 2) u - u‖ ≤ ε := by
  obtain ⟨A, _, h⟩ := h
  exact (h [] (by simp) (by simp) v hv).2 hActive

/-- The linear-scale window retains at most the lower Poisson tail at the linear count
scale, measured in the full coherent column. -/
theorem squared_linearWindow_coherent_norm_sq {H : Hilbert} {h : ℝ}
    (F : Fock H h) (b : Plateau) (j : ℕ) {z : Amp} (hz : Amplitude z) :
    let u := F.D z F.o
    ‖((b.window F.number j (r j)) ^ 2) u‖ ^ 2 ≤
      Real.exp ((countRate z : ℝ) * (Real.exp (-1) - 1) + r j * (2 * b.edge j)) := by
  let u := F.D z F.o
  let T := b.window F.number j (r j)
  let a := r j * (2 * b.edge j)
  let P := F.number.P (Iic a)
  have hr : 0 < r j := by unfold r; positivity
  have hT : ‖T‖ ≤ 1 := (plateauWindow_spec b F.number j (r j)).2.2.1
  have hTP : T * P = T := (plateau_supported_below F.number b j hr (le_refl a)).2
  have hTu : ‖(T ^ 2) u‖ ≤ ‖P u‖ := by
    rw [pow_two]
    change ‖T (T u)‖ ≤ _
    rw [← congrArg (fun B : Op H => B u) hTP]
    change ‖T (T (P u))‖ ≤ _
    exact ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)).trans
      ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT))
  change ‖(T ^ 2) u‖ ^ 2 ≤ _
  calc
    _ ≤ ‖P u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTu 2
    _ = (F.number.law u).real (Iic a) := (F.number.mass u _ measurableSet_Iic).symm
    _ ≤ _ := by
      rw [coherent_count_law F hz]
      simpa only [one_mul] using poisson_lower_tail (countRate z) (a := a) (t := 1) zero_le_one

private theorem vacuum_number_ae {H : Hilbert} {h : ℝ} (F : Fock H h) :
    ∀ᵐ e ∂F.number.law F.o, e = 0 := by
  have hProj : F.number.P {0} F.o = F.o := by
    apply ext_inner_left ℂ
    intro v
    have hWave (n : ℕ) : F.wave n (F.number.P {0} F.o) =ᵐ[volume] F.wave n F.o := by
      by_cases hn : n = 0
      · filter_upwards [F.count {0} (measurableSet_singleton _) n F.o] with k hk
        simpa [hn] using hk
      · filter_upwards [F.count {0} (measurableSet_singleton _) n F.o, vacuum_positive F hn] with k hk hzero
        have hNot : (n : ℝ) ∉ ({0} : Set ℝ) := by simpa using hn
        rw [hk, ite_eq_right hNot, hzero]
        rfl
    rw [← (F.inner v _).tsum_eq, ← (F.inner v F.o).tsum_eq]
    exact tsum_congr fun n => sectorInner_congr EventuallyEq.rfl (hWave n)
  exact (eigenLaw F.number 0 F.o).mp ((eigenProjection F.number 0 F.o).mpr hProj)

theorem residualBall_vacuum (x : Realized c) (R : ℝ) (p : ℕ) :
    residualBall x R p x.F.o := by
  have graphAtZero (A : Spectrum x.H) (hA : ∀ᵐ e ∂A.law x.F.o, e = 0)
      (g : ℝ → ℂ) (hg : Measurable g) (h0 : g 0 = 1) :
      Graph (A.mult g) x.F.o x.F.o := by
    refine (graphCongr A hg (measurable_const (a := (1 : ℂ))) ?_).mpr (graphOne A x.F.o)
    filter_upwards [hA] with e he
    simpa only [he] using h0
  have hEn : ∀ᵐ e ∂x.F.energy.law x.F.o, e = 0 :=
    (eigenLaw x.F.energy 0 x.F.o).mp (by simpa only [zero_smul] using vacuum_energy x.F)
  have hUnit : ‖x.F.o‖ = 1 := by
    simpa only [(x.F.D (0 : Amp)).norm_map] using normalized_norm x.F (0 : Amp)
  have hCount : Graph (x.F.number.power p) x.F.o x.F.o :=
    graphAtZero _ (vacuum_number_ae x.F) (fun e => ↑((1 + e) ^ (p : ℝ))) (by fun_prop) (by simp)
  exact ⟨⟨x.F.o, hCount, hUnit.le⟩,
    ⟨x.F.o, graphAtZero _ hEn _ (by fun_prop) (by simp), hUnit.le⟩⟩

private theorem dyadic_count_edge_le (b : Plateau) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, b.edge j ≤ δ * r j := by
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [b.slow (1 / 2) (by norm_num), ht.eventually_ge_atTop (δ⁻¹ ^ 2)] with j hEdge hLarge
  have hr : 0 < r j := by unfold r; positivity
  have hS : δ⁻¹ ≤ Real.sqrt (r j) :=
    (Real.le_sqrt (inv_nonneg.mpr hδ.le) hr.le).mpr hLarge
  have hScale : 1 ≤ δ * Real.sqrt (r j) := by
    simpa [hδ.ne'] using mul_le_mul_of_nonneg_left hS hδ.le
  calc
    b.edge j ≤ |b.edge j| := le_abs_self _
    _ ≤ Real.sqrt (r j) := by simpa only [zero_add, Real.sqrt_eq_rpow] using hEdge
    _ ≤ (δ * Real.sqrt (r j)) * Real.sqrt (r j) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hScale (Real.sqrt_nonneg _)
    _ = δ * r j := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hr.le]

end QG.Scalar.Geometry.NativeFractionWindowScale
