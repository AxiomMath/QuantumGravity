import QG.Scalar.BlackHoles.Evaporation.Observations.OldAxisPlancherel

/-! The positive-sign radial concentration operator on the common
terminal distance interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ComplexOrder
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Recognition

namespace QG.Scalar.Evaporation.TerminalRadialWindow

open private oldAxis_Bplus_plancherel oldLp_integral_sq
  from QG.Scalar.BlackHoles.Evaporation.Observations.OldAxisPlancherel
private theorem norm_cis_eq (x : ℝ) : ‖cis x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x

private theorem continuous_bplus {f : Wave} (hf : Integrable f) : Continuous (Bplus f) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  unfold Bplus
  refine Continuous.div_const (continuous_of_dominated
    (bound := fun k => ‖f k‖) ?_ ?_ hf.norm ?_) _
  · intro d
    exact (hcis.comp (by fun_prop)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro d
    exact .of_forall fun k => by simp only [norm_mul, norm_cis_eq, one_mul, le_rfl]
  · exact .of_forall fun k => (hcis.comp (by fun_prop)).mul continuous_const

abbrev Radial := Lp ℂ 2 (volume : Measure ℝ)

/-- One taper works for the full list of dates on its positive
frequency band. -/
structure Taper where
  χ : ℝ → ℝ
  continuous : Continuous χ
  support : HasCompactSupport χ
  bounded : ∀ k, |χ k| ≤ 1

def weighted (C : Taper) (v : Radial) : Wave :=
  fun k => (C.χ k : ℂ) * v k

theorem weighted_memLp (C : Taper) (v : Radial) :
    MemLp (weighted C v) 2 volume := by
  change MemLp (fun k : ℝ => (C.χ k : ℂ) * v k) 2 volume
  simpa only [Complex.real_smul] using
    QG.Canonical.OpticalFourier.window_memLp C.continuous C.bounded (Lp.memLp v)

theorem weighted_integrable (C : Taper) (v : Radial) : Integrable (weighted C v) := by
  let s := tsupport C.χ
  have hs : MeasurableSet s := isClosed_closure.measurableSet
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact C.support.measure_lt_top⟩
  have h : IntegrableOn (weighted C v) s :=
    ((weighted_memLp C v).restrict (s := s)).integrable (by norm_num)
  have hEq : s.indicator (weighted C v) = weighted C v := by
    funext k
    by_cases hk : k ∈ s
    · exact indicator_of_mem hk _
    · have hzero := image_eq_zero_of_notMem_tsupport hk
      simp [hk, weighted, hzero]
  exact hEq ▸ h.integrable_indicator hs

private theorem positive_plancherel {w : Wave} (h₁ : Integrable w) (h₂ : MemLp w 2 volume) :
    Integrable (fun t => ‖Bplus w t‖ ^ 2) ∧
      (∫ t, ‖Bplus w t‖ ^ 2) = ∫ k, ‖w k‖ ^ 2 := by
  obtain ⟨hm, he⟩ := oldAxis_Bplus_plancherel h₁ h₂
  refine ⟨by simpa using hm.comp_smul (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)), ?_⟩
  rw [show (fun t => ‖Bplus w (-t)‖ ^ 2) =
      (fun t => ‖Bplus w ((-1 : ℝ) * t)‖ ^ 2) by simp,
    Measure.integral_comp_mul_left (fun t : ℝ => ‖Bplus w t‖ ^ 2) (-1)] at he
  simpa using he

def wave (C : Taper) (s : Set ℝ) (v : Radial) : Wave :=
  s.indicator (Bplus (weighted C v))

theorem wave_memLp (C : Taper) {s : Set ℝ} (hs : MeasurableSet s) (v : Radial) :
    MemLp (wave C s v) 2 volume := by
  have hCont := continuous_bplus (weighted_integrable C v)
  exact ((memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).mpr
    (positive_plancherel (weighted_integrable C v) (weighted_memLp C v)).1).indicator
      hs.nullMeasurableSet

private theorem wave_bound (C : Taper) {s : Set ℝ} (hs : MeasurableSet s) (v : Radial) :
    ‖(wave_memLp C hs v).toLp (wave C s v)‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hv := oldLp_integral_sq (Lp.memLp v)
  rw [Lp.toLp_coeFn] at hv
  rw [← oldLp_integral_sq (wave_memLp C hs v), ← hv]
  obtain ⟨hInt, hNorm⟩ := positive_plancherel (weighted_integrable C v) (weighted_memLp C v)
  have hr : (∫ t, ‖wave C s v t‖ ^ 2) ≤ ∫ t, ‖Bplus (weighted C v) t‖ ^ 2 := by
    apply integral_mono_ae ((wave_memLp C hs v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) hInt
    refine .of_forall fun t => ?_
    by_cases ht : t ∈ s
    · simp [wave, ht]
    · simp [wave, ht]
  rw [hNorm] at hr
  refine hr.trans (integral_mono_ae
    ((weighted_memLp C v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    ((Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (.of_forall fun k => ?_))
  change ‖(C.χ k : ℂ) * v k‖ ^ 2 ≤ ‖v k‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg (v k)) (C.bounded k)) 2

private theorem weighted_congr (C : Taper) {v w : Wave} (h : v =ᵐ[volume] w) :
    Bplus (fun k => (C.χ k : ℂ) * v k) = Bplus (fun k => (C.χ k : ℂ) * w k) := by
  funext t
  unfold Bplus
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with k hk
  rw [hk]

private theorem bplus_add {f g : Wave} (hf : Integrable f) (hg : Integrable g) :
    Bplus (f + g) = Bplus f + Bplus g := by
  funext d
  have hOsc (u : Wave) (hu : Integrable u) : Integrable (fun k => cis (d * k) * u k) :=
    hu.norm.mono' ((by unfold cis; fun_prop : Continuous fun k : ℝ => cis (d * k)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable)
      (.of_forall fun k => by
        change ‖cis (d * k) * u k‖ ≤ ‖u k‖
        rw [norm_mul, norm_cis_eq, one_mul])
  simp only [Bplus, Pi.add_apply, mul_add]
  rw [integral_add (hOsc f hf) (hOsc g hg), add_div]

private theorem bplus_smul (z : ℂ) (f : Wave) : Bplus (z • f) = z • Bplus f := by
  funext d
  have h (k : ℝ) : cis (d * k) * (z • f) k = z * (cis (d * k) * f k) := by
    change _ * (z * f k) = _
    ring
  simp only [Bplus, Pi.smul_apply, smul_eq_mul, mul_left_comm (cis _) z,
    integral_const_mul, mul_div_assoc]

/-- The exact tapered Fourier read restricted to the common date
interval, as a contraction on Lebesgue radial L². -/
def read (C : Taper) (s : Set ℝ) (hs : MeasurableSet s) : Radial →L[ℂ] Radial :=
  ({ toFun := fun v => (wave_memLp C hs v).toLp (wave C s v)
     map_add' := fun v w => by
       apply Lp.ext
       filter_upwards [(wave_memLp C hs (v + w)).coeFn_toLp,
         (wave_memLp C hs v).coeFn_toLp, (wave_memLp C hs w).coeFn_toLp,
         Lp.coeFn_add ((wave_memLp C hs v).toLp _) ((wave_memLp C hs w).toLp _)] with t h₁ h₂ h₃ h₄
       rw [h₁, h₄, Pi.add_apply, h₂, h₃]
       have hvw := weighted_congr C (Lp.coeFn_add v w)
       have h := bplus_add (weighted_integrable C v) (weighted_integrable C w)
       have he : weighted C v + weighted C w =
           fun k => (C.χ k : ℂ) * (v k + w k) := by ext k; simp [weighted, mul_add]
       rw [he] at h
       change s.indicator (Bplus (fun k => (C.χ k : ℂ) * (v + w : Radial) k)) t = _
       rw [hvw]
       change s.indicator (Bplus (fun k => (C.χ k : ℂ) * (v k + w k))) t = _
       rw [h]
       by_cases ht : t ∈ s <;> simp [wave, ht]
     map_smul' := fun z v => by
       apply Lp.ext
       filter_upwards [(wave_memLp C hs (z • v)).coeFn_toLp, (wave_memLp C hs v).coeFn_toLp,
         Lp.coeFn_smul z ((wave_memLp C hs v).toLp _)] with t h₁ h₂ h₃
       change ((wave_memLp C hs (z • v)).toLp _) t = _
       rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
       have hv := weighted_congr C (Lp.coeFn_smul z v)
       have he : (fun k => (C.χ k : ℂ) * (z • (v : Wave)) k) = z • weighted C v := by
         ext k
         simp only [Pi.smul_apply, smul_eq_mul, weighted]
         ring
       change s.indicator (Bplus (fun k => (C.χ k : ℂ) * (z • v : Radial) k)) t = _
       rw [hv, he, bplus_smul]
       by_cases ht : t ∈ s <;> simp [wave, ht] } : Radial →ₗ[ℂ] Radial).mkContinuous 1
    (fun v => by
      change ‖(wave_memLp C hs v).toLp _‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact wave_bound C hs v)

theorem read_ae (C : Taper) (s : Set ℝ) (hs : MeasurableSet s) (v : Radial) :
    ⇑(read C s hs v) =ᵐ[volume] wave C s v :=
  (wave_memLp C hs v).coeFn_toLp

theorem read_norm_le (C : Taper) (s : Set ℝ) (hs : MeasurableSet s) :
    ‖read C s hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
    rw [one_mul]
    exact wave_bound C hs v)


private def kernel (C : Taper) (d : ℝ) (k : ℝ) : ℂ :=
  (C.χ k : ℂ) * cis (-k * d) / Real.sqrt (2 * Real.pi)

private theorem kernel_memLp (C : Taper) (d : ℝ) : MemLp (kernel C d) 2 volume := by
  have hC : Continuous (fun k => (C.χ k : ℂ)) := Complex.continuous_ofReal.comp C.continuous
  have hPhase : Continuous (fun k : ℝ => cis (-k * d)) := by unfold cis; fun_prop
  have hs : HasCompactSupport (kernel C d) :=
    C.support.mono' (fun k hk => by
      by_contra hOutside
      exact hk (by simp [kernel, image_eq_zero_of_notMem_tsupport hOutside]))
  exact ((hC.mul hPhase).div_const _).memLp_of_hasCompactSupport hs

def plane (C : Taper) (d : ℝ) : Radial :=
  (kernel_memLp C d).toLp (kernel C d)

theorem plane_norm_sq (C : Taper) (d : ℝ) :
    ‖plane C d‖ ^ 2 = (∫ k, (C.χ k) ^ 2) / (2 * Real.pi) := by
  rw [plane, ← oldLp_integral_sq (kernel_memLp C d), ← integral_div]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change ‖(C.χ k : ℂ) * cis (-k * d) / Real.sqrt (2 * Real.pi)‖ ^ 2 = _
  rw [norm_div, norm_mul, norm_cis_eq, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, div_pow, sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]

private theorem conj_cis_eq (x : ℝ) : conj (cis x) = cis (-x) := by
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

private theorem bplus_eq_plane (C : Taper) (v : Radial) (d : ℝ) :
    Bplus (weighted C v) d = ⟪plane C d, v⟫_ℂ := by
  rw [L2.inner_def, Bplus, ← integral_div]
  apply integral_congr_ae
  filter_upwards [(kernel_memLp C d).coeFn_toLp] with k hk
  change _ / _ = ⟪plane C d k, v k⟫_ℂ
  rw [show plane C d k = kernel C d k from hk, RCLike.inner_apply', kernel]
  simp only [map_div₀, map_mul, Complex.conj_ofReal, conj_cis_eq, neg_mul, neg_neg, weighted]
  rw [mul_comm d k]
  ring

def row (C : Taper) (s : Set ℝ) (d : ℝ) : Radial :=
  s.indicator (plane C) d

theorem row_norm_sq (C : Taper) (s : Set ℝ) (d : ℝ) :
    ‖row C s d‖ ^ 2 = s.indicator (fun _ => (∫ k, (C.χ k) ^ 2) / (2 * Real.pi)) d := by
  by_cases hd : d ∈ s <;> simp [row, hd, plane_norm_sq]

theorem read_row (C : Taper) (s : Set ℝ) (hs : MeasurableSet s) (v : Radial) :
    ⇑(read C s hs v) =ᵐ[volume] fun d => ⟪row C s d, v⟫_ℂ := by
  filter_upwards [read_ae C s hs v] with d hd
  rw [hd]
  by_cases hm : d ∈ s <;> simp [row, wave, hm, bplus_eq_plane]

private theorem read_norm_sq (C : Taper) (s : Set ℝ) (hs : MeasurableSet s) (v : Radial) :
    ‖read C s hs v‖ ^ 2 = ∫ d in s, ‖Bplus (weighted C v) d‖ ^ 2 := by
  have h := oldLp_integral_sq (Lp.memLp (read C s hs v))
  rw [Lp.toLp_coeFn] at h
  rw [← h, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [read_ae C s hs v] with d hd
  rw [hd]
  by_cases hm : d ∈ s <;> simp [wave, hm]

/-- The energy missed by the exact radial read is the energy outside the
date interval for spectra supported where the taper is one. -/
theorem tail_energy_eq (C : Taper) (s : Set ℝ) (hs : MeasurableSet s) (v : Radial)
    (hBand : weighted C v =ᵐ[volume] v) :
    ‖v‖ ^ 2 - ‖read C s hs v‖ ^ 2 = ∫ d in sᶜ, ‖Bplus (weighted C v) d‖ ^ 2 := by
  obtain ⟨hInt, hNorm⟩ := positive_plancherel (weighted_integrable C v) (weighted_memLp C v)
  have hn := oldLp_integral_sq (Lp.memLp v)
  rw [Lp.toLp_coeFn] at hn
  have hEq : (fun k => ‖weighted C v k‖ ^ 2) =ᵐ[volume] fun k => ‖v k‖ ^ 2 :=
    hBand.mono fun _ hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk
  rw [integral_congr_ae hEq, hn] at hNorm
  rw [read_norm_sq, ← hNorm, ← integral_add_compl hs hInt, add_sub_cancel_left]

end QG.Scalar.Evaporation.TerminalRadialWindow
