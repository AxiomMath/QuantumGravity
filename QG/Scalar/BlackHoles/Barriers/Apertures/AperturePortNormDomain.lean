import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNorm

/-! The auxiliary and outgoing angular-mode maps on the actual L² domain. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn
open scoped Classical ENNReal

namespace QG.Scalar.Barriers

private theorem integrable_norm_smul_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ • f x) μ := by
  apply (integrable_norm_iff (hf.aestronglyMeasurable.norm.smul hf.aestronglyMeasurable)).mp
  refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).congr ?_
  filter_upwards with x
  change ‖f x‖ ^ 2 = ‖‖f x‖ • f x‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), pow_two]

private theorem memLp_of_integrable_norm_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : Integrable (fun x => ‖f x‖ • f x) μ) :
    MemLp f 2 μ := by
  let undo (z : ℂ) : ℂ := (Real.sqrt ‖z‖)⁻¹ • z
  have hundo : Measurable undo := by
    unfold undo
    fun_prop
  have hrecover (z : ℂ) : undo (‖z‖ • z) = z := by
    by_cases hz : z = 0
    · simp [hz, undo]
    · unfold undo
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z), ← pow_two,
        Real.sqrt_sq (norm_nonneg z), smul_smul,
        inv_mul_cancel₀ ((norm_pos_iff.mpr hz).ne'), one_smul]
  have hmeas : AEStronglyMeasurable f μ :=
    (hundo.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr
      (.of_forall fun x => hrecover (f x))
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  refine hf.norm.congr (.of_forall fun x => ?_)
  change ‖‖f x‖ • f x‖ = ‖f x‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), pow_two]

private theorem norm_smul_of_real_smul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    ‖a • z‖ • (a • z) = a^2 • (‖z‖ • z) := by
  simp only [norm_smul, Real.norm_of_nonneg ha, smul_smul]
  congr 1
  ring

private theorem divide_complex_ofReal (g : ℂ) (r : ℝ) :
    g / (r : ℂ) = r⁻¹ • g := by
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- The logarithmic auxiliary channel acts on the whole Lebesgue (L²) domain. -/
theorem aperture_auxiliaryWave_memLp {g : Wave} (hg : MemLp g 2 volume) :
    MemLp (auxiliaryWave g) 2 volume := by
  apply memLp_of_integrable_norm_smul
  have h := (integrableOn_comp_log_Ioi_zero (fun v => ‖g v‖ • g v)).2
    (integrable_norm_smul_of_memLp hg)
  have hpos : IntegrableOn (fun k => ‖auxiliaryWave g k‖ • auxiliaryWave g k) (Ioi (0 : ℝ)) := by
    refine h.congr_fun (fun k hk => ?_) measurableSet_Ioi
    have hk' : 0 < k := hk
    simp only [auxiliaryWave, ite_eq_left hk', divide_complex_ofReal]
    rw [norm_smul_of_real_smul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hk'.le]
  refine (integrableOn_iff_integrable_of_support_subset (fun k hk => ?_)).mp hpos
  by_contra hnot
  exact hk (by simp [auxiliaryWave, show ¬ 0 < k from hnot])

private theorem aperture_radial_memLp {g : Wave} (hg : MemLp g 2 volume) :
    MemLp (fun k : Space3 => g ‖k‖ / (‖k‖ : ℂ)) 2 volume := by
  apply memLp_of_integrable_norm_smul
  let f (r : ℝ) := (r^2)⁻¹ • (‖g r‖ • g r)
  have hint : Integrable (fun k : Space3 => f ‖k‖) volume := by
    rw [integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    refine (integrable_norm_smul_of_memLp hg).integrableOn.congr_fun
      (fun r hr => ?_) measurableSet_Ioi
    have hr' : 0 < r := hr
    change ‖g r‖ • g r = r^2 • ((r^2)⁻¹ • (‖g r‖ • g r))
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr'.ne'), one_smul]
  refine hint.congr (.of_forall fun k => ?_)
  change f ‖k‖ = ‖g ‖k‖ / (‖k‖ : ℂ)‖ • (g ‖k‖ / (‖k‖ : ℂ))
  rw [divide_complex_ofReal, norm_smul_of_real_smul (inv_nonneg.mpr (norm_nonneg k)), inv_pow]

private theorem aperture_angular_memLp_top (H : Harmonics) (i : ModeIndex) (a : Component) :
    MemLp (fun k : Space3 => (angularFiber H i (‖k‖⁻¹ • k) a : ℂ)) ∞ volume := by
  let W (n : Space3) : ℝ := angularFiber H i n a
  have hW : ContinuousOn W {n : Space3 | n ≠ 0} := QG.Scalar.Evaporation.angularFiber_continuousOn H i a
  have hM : Measurable W := measurable_of_continuousOn_compl_singleton 0 hW
  have hangle : Measurable (fun k : Space3 => ‖k‖⁻¹ • k) := by fun_prop
  have hmeas : Measurable (fun k : Space3 => (W (‖k‖⁻¹ • k) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hM.comp hangle)
  have hc : ContinuousOn W (Metric.sphere (0 : Space3) 1) :=
    hW.mono (fun n hn hz => by simp [hz] at hn)
  obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : Space3) 1).image_of_continuousOn hc).isBounded.subset_closedBall (0 : ℝ)
  refine memLp_top_of_bound hmeas.aestronglyMeasurable (max C ‖W 0‖)
    (.of_forall fun k => ?_)
  change ‖(W (‖k‖⁻¹ • k) : ℂ)‖ ≤ max C ‖W 0‖
  rw [Complex.norm_real]
  by_cases hk : k = 0
  · simp [hk]
  · have hn : ‖k‖⁻¹ • k ∈ Metric.sphere (0 : Space3) 1 := by
      simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hk
    have hBound := hC (Set.mem_image_of_mem W hn)
    exact (by simpa using hBound : ‖W (‖k‖⁻¹ • k)‖ ≤ C).trans (le_max_left _ _)

open private tensorHarmonic_screen from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes

private theorem aperture_mode_screen (H : Harmonics) (j : ModeIndex) (f : Wave) (k : Space3) :
    Screen k (mode H j f k) := by
  by_cases hj : j.type = .scalar
  · simp [Screen, mode, tt, angularFiber, hj]
  by_cases hk : k = 0
  · subst k
    simp [Screen, mode]
  let n := ‖k‖⁻¹ • k
  have hn : ‖n‖ = 1 := norm_smul_inv_norm hk
  obtain ⟨hs, ht, hm⟩ := tensorHarmonic_screen H j hn
  let U := tensorHarmonic H j n
  have hsym (i l : Axis) : U i l = U l i :=
    (congrArg (fun M : Mat3 => M i l) hs).symm
  have htrace : ∑ i, U i i = 0 := ht
  have hmul (l : Axis) : ∑ i, k i * U i l = 0 := by
    have hu : ∑ i, U l i * n i = 0 := congrFun hm l
    have hk' : k = ‖k‖ • n := by
      dsimp [n]
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hk)]
    calc
      _ = ‖k‖ * (∑ i, U l i * n i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i l, congrArg (fun a : Space3 => a i) hk']
        change ‖k‖ * n i * U l i = _
        ring
      _ = 0 := by rw [hu, mul_zero]
  simp only [Screen, mode, tt, angularFiber, hj, ite_false, Sum.elim_inl]
  change (∀ i l, f ‖k‖ * (U i l : ℂ) / ‖k‖ = f ‖k‖ * (U l i : ℂ) / ‖k‖) ∧ _ ∧ _
  refine ⟨fun i l => by rw [hsym], ?_, fun l => ?_⟩
  · rw [← Finset.sum_div, ← Finset.mul_sum, ← Complex.ofReal_sum, htrace]
    simp
  · simp_rw [← mul_div_assoc, mul_left_comm (_ : ℂ) (f ‖k‖)]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    push_cast [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [hmul]
    simp

/-- An arbitrary L² radial wave gives a square-integrable, screened
canonical amplitude on the scalar, odd or polar row. -/
theorem aperture_mode_valid (H : Harmonics) (i : ModeIndex) {g : Wave} (hg : MemLp g 2 volume) :
    Amplitude (mode H i g) := by
  refine ⟨fun a => ?_, .of_forall (aperture_mode_screen H i g)⟩
  refine MemLp.ae_eq (.of_forall fun k => ?_)
    ((aperture_angular_memLp_top H i a).mul (r := 2) (aperture_radial_memLp hg))
  simp only [Pi.mul_apply, mode]
  ring

theorem aperture_armMode_valid {c : Constants} (H : Harmonics) (i : ModeIndex)
    {l : Tag} (hM : 0 < M l) {g : Fin 5 → Wave} (hg : ∀ a, MemLp (g a) 2 volume) (a : Fin 5) :
    Amplitude (armMode (c := c) H i l g a) := by
  unfold armMode
  split_ifs
  · have hl : 0 < length c (M l) := mul_pos hM (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
    exact QG.Boson.dilate_valid hl (aperture_mode_valid H i (hg a))
  · exact aperture_mode_valid H i (aperture_auxiliaryWave_memLp (hg a))

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag} {s : Schedule}
  {b : QG.Canonical.Aperture.Travel E s}

/-- All five optical outputs lie in the canonical Fock test domain. -/
theorem aperture_flight_armMode_valid {c : Constants}
    (H : Harmonics) (i : ModeIndex) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u)
    {g : Wave} (hg : MemLp g 2 volume) (a : Fin 5) :
    Amplitude (armMode (c := c) H i l (flightWaves L y D T u g) a) :=
  aperture_armMode_valid H i hM
    (flightWaves_memLp L y hD hT (aperture_opticalSquare y (hy (u/M l) hu).1) hg) a

theorem aperture_prompt_armMode_valid {c : Constants}
    (H : Harmonics) (i : ModeIndex) (y : QG.Canonical.Aperture.Optics b l)
    (hM : 0 < M l) {T : Set ℝ} (hT : MeasurableSet T)
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u)
    {g : Wave} (hg : MemLp g 2 volume) (a : Fin 5) :
    Amplitude (armMode (c := c) H i l (promptWaves y T u g) a) :=
  aperture_armMode_valid H i hM
    (promptWaves_memLp y hT (aperture_opticalSquare y (hy (u/M l) hu).1) hg) a

end QG.Scalar.Barriers
