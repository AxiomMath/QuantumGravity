import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

/-! The actual positive-particle source coefficients in physical total
momentum and Cartesian centred free legs. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical ENNReal InnerProductSpace
open QG.ScalarModel

namespace QG.Scalar.Binding.BindingSourceCoefficients

abbrev Cartesian (n : ℕ) := Space3 × Shell n

/-- Recover the labelled physical shell from a total and centred free legs. -/
def shell (c : Constants) (n : ℕ) (z : Cartesian n) : Shell (n + 1) :=
  vacancyPhysicalAtMomentum c z.1 z.2

theorem shell_momentum (c : Constants) (n : ℕ) (z : Cartesian n) :
    BH.Body.momentum c (shell c n z) = z.1 :=
  vacancyMoved_momentum c z.1 1 (vacancyRestClose_sum z.2)

theorem shell_measurable (c : Constants) (n : ℕ) : Measurable (shell c n) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_const_smul ((((n + 1 : ℕ) : ℝ) * c.length)⁻¹)).comp measurable_fst).add
    ((measurable_const_smul (1 : ℝ)).comp ((measurable_pi_apply i).comp
      ((vacancyRestClose_continuous n).measurable.comp measurable_snd)))

/-- The Cartesian volume measure corresponding exactly to shell volume. -/
def cartesianMeasure (c : Constants) (n : ℕ) : Measure (Cartesian n) :=
  ENNReal.ofReal ((c.length ^ 3)⁻¹) • volume

private theorem jacobian_pos (c : Constants) : 0 < (c.length ^ 3)⁻¹ :=
  inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)) _)

theorem shell_measurePreserving (c : Constants) (n : ℕ) :
    MeasurePreserving (shell c n) (cartesianMeasure c n) volume := by
  refine ⟨shell_measurable c n, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf (shell_measurable c n), cartesianMeasure, lintegral_smul_measure]
  change ENNReal.ofReal ((c.length ^ 3)⁻¹) *
    (∫⁻ z, (f ∘ shell c n) z ∂(volume : Measure Space3).prod (volume : Measure (Shell n))) = _
  rw [lintegral_prod _ (hf.comp (shell_measurable c n)).aemeasurable]
  exact (lintegral_vacancyCartesian c (hf.comp measurable_snd)).symm

private theorem cartesianMeasure_ae (c : Constants) (n : ℕ) :
    ae (cartesianMeasure c n) = ae volume :=
  Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (jacobian_pos c)).ne' _

theorem shell_quasiMeasurePreserving (c : Constants) (n : ℕ) :
    Measure.QuasiMeasurePreserving (shell c n) volume volume := by
  have h := (shell_measurePreserving c n).quasiMeasurePreserving
  refine ⟨h.measurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro U hU hz
  have hnot : ∀ᵐ k ∂(volume : Measure (Shell (n + 1))), k ∉ U :=
    ae_iff.mpr (by simpa using hz)
  have hpre := h.ae hnot
  rw [cartesianMeasure_ae] at hpre
  rw [Measure.map_apply h.measurable hU]
  change volume {z : Cartesian n | shell c n z ∈ U} = 0
  simpa only [not_not] using ae_iff.mp hpre

/-- The square root of the length-to-the-minus-three Jacobian. -/
def normalization (c : Constants) : ℝ := ((c.length ^ 3)⁻¹) ^ (1 / 2 : ℝ)

theorem normalization_sq (c : Constants) : normalization c ^ 2 = (c.length ^ 3)⁻¹ := by
  rw [normalization, ← Real.rpow_natCast, ← Real.rpow_mul (jacobian_pos c).le]
  norm_num

private theorem cartesianNorm (c : Constants) (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Shell (n + 1)))) :
    eLpNorm f 2 volume = ENNReal.ofReal (normalization c) *
      eLpNorm (f ∘ shell c n) 2 volume := by
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (shell_measurePreserving c n),
    cartesianMeasure, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    smul_eq_mul]
  congr 1
  rw [show ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) by simp,
    ENNReal.ofReal_rpow_of_pos (jacobian_pos c), normalization]

private theorem pullback_memLp (c : Constants) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Shell (n + 1)))) :
    MemLp ((normalization c : ℂ) • (f ∘ shell c n)) 2 volume := by
  have hnonneg : 0 ≤ normalization c := Real.rpow_nonneg (jacobian_pos c).le _
  rw [memLp_iff, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hnonneg, ← cartesianNorm c n f]
  exact (Lp.memLp f).eLpNorm_lt_top

private def pullbackFun (c : Constants) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Shell (n + 1)))) : Lp ℂ 2 (volume : Measure (Cartesian n)) :=
  (pullback_memLp c n f).toLp _

private theorem pullbackFun_ae (c : Constants) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Shell (n + 1)))) :
    pullbackFun c n f =ᵐ[volume] (normalization c : ℂ) • (f ∘ shell c n) :=
  (pullback_memLp c n f).coeFn_toLp

/-- Per-spin Cartesian coefficient map with its norm in ordinary volume. -/
def pullback (c : Constants) (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Shell (n + 1))) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Cartesian n)) where
  toFun := pullbackFun c n
  map_add' f g := by
    apply Lp.ext
    filter_upwards [pullbackFun_ae c n (f + g), pullbackFun_ae c n f, pullbackFun_ae c n g,
      Lp.coeFn_add (pullbackFun c n f) (pullbackFun c n g),
      (shell_quasiMeasurePreserving c n).ae (Lp.coeFn_add f g)] with z hfg hf hg hsum hsrc
    simp only [hfg, hsum, Pi.add_apply, Pi.smul_apply, Function.comp_apply, hsrc, hf, hg, smul_add]
  map_smul' b f := by
    apply Lp.ext
    filter_upwards [pullbackFun_ae c n (b • f), pullbackFun_ae c n f,
      Lp.coeFn_smul b (pullbackFun c n f),
      (shell_quasiMeasurePreserving c n).ae (Lp.coeFn_smul b f)] with z hbf hf hsmul hsrc
    rw [RingHom.id_apply, hbf, hsmul, Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hsrc, Pi.smul_apply, hf]
    exact smul_comm (normalization c : ℂ) b (f (shell c n z))
  norm_map' f := by
    have hnonneg : 0 ≤ normalization c := Real.rpow_nonneg (jacobian_pos c).le _
    change ‖(pullback_memLp c n f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hnonneg, ← cartesianNorm c n f, Lp.norm_def]

theorem pullback_ae (c : Constants) (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Shell (n + 1)))) :
    pullback c n f =ᵐ[volume] (normalization c : ℂ) • (f ∘ shell c n) :=
  pullbackFun_ae c n f

/-- Finite Cartesian spin labels with their ordinary Hilbert sum of square
integrable momentum coefficients. -/
abbrev Coefficients (n : ℕ) :=
  lp (fun _ : Spins (n + 1) => Lp ℂ 2 (volume : Measure (Cartesian n))) 2

variable {H : Hilbert} {c : Constants} (F : Fock H c.hbar)

private def sectors : QG.Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩

private def spinCoefficient (n : ℕ) (σ : Spins (n + 1)) :
    H.E →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Cartesian n)) :=
  (pullback c n).toLinearMap.comp ((sectors F).coordinate ⟨n + 1, σ⟩)

/-- The Cartesian coefficients of the positive-particle sector of any Fock vector. -/
def coefficients (n : ℕ) : H.E →ₗ[ℂ] Coefficients n where
  toFun v := ⟨fun σ => spinCoefficient F n σ v, Memℓp.all _⟩
  map_add' u v := lp.ext (funext fun σ => (spinCoefficient F n σ).map_add u v)
  map_smul' b v := lp.ext (funext fun σ => (spinCoefficient F n σ).map_smul b v)

theorem coefficients_ae (n : ℕ) (v : H.E) : ∀ᵐ z ∂(volume : Measure (Cartesian n)),
    ∀ σ, coefficients F n v σ z = (normalization c : ℂ) * F.wave (n + 1) v (shell c n z) σ := by
  apply ae_all_iff.mpr
  intro σ
  let f := (sectors F).coordinate ⟨n + 1, σ⟩ v
  have h := (shell_quasiMeasurePreserving c n).ae ((sectors F).coordinate_ae ⟨n + 1, σ⟩ v)
  filter_upwards [pullback_ae c n f, h] with z hz hrep
  change pullback c n f z = _
  change f (shell c n z) = F.wave (n + 1) v (shell c n z) σ at hrep
  rw [hz, Pi.smul_apply, Function.comp_apply, hrep, smul_eq_mul]

/-- The Cartesian inner product is exactly the physical sector pairing. -/
theorem coefficients_inner (n : ℕ) (u v : H.E) :
    ⟪coefficients F n u, coefficients F n v⟫_ℂ = sectorInner (F.wave (n + 1) u) (F.wave (n + 1) v) := by
  rw [← (lp.hasSum_inner (𝕜 := ℂ) (coefficients F n u) (coefficients F n v)).tsum_eq,
    tsum_fintype, sectorInner, integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    change ⟪pullback c n ((sectors F).coordinate ⟨n + 1, σ⟩ u),
      pullback c n ((sectors F).coordinate ⟨n + 1, σ⟩ v)⟫_ℂ = _
    rw [LinearIsometry.inner_map_map]
    exact QG.Recognition.sqInner ((F.valid (n + 1) u).1 σ) ((F.valid (n + 1) v).1 σ)
  · exact fun σ _ => ((F.valid (n + 1) u).1 σ).star.integrable_mul ((F.valid (n + 1) v).1 σ)

/-- The concrete Fock subspace selected by the exact particle-number event. -/
def occupation (n : ℕ) : Submodule ℂ H.E :=
  LinearMap.range (F.number.P (Set.singleton ((n + 1 : ℕ) : ℝ))).toLinearMap

theorem occupation_wave_zero {n m : ℕ} (v : occupation F n) (hm : m ≠ n + 1) :
    F.wave m (v : H.E) =ᵐ[volume] 0 := by
  obtain ⟨u, hu⟩ := v.property
  have hnum : (m : ℝ) ∉ Set.singleton ((n + 1 : ℕ) : ℝ) := by
    intro he
    change (m : ℝ) = ((n + 1 : ℕ) : ℝ) at he
    exact hm (by exact_mod_cast he)
  change F.number.P (Set.singleton ((n + 1 : ℕ) : ℝ)) u = (v : H.E) at hu
  rw [← hu]
  filter_upwards [F.count (Set.singleton ((n + 1 : ℕ) : ℝ)) (measurableSet_singleton _) m u]
    with k hk
  exact hk.trans (ite_eq_right hnum)

theorem mem_occupation_iff (n : ℕ) (v : H.E) :
    v ∈ occupation F n ↔ ∀ m, m ≠ n + 1 → F.wave m v =ᵐ[volume] 0 := by
  constructor
  · exact fun h m hm => occupation_wave_zero F ⟨v, h⟩ hm
  · intro hv
    refine ⟨v, ?_⟩
    apply (sectors F).ext
    intro m
    by_cases hm : m = n + 1
    · subst m
      filter_upwards [F.count (Set.singleton ((n + 1 : ℕ) : ℝ)) (measurableSet_singleton _) (n + 1) v]
        with k hk
      exact hk.trans (ite_eq_left (Set.mem_singleton _))
    · have hnum : (m : ℝ) ∉ Set.singleton ((n + 1 : ℕ) : ℝ) := by
        intro he
        change (m : ℝ) = ((n + 1 : ℕ) : ℝ) at he
        exact hm (by exact_mod_cast he)
      filter_upwards [F.count (Set.singleton ((n + 1 : ℕ) : ℝ)) (measurableSet_singleton _) m v,
        hv m hm] with k hk hz
      exact hk.trans ((ite_eq_right hnum).trans hz.symm)

/-- An isometric description of the actual number sector by its Cartesian
coefficients. The embedding keeps all the physical spin components. -/
def occupationCoefficients (n : ℕ) : occupation F n →ₗᵢ[ℂ] Coefficients n :=
  ((coefficients F n).comp (occupation F n).subtype).isometryOfInner fun u v => by
    change ⟪coefficients F n (u : H.E), coefficients F n (v : H.E)⟫_ℂ = ⟪(u : H.E), (v : H.E)⟫_ℂ
    rw [coefficients_inner]
    exact (vacancyFock_pairing F EventuallyEq.rfl EventuallyEq.rfl
      (fun m hm => occupation_wave_zero F v hm)).symm

/-- The canonical joint charge event acts diagonally in Cartesian coordinates. -/
theorem coefficients_charge_ae (n : ℕ) (v : H.E) {U : Set Four} (hU : MeasurableSet U) :
    ∀ᵐ z ∂(volume : Measure (Cartesian n)), ∀ σ,
      coefficients F n (F.charge.P U v) σ z =
        if freeTotal c.hbar (shell c n z) ∈ U then coefficients F n v σ z else 0 := by
  filter_upwards [coefficients_ae F n (F.charge.P U v), coefficients_ae F n v,
    (shell_quasiMeasurePreserving c n).ae (F.particles U hU (n + 1) v)] with z hcut hv hw σ
  change F.wave (n + 1) (F.charge.P U v) (shell c n z) =
    (if freeTotal c.hbar (shell c n z) ∈ U then F.wave (n + 1) v (shell c n z) else 0) at hw
  by_cases hz : freeTotal c.hbar (shell c n z) ∈ U
  · rw [hcut σ, hw, ite_eq_left hz, ite_eq_left hz, hv σ]
  · rw [hcut σ, hw, ite_eq_right hz, ite_eq_right hz, Pi.zero_apply, mul_zero]

/-- Convert the spatial entry of Fock joint charge to physical momentum units. -/
def physicalMomentum (c : Constants) (a : Four) : Space3 := (c.length / c.hbar) • a.2

theorem physicalMomentum_freeTotal (c : Constants) {n : ℕ} (k : Shell n) :
    physicalMomentum c (freeTotal c.hbar k) = BH.Body.momentum c k := by
  rw [physicalMomentum, QG.Boson.freeTotal_space, ← Finset.smul_sum, smul_smul,
    div_mul_cancel₀ _ c.quantum.ne', BH.Body.momentum]

/-- The canonical joint-charge projection onto a physical momentum set. -/
def momentumCut (U : Set Space3) : Op H := F.charge.P (physicalMomentum c ⁻¹' U)

/-- A physical total-momentum cut multiplies every Cartesian spin component
by the indicator of the first coordinate. -/
theorem coefficients_momentum_ae (n : ℕ) (v : H.E) {U : Set Space3} (hU : MeasurableSet U) :
    ∀ᵐ z ∂(volume : Measure (Cartesian n)), ∀ σ,
      coefficients F n (momentumCut F U v) σ z =
        if z.1 ∈ U then coefficients F n v σ z else 0 := by
  have hpre : MeasurableSet (physicalMomentum c ⁻¹' U) :=
    ((measurable_const_smul (c.length / c.hbar)).comp measurable_snd) hU
  filter_upwards [coefficients_charge_ae F n v hpre] with z hz σ
  simpa only [momentumCut, Set.mem_preimage, physicalMomentum_freeTotal, shell_momentum] using hz σ

/-- The measurable momentum multiplier on the Cartesian Hilbert coefficients. -/
def coefficientCut {n : ℕ} {U : Set Space3} (hU : MeasurableSet U) (f : Coefficients n) :
    Coefficients n :=
  ⟨fun σ => ((Lp.memLp (f σ)).indicator (measurable_fst hU).nullMeasurableSet).toLp
    ((Prod.fst ⁻¹' U).indicator (f σ)), Memℓp.all _⟩

/-- The exact physical momentum-cut identity in the Cartesian Hilbert space. -/
theorem coefficients_momentumCut (n : ℕ) (v : H.E) {U : Set Space3} (hU : MeasurableSet U) :
    coefficients F n (momentumCut F U v) = coefficientCut hU (coefficients F n v) := by
  apply lp.ext
  funext σ
  apply Lp.ext
  have hi := ((Lp.memLp (coefficients F n v σ)).indicator (measurable_fst hU).nullMeasurableSet).coeFn_toLp
  filter_upwards [coefficients_momentum_ae F n v hU, hi] with z hz hrep
  change coefficients F n (momentumCut F U v) σ z = coefficientCut hU (coefficients F n v) σ z
  change coefficientCut hU (coefficients F n v) σ z =
    (Prod.fst ⁻¹' U).indicator (coefficients F n v σ) z at hrep
  rw [hz σ, hrep]
  by_cases h : z.1 ∈ U
  · have hp : z ∈ Prod.fst ⁻¹' U := h
    exact (ite_eq_left h).trans (Set.indicator_of_mem hp _).symm
  · have hp : z ∉ Prod.fst ⁻¹' U := h
    exact (ite_eq_right h).trans (Set.indicator_of_notMem hp _).symm

/-- The canonical momentum event preserves every exact occupation subspace. -/
theorem momentumCut_mem_occupation {n : ℕ} {v : H.E} (hv : v ∈ occupation F n)
    {U : Set Space3} (hU : MeasurableSet U) : momentumCut F U v ∈ occupation F n := by
  have hpre : MeasurableSet (physicalMomentum c ⁻¹' U) :=
    ((measurable_const_smul (c.length / c.hbar)).comp measurable_snd) hU
  apply (mem_occupation_iff F n _).mpr
  intro m hm
  filter_upwards [F.particles _ hpre m v, (mem_occupation_iff F n v).mp hv m hm] with k hk hz
  change F.wave m (momentumCut F U v) k = (0 : Sector m) k
  rw [momentumCut, hk, hz, Pi.zero_apply, ite_self]

/-- The physical Cartesian polarization constraints hold for the full set of
spin coefficients on almost every Cartesian coordinate. -/
theorem coefficients_screen (n : ℕ) (v : H.E) :
    ∀ᵐ z ∂(volume : Measure (Cartesian n)), ∀ σ j,
      Screen (shell c n z j) (fun a => coefficients F n v (Function.update σ j a) z) := by
  filter_upwards [coefficients_ae F n v,
    (shell_quasiMeasurePreserving c n).ae (F.valid (n + 1) v).2.2] with z hz hs σ j
  have he : (fun a => coefficients F n v (Function.update σ j a) z) =
      (normalization c : ℂ) • (fun a => F.wave (n + 1) v (shell c n z) (Function.update σ j a)) :=
    funext fun a => hz (Function.update σ j a)
  rw [he]
  exact QG.Boson.screen_smul _ (hs σ j)

/-- The positive-particle tags recover the full Fock inner product on the
vacuum-orthogonal source. -/
theorem coefficients_tagged_inner (u v : H.E) (hv : F.wave 0 v =ᵐ[volume] 0) :
    HasSum (fun n => ⟪coefficients F n u, coefficients F n v⟫_ℂ) ⟪u, v⟫_ℂ := by
  have hz : sectorInner (F.wave 0 u) (F.wave 0 v) = 0 := by
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with k hk
    simp [hk]
  have h := F.inner u v
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simpa only [coefficients_inner, Finset.sum_range_one, hz, sub_zero] using ht

end QG.Scalar.Binding.BindingSourceCoefficients
