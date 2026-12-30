import QG.Spectral.Calculus

/-! Scalar laws and maximal multiplication graphs in sector coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Spectral

open ScalarModel Recognition

variable {H : Hilbert} {X ι : Type} [MeasurableSpace X]
    {A : ι → Type} [∀ i, MeasurableSpace (A i)]
    {μ : ∀ i, Measure (A i)} {T : ∀ i, H.E →ₗ[ℂ] Lp ℂ 2 (μ i)}
    {q : ∀ i, A i → X} {S : ScalarModel.Spectral H X}

private theorem eLpNorm_sq_eq {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℂ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν ^ 2 = ∫⁻ a, ENNReal.ofReal (‖g a‖ ^ 2) ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem sqRep_norm_sq {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℂ} (hg : MemLp g 2 ν) :
    ENNReal.ofReal (‖sqRep ν g‖ ^ 2) = ∫⁻ a, ENNReal.ofReal (‖g a‖ ^ 2) ∂ν := by
  rw [sqRepEq hg, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top, eLpNorm_sq_eq hg.aestronglyMeasurable]

private theorem lp_norm_sq {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    (g : Lp ℂ 2 ν) : ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ a, ENNReal.ofReal (‖g a‖ ^ 2) ∂ν := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), eLpNorm_sq_eq (Lp.aestronglyMeasurable g)]

variable (hT : ∀ v, HasSum (fun i => ‖T i v‖ ^ 2) (‖v‖ ^ 2))
    (hq : ∀ i, Measurable (q i))
    (hp : ∀ s : Set X, MeasurableSet s → ∀ (v : H.E) i,
      ∀ᵐ a ∂μ i, T i (S.P s v) a = if q i a ∈ s then T i v a else 0)

include hT hq hp in
/-- The scalar law is the sum of the pushforwards of the squared sector laws. -/
theorem sectorLaw (v : H.E) :
    S.law v = Measure.sum fun i => (weight (μ i) (T i v)).map (q i) := by
  ext s hs
  let := S.finite v
  have hm (i : ι) : (weight (μ i) (T i v)).map (q i) s =
      ENNReal.ofReal (‖T i (S.P s v)‖ ^ 2) := by
    rw [Measure.map_apply (hq i) hs, weight, withDensity_apply _ (hq i hs), lp_norm_sq,
      ← lintegral_indicator (hq i hs)]
    apply lintegral_congr_ae
    filter_upwards [hp s hs v i] with a ha
    by_cases h : q i a ∈ s <;> simp [ha, h, Set.indicator, Set.mem_preimage]
  rw [Measure.sum_apply _ hs]
  simp only [hm, ← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖T i (S.P s v)‖)
      (hT (S.P s v)).summable, (hT (S.P s v)).tsum_eq, ← S.mass v s hs,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem weightedComposeIntegral {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℂ} (hg : AEStronglyMeasurable g ν) {r : Y → X} (hr : Measurable r)
    {f : X → ℂ} (hf : Measurable f) :
    (∫⁻ a, ENNReal.ofReal (‖f (r a) * g a‖ ^ 2) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂(weight ν g).map r := by
  rw [lintegral_map (by fun_prop) hr, weight,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro a
  rw [Pi.mul_apply, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

private theorem weightedComposeMem {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℂ} (hg : AEStronglyMeasurable g ν) {r : Y → X} (hr : Measurable r)
    {f : X → ℂ} (hf : Measurable f) (hm : MemLp f 2 ((weight ν g).map r)) :
    MemLp (fun a => f (r a) * g a) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun a => f (r a) * g a) ν :=
    (hf.comp hr).aestronglyMeasurable.mul hg
  have hsq : eLpNorm (fun a => f (r a) * g a) 2 ν ^ 2 < ∞ := by
    rw [eLpNorm_sq_eq hmeas, weightedComposeIntegral hg hr hf, ← eLpNorm_sq_eq hm.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hm
  change eLpNorm (fun a => f (r a) * g a) 2 ν < ∞
  simpa using hsq

include hT in
private theorem coordinateBound (v : H.E) (i : ι) : ‖T i v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (hT v).tsum_eq]
  simpa using (hT v).summable.sum_le_tsum ({i} : Finset ι) fun j _ => sq_nonneg ‖T j v‖

private theorem weightedComposeBound {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℂ} (hg : AEStronglyMeasurable g ν) {r : Y → X} (hr : Measurable r)
    {law : Measure X} (hle : (weight ν g).map r ≤ law)
    {f : X → ℂ} (hf : Measurable f) (hm : MemLp f 2 law) :
    ‖sqRep ν (fun a => f (r a) * g a)‖ ≤ ‖sqRep law f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [sqRep_norm_sq (weightedComposeMem hg hr hf (hm.mono_measure hle)), sqRep_norm_sq hm,
    weightedComposeIntegral hg hr hf]
  exact lintegral_mono' hle le_rfl

include hT hq hp in
private theorem sectorEval {f : X → ℂ} (hf : Measurable f) (v : H.E) (hm : MemLp f 2 (S.law v))
    (i : ι) : ∀ᵐ a ∂μ i, T i ((fromSpectral S).eval f v) a = f (q i a) * T i v a := by
  let := S.finite v
  have hle : (weight (μ i) (T i v)).map (q i) ≤ S.law v := by
    rw [sectorLaw hT hq hp v]
    exact Measure.le_sum (fun j => (weight (μ j) (T j v)).map (q j)) i
  have hmeas := Lp.aestronglyMeasurable (T i v)
  let mulAt (g : X → ℂ) (a : A i) : ℂ := g (q i a) * T i v a
  have memAt {g : X → ℂ} (hg : Measurable g) (h : MemLp g 2 (S.law v)) :
      MemLp (mulAt g) 2 (μ i) := weightedComposeMem hmeas (hq i) hg (h.mono_measure hle)
  have bbAt {g : X → ℂ} (hg : IsBoundedBorel g) : MemLp (mulAt g) 2 (μ i) :=
    memAt hg.1 (bbLp _ hg)
  let Ti := (T i).mkContinuous 1 fun w => by simpa only [one_mul] using coordinateBound hT w i
  let C : Lp ℂ 2 (S.law v) →L[ℂ] Lp ℂ 2 (μ i) :=
    Ti.comp ((fromSpectral S).repr v).iso.toContinuousLinearMap
  have hEq : C (sqRep (S.law v) f) = sqRep (μ i) (mulAt f) := by
    apply (indicators X).induction (S.law v)
      (fun g => C (sqRep (S.law v) g) = sqRep (μ i) (mulAt g))
    · intro s
      change T i ((fromSpectral S).eval (ind s.val) v) = sqRep (μ i) (mulAt (ind s.val))
      rw [(fromSpectral S).indicator s.property]
      change T i (S.P s.val v) = sqRep (μ i) (mulAt (ind s.val))
      apply Lp.ext
      filter_upwards [hp s.val s.property v i, sqCoe (bbAt (indBB s.property))] with a ha hb
      rw [ha, hb]
      by_cases h : q i a ∈ s.val <;> simp [mulAt, ind, h]
    · have hz : mulAt 0 = 0 := by ext a; simp [mulAt]
      rw [hz, sqZero, sqZero, map_zero]
    · intro g k hg hk pg pk
      rw [sqAdd (bbLp _ hg) (bbLp _ hk), map_add, pg, pk, ← sqAdd (bbAt hg) (bbAt hk)]
      congr 1
      ext a
      simp [mulAt, add_mul]
    · intro c g hg pg
      rw [sqSmul c (bbLp _ hg), map_smul, pg, ← sqSmul c (bbAt hg)]
      congr 1
      ext a
      simp [mulAt, mul_assoc]
    · intro u hu he hl
      have hlim : Tendsto (fun n => sqRep (μ i) (mulAt (u n))) atTop
          (𝓝 (sqRep (μ i) (mulAt f))) := by
        rw [tendsto_iff_dist_tendsto_zero] at hl ⊢
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hl
        rw [dist_eq_norm, dist_eq_norm, ← sqSub (bbAt (hu n)) (memAt hf hm),
          ← sqSub (bbLp _ (hu n)) hm]
        have heq : mulAt (u n) - mulAt f = mulAt (u n - f) := by
          ext a
          simp [mulAt, sub_mul]
        rw [heq]
        exact weightedComposeBound hmeas (hq i) hle ((hu n).1.sub hf) ((bbLp _ (hu n)).sub hm)
      apply tendsto_nhds_unique ((C.continuous.tendsto _).comp hl)
      exact hlim.congr fun n => (he n).symm
  change T i ((fromSpectral S).eval f v) = sqRep (μ i) (mulAt f) at hEq
  rw [hEq]
  exact sqCoe (memAt hf hm)

include hT hq hp in
/-- The bounded Borel calculus acts by multiplication in every sector. -/
theorem sectorBounded {f : X → ℂ} (hf : IsBoundedBorel f) (v : H.E) (i : ι) :
    ∀ᵐ a ∂μ i, T i (S.bounded f v) a = f (q i a) * T i v a := by
  let := S.finite v
  rw [boundedEval S hf]
  exact sectorEval hT hq hp hf.1 v (bbLp _ hf) i

include hT hq hp in
/-- The maximal graph consists exactly of the sectorwise multiplication pairs. -/
theorem sectorGraph {f : X → ℂ} (hf : Measurable f) (v w : H.E) :
    Graph (S.mult f) v w ↔ ∀ i, ∀ᵐ a ∂μ i, T i w a = f (q i a) * T i v a := by
  constructor
  · intro h i
    obtain ⟨hm, rfl⟩ := (graphSpectral S hf).mp h
    exact sectorEval hT hq hp hf v hm i
  · intro hw
    have hc (n : ℕ) : S.bounded (cut f n) v = S.P (band f n) w := by
      have he (i : ι) : T i (S.bounded (cut f n) v) = T i (S.P (band f n) w) := by
        apply Lp.ext
        filter_upwards [sectorBounded hT hq hp (cutBB hf n) v i,
          hp (band f n) (bandMeas hf n) w i, hw i] with a hcut hband hwa
        rw [hcut, hband, hwa]
        by_cases h : q i a ∈ band f n <;> simp [h, cut]
      have hz (i : ι) : T i (S.bounded (cut f n) v - S.P (band f n) w) = 0 := by
        rw [map_sub, he i, sub_self]
      have hs := hT (S.bounded (cut f n) v - S.P (band f n) w)
      simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
      have hnorm : ‖S.bounded (cut f n) v - S.P (band f n) w‖ ^ 2 = 0 :=
        hs.unique (by simp)
      exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm))
    exact (graphBandIff S hf).mpr hc

include hT hq hp in
/-- The sum is taken in the extended nonnegative reals, so this criterion
also excludes a failure of square integrability on a single sector. -/
theorem sectorDomain {f : X → ℂ} (hf : Measurable f) (v : H.E) :
    v ∈ (S.mult f).domain ↔
      (∑' i, ∫⁻ a, ENNReal.ofReal (‖f (q i a) * T i v a‖ ^ 2) ∂μ i) < ∞ := by
  have hm : AEStronglyMeasurable f (S.law v) := hf.aestronglyMeasurable
  have he : eLpNorm f 2 (S.law v) ^ 2 =
      ∑' i, ∫⁻ a, ENNReal.ofReal (‖f (q i a) * T i v a‖ ^ 2) ∂μ i := by
    rw [eLpNorm_sq_eq hm, sectorLaw hT hq hp, lintegral_sum_measure]
    exact tsum_congr fun i => (weightedComposeIntegral (Lp.aestronglyMeasurable (T i v))
      (hq i) hf).symm
  rw [S.domain f hf, ← memLp_two_iff_integrable_sq_norm hm, ← he, ENNReal.pow_lt_top_iff]
  simp only [MemLp, OfNat.ofNat_ne_zero, or_false]

include hT hq hp in
/-- Membership in each maximal sector domain together with square summability
of all output norms is equivalent to membership in the global domain. -/
theorem sectorDomainLp {f : X → ℂ} (hf : Measurable f) (v : H.E) :
    v ∈ (S.mult f).domain ↔
      (∀ i, MemLp (fun a => f (q i a) * T i v a) 2 (μ i)) ∧
      Summable (fun i => ‖sqRep (μ i) (fun a => f (q i a) * T i v a)‖ ^ 2) := by
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := graphExists.mp hv
    have he := (sectorGraph hT hq hp hf v w).mp hw
    have hm (i : ι) : MemLp (fun a => f (q i a) * T i v a) 2 (μ i) :=
      (Lp.memLp (T i w)).ae_eq (he i)
    refine ⟨hm, (hT w).summable.congr fun i => ?_⟩
    have hi : T i w = sqRep (μ i) (fun a => f (q i a) * T i v a) := by
      rw [sqRepEq (hm i)]
      apply Lp.ext
      filter_upwards [he i, (hm i).coeFn_toLp] with a ha hb using ha.trans hb.symm
    rw [hi]
  · rintro ⟨hm, hs⟩
    rw [sectorDomain hT hq hp hf]
    simp_rw [← fun i => sqRep_norm_sq (hm i)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_lt_top

end QG.Spectral
