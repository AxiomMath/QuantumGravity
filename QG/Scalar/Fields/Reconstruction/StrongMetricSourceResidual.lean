import QG.Scalar.Fields.Reconstruction.StrongMetricSource

/-! The exact source correction on the elliptically tested strong residual. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private abbrev AuxValues := AuxiliarySlot → ℝ

private def auxValueDirection (w : AuxValues) : DensityValues where
  metric := Matrix.of fun i j => w (false, none) * kr i j
  lapseCorrection := w (true, none)
  shift i := w (true, some i)

private def shiftedSourceValues (c : Constants) (q : StrongMetricInput × AuxValues)
    (x : Space3) : DensityValues :=
  (fieldValues c q.1.1 x).shiftBy (auxValueDirection q.2) 1

private theorem shiftedSourceValues_family (c : Constants) : ValueFamily (shiftedSourceValues c) := by
  have he (l : AuxiliarySlot) : Coefficient (fun (q : StrongMetricInput × AuxValues) _ => q.2 l) := by
    let L : StrongMetricInput × AuxValues →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj l) ∘L ContinuousLinearMap.snd ℝ StrongMetricInput AuxValues
    exact Coefficient.uniform (show AnalyticAt ℝ (fun q => L q) 0 from L.analyticAt 0)
  have ha : AnalyticAt ℝ (fun q : StrongMetricInput × AuxValues => q.1.1) 0 :=
    analyticAt_fst.comp analyticAt_fst
  have h := fieldValueFamily c
  have hmetric (i j : Axis) : Coefficient (fun (q : StrongMetricInput × AuxValues) x =>
      (fieldValues c q.1.1 x).metric i j) :=
    Coefficient.comp (Y := StrongMetricInput × AuxValues) (h.metric i j) ha rfl
  have hlapse : Coefficient (fun (q : StrongMetricInput × AuxValues) x =>
      (fieldValues c q.1.1 x).lapseCorrection) :=
    Coefficient.comp (Y := StrongMetricInput × AuxValues) h.lapse ha rfl
  have hshift (i : Axis) : Coefficient (fun (q : StrongMetricInput × AuxValues) x =>
      (fieldValues c q.1.1 x).shift i) :=
    Coefficient.comp (Y := StrongMetricInput × AuxValues) (h.shift i) ha rfl
  refine ⟨fun i j => ?_, ?_, fun i => ?_⟩
  · simpa only [shiftedSourceValues, DensityValues.shiftBy, Matrix.add_apply, one_smul,
      auxValueDirection, Matrix.of_apply] using
      (hmetric i j).add ((he (false, none)).mul (Coefficient.const (kr i j)))
  · simpa only [shiftedSourceValues, DensityValues.shiftBy, auxValueDirection, one_mul] using
      hlapse.add (he (true, none))
  · simpa only [shiftedSourceValues, DensityValues.shiftBy, auxValueDirection, one_mul] using
      (hshift i).add (he (true, some i))

private def shiftedSourceMetric (c : Constants) (q : StrongMetricInput × AuxValues)
    (x : Space3) : Tensor :=
  assembleValues (shiftedSourceValues c q x) + realizeMetricSource q.1.2 x

private def eraseSource (q : StrongMetricInput × AuxValues) : StrongMetricInput × AuxValues :=
  ((q.1.1, 0), q.2)

private def shiftedDifference (c : Constants) (q : StrongMetricInput × AuxValues) (x : Space3)
    (i j : SourceRate) : ℝ :=
  scalarSourceEntry (shiftedSourceMetric c q x) i j -
    scalarSourceEntry (shiftedSourceMetric c (eraseSource q) x) i j

private theorem shiftedDifference_coefficient (c : Constants) (i j : SourceRate) :
    Coefficient (fun q x => shiftedDifference c q x i j) := by
  have hM (i j : Index) : Coefficient (fun q x => shiftedSourceMetric c q x i j) :=
    (valueFamily_assembled (shiftedSourceValues_family c) i j).add
      ((realizeMetricSource_coefficient i j).comp (analyticAt_snd.comp analyticAt_fst) rfl)
  have h0 : shiftedSourceMetric c 0 0 = assemble (1 : Mat3) 1 0 := by
    simp only [shiftedSourceMetric, shiftedSourceValues, Prod.fst_zero, Prod.snd_zero,
      fieldValues_zero, realizeMetricSource_zero, add_zero]
    have hmatrix : (Matrix.of (fun (_ _ : Axis) => (0 : ℝ))) = 0 := by
      ext i j
      rfl
    have he : flatValues.shiftBy (auxValueDirection 0) 1 = flatValues := by
      simp [DensityValues.shiftBy, auxValueDirection, hmatrix]
    rw [he]
    simp [assembleValues, flatValues]
  have h := scalarSourceEntry_family hM h0 i j
  have h₁ : AnalyticAt ℝ eraseSource 0 :=
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const).prod analyticAt_snd
  exact h.sub (h.comp h₁ rfl)

private def unitValue (l : AuxiliarySlot) : AuxValues := Pi.single l 1

private def sourceEntrySlope (c : Constants) (z : StrongMetricInput) (x : Space3)
    (i j : SourceRate) (l : AuxiliarySlot) : ℝ :=
  deriv (fun t : ℝ => shiftedDifference c (z, t • unitValue l) x i j) 0

private theorem sourceEntrySlope_coefficient (c : Constants) (i j : SourceRate) (l : AuxiliarySlot) :
    Coefficient (fun z x => sourceEntrySlope c z x i j l) := by
  let L (q : StrongMetricInput × ℝ) : StrongMetricInput × AuxValues :=
    (q.1, q.2 • unitValue l)
  have hL : AnalyticAt ℝ L 0 := analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)
  have hL₀ : L 0 = 0 := by simp [L]
  have h := (shiftedDifference_coefficient c i j).comp hL hL₀
  refine h.derivative (fun t x => ?_)
  have hz : eraseSource (L (0, t)) = L (0, t) := rfl
  simp only [shiftedDifference, hz, sub_self]

private theorem coefficient_pointwise_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Space3 → ℝ} (hf : Coefficient f) :
    ∀ᶠ q in 𝓝 0, ∀ x, AnalyticAt ℝ (fun p => f p x) q := by
  obtain ⟨a, u, ha, hu, _, he⟩ := hf
  filter_upwards [ha.eventually_analyticAt, hu.eventually_analyticAt, he.eventually_nhds]
    with q ha' hu' he' x
  exact (ha'.fun_add (((scalarValue x).analyticAt (u q)).comp hu')).congr
    (he'.mono fun _ h => (h x).symm)

private theorem sourcePointwiseAuxAnalytic (c : Constants) :
    ∀ᶠ z in 𝓝 (0 : StrongMetricInput), ∀ x i j,
      AnalyticAt ℝ (fun w => shiftedDifference c (z, w) x i j) 0 := by
  let I (z : StrongMetricInput) : StrongMetricInput × AuxValues := (z, 0)
  have hI : Tendsto I (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : ∀ᶠ z in 𝓝 (0 : StrongMetricInput), ∀ i j x,
      AnalyticAt ℝ (fun q => shiftedDifference c q x i j) (I z) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      hI.eventually (coefficient_pointwise_analytic (shiftedDifference_coefficient c i j))
  filter_upwards [he] with z hz x i j
  have hJ : AnalyticAt ℝ (fun w : AuxValues => (z, w)) 0 := analyticAt_const.prod analyticAt_id
  exact (hz i j x).comp (f := fun w : AuxValues => (z, w)) hJ

private theorem deriv_shiftedDifference (c : Constants) (z : StrongMetricInput) (x : Space3)
    (i j : SourceRate) (w : AuxValues)
    (h : AnalyticAt ℝ (fun w => shiftedDifference c (z, w) x i j) 0) :
    HasDerivAt (fun t : ℝ => shiftedDifference c (z, t • w) x i j)
      (∑ l, sourceEntrySlope c z x i j l * w l) 0 := by
  let F := fun w : AuxValues => shiftedDifference c (z, w) x i j
  let D := fderiv ℝ F 0
  have hd (u : AuxValues) : HasDerivAt (fun t : ℝ => F (t • u)) (D u) 0 := by
    have hline := (hasDerivAt_id' (0 : ℝ)).smul_const u
    simp only [one_smul] at hline
    exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ u).symm)
  have he (l : AuxiliarySlot) : sourceEntrySlope c z x i j l = D (unitValue l) :=
    (hd (unitValue l)).deriv
  have hu : ∑ l, w l • unitValue l = w := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitValue, Pi.single_apply]
    simp [mul_ite]
  convert hd w using 1
  calc
    _ = ∑ l, D (w l • unitValue l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [he, map_smul, smul_eq_mul, mul_comm]
    _ = D w := by rw [← map_sum, hu]

private theorem shiftedSourceValues_recover (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Auxiliary 2) (r : StrongMetricTensor) (w : Aux) (t : ℝ) (x : Space3) :
    shiftedSourceValues c (((coordinates 2 y, p), r), t • fun l => auxiliarySlot w l x) x =
      baseDensityValues c y (realizeAux p + t • w) x := by
  rw [shiftedSourceValues, fieldValues_eq_baseDensityValues c hy]
  change _ = densityValues c (Energy.data y) (Energy.potentials (realizeAux p + t • w))
    (Energy.multipliers (realizeAux p + t • w)) x
  rw [densityValues_affine]
  simp only [baseDensityValues, DensityValues.shiftBy, auxValueDirection, densityValuesDirection,
    one_smul, one_mul, Pi.smul_apply, smul_eq_mul]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, auxiliarySlot]
  ring

private theorem shiftedDifference_recover_sum (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Auxiliary 2) (r : StrongMetricTensor) (w : Aux) (t : ℝ) (x : Space3) :
    Energy.source c y (realizeMetricSource r) (realizeAux p + t • w) x =
      ∑ i, ∑ j, shiftedDifference c (((coordinates 2 y, p), r), t • fun l => auxiliarySlot w l x) x i j *
        scalarSourceRate y x i * scalarSourceRate y x j := by
  have he (s : StrongMetricTensor) :
      shiftedSourceMetric c (((coordinates 2 y, p), s), t • fun l => auxiliarySlot w l x) x =
        liftMetric c y (realizeAux p + t • w) x + realizeMetricSource s x := by
    rw [shiftedSourceMetric, shiftedSourceValues_recover c hy]
    rfl
  simp only [Energy.source, scalarHamiltonian_sourceRate, shiftedDifference]
  simp only [eraseSource, he, realizeMetricSource_zero, add_zero, sub_mul, Finset.sum_sub_distrib]

private theorem source_physical_derivative (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Auxiliary 2) (r : StrongMetricTensor) (w : Aux) (x : Space3)
    (h : ∀ i j, AnalyticAt ℝ
      (fun v => shiftedDifference c (((coordinates 2 y, p), r), v) x i j) 0) :
    HasDerivAt (fun t : ℝ => Energy.source c y (realizeMetricSource r) (realizeAux p + t • w) x)
      (∑ i, ∑ j, ∑ l, sourceEntrySlope c ((coordinates 2 y, p), r) x i j l *
        scalarSourceRate y x i * scalarSourceRate y x j * auxiliarySlot w l x) 0 := by
  simp_rw [shiftedDifference_recover_sum c hy]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hh := ((deriv_shiftedDifference c ((coordinates 2 y, p), r) x i j
    (fun l => auxiliarySlot w l x) (h i j)).mul_const
      (scalarSourceRate y x i)).mul_const (scalarSourceRate y x j)
  convert hh using 1
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The exact source correction has an analytic strong load on the installed
elliptic test pairing. Its vacuum linearization vanishes. -/
theorem representedMetricSourceResidual (c : Constants) :
    ∃ F : StrongMetricInput → Load, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
      ∃ ε > (0 : ℝ), AnalyticOnNhd ℝ F (Metric.ball 0 ε) ∧
      ∀ y p r, SmoothEnergy y → xNorm 2 y + ‖p‖ + ‖r‖ < ε → ∀ b : TestAux,
        let D := fun x => deriv (fun t : ℝ => Energy.source c y (realizeMetricSource r)
          (realizeAux p + t • testAux (ellipticAux b)) x) 0
        Integrable D ∧ F ((coordinates 2 y, p), r) (includeAux 2 b) = ∫ x, D x := by
  have hl := DualForm.total fun i : SourceRate => DualForm.total fun j : SourceRate =>
    DualForm.total fun l : AuxiliarySlot =>
      DualForm.value (sourceEntrySlope_coefficient c i j l)
        (strongSourceRate c i) (strongSourceRate c j) l
  obtain ⟨F, hF, hF₀, hrep, hderiv⟩ := hl
  have hz : fderiv ℝ F 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    apply ContinuousLinearMap.ext
    intro u
    have he : (fderiv ℝ F 0 z : Auxiliary 2 → ℝ) = fun _ => 0 :=
      (dense_aux 2).equalizer (fderiv ℝ F 0 z).continuous continuous_const (by
        funext b
        simpa using (hderiv z b).2)
    exact congrFun he u
  have hall := hF.eventually_analyticAt.and (hrep.and (sourcePointwiseAuxAnalytic c))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨F, hF, hF₀, hz, ε, hε, fun z hz => (hball hz).1, fun y p r hy hsmall b => ?_⟩
  let z : StrongMetricInput := ((coordinates 2 y, p), r)
  have hz' : dist z 0 < ε := by
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
    have h₀ : xNorm 2 y + ‖p‖ ≤ xNorm 2 y + ‖p‖ + ‖r‖ :=
      le_add_of_nonneg_right (norm_nonneg r)
    have h₁ : ‖coordinates 2 y‖ ≤ xNorm 2 y + ‖p‖ :=
      (coordinates_norm_le_xNorm (hy 2)).trans (le_add_of_nonneg_right (norm_nonneg p))
    have h₂ : ‖p‖ ≤ xNorm 2 y + ‖p‖ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h₃ : ‖r‖ ≤ xNorm 2 y + ‖p‖ + ‖r‖ :=
      le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    exact (max_le ((max_le h₁ h₂).trans h₀) h₃).trans_lt hsmall
  obtain ⟨hI, hE⟩ := (hball hz').2.1 b
  have hrates : ∀ᵐ x ∂volume, ∀ i,
      rateValue (strongSourceRate c i z) x = scalarSourceRate y x i :=
    ae_all_iff.mpr fun i => strongSourceRate_ae c hy p r i
  have he : (fun x => ∑ i, ∑ j, ∑ l, sourceEntrySlope c z x i j l *
        rateValue (strongSourceRate c i z) x * rateValue (strongSourceRate c j z) x *
        auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l)) =ᵐ[volume] (fun x => deriv (fun t : ℝ => Energy.source c y (realizeMetricSource r)
      (realizeAux p + t • testAux (ellipticAux b)) x) 0) := by
    filter_upwards [hrates] with x hx
    rw [(source_physical_derivative c hy p r (testAux (ellipticAux b)) x ((hball hz').2.2 x)).deriv]
    simp only [hx, auxiliaryJetAt, auxiliaryJet]
    rfl
  exact ⟨hI.congr he, hE.trans (integral_congr_ae he)⟩

end QG.Scalar.Fields
