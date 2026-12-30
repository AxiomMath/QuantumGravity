import QG.Scalar.BlackHoles.Binding.MovingFibres.RecoilRead

/-! Joint coarea on the hard shell and the entire filling occupation. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReserveFibre
open scoped ENNReal

namespace QG.Scalar.Binding.HardFibreProduct

open private lintegral_vacancyMovingFibre from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private kernel kernel_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreProduct

variable {c : Constants} {n : ℕ} [NeZero n] (H : HardFibreDensity.Patch c n)

private abbrev Base := ℝ × Space3

/-- The centre momentum includes the filling momentum and leaves the hard
energy unchanged. -/
def centreTotals (c : Constants) (v : Coefficient (n := n)) : Base :=
  (Body.energy c v.1, Body.momentum c v.1 + remainderMomentum c v.2)

omit [NeZero n] in
theorem centreTotals_measurable : Measurable (centreTotals (n := n) c) := by
  exact ((vacancyTotals_measurable c _).fst.comp measurable_fst).prodMk
    (((vacancyTotals_measurable c _).snd.comp measurable_fst).add
      ((measurable_remainderMomentum c).comp measurable_snd))

private def fibreIntegral (F : Base × Coefficient (n := n) → ℝ≥0∞)
    (z : Base × Occupation) : ℝ≥0∞ :=
  ∫⁻ k, F (z.1, k, z.2) ∂vacancyMovingFibre c (z.1.1, z.1.2 - remainderMomentum c z.2)

omit [NeZero n] in
private theorem measurable_fibre_lintegral {S : Type*} [MeasurableSpace S]
    {T : S → Base} {F : S × Shell (n + 1) → ℝ≥0∞}
    (hT : Measurable T) (hF : Measurable F) :
    Measurable (fun z => ∫⁻ k, F (z,k) ∂vacancyMovingFibre c (T z)) := by
  have hEq (z : S) :
      (∫⁻ k, F (z,k) ∂vacancyMovingFibre c (T z)) =
        ENNReal.ofReal ((c.length ^ 3)⁻¹) *
          ∫⁻ u, vacancyMovingDensity c (T z) u *
            F (z, vacancyMovingAtTotals c (T z) u) ∂vacancyDirectionMeasure n :=
    lintegral_vacancyMovingFibre c (T z) (hF.comp (measurable_const.prodMk measurable_id))
  rw [funext hEq]
  have hbase : Measurable (fun z : S × VacancyDirection n => (T z.1, z.2)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  have hK := (vacancyMovingAtTotals_measurable c n).comp hbase
  have hW := (vacancyMovingDensity_measurable c n).comp hbase
  exact measurable_const.mul ((hW.mul
    (hF.comp (measurable_fst.prodMk hK))).lintegral_prod_right')

omit [NeZero n] in
private theorem fibreIntegral_measurable {F : Base × Coefficient (n := n) → ℝ≥0∞}
    (hF : Measurable F) : Measurable (fibreIntegral (c := c) F) := by
  let T (z : Base × Occupation) : Base := (z.1.1, z.1.2 - remainderMomentum c z.2)
  have hT : Measurable T := measurable_fst.fst.prodMk
    (measurable_fst.snd.sub ((measurable_remainderMomentum c).comp measurable_snd))
  exact measurable_fibre_lintegral (c := c) hT
    (hF.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))

private theorem integral_at_fixed_filling {F : Base × Coefficient (n := n) → ℝ≥0∞}
    (hF : Measurable F) (q : Occupation) :
    (∫⁻ k : Shell (n+1), F (centreTotals c (k,q), k, q)) =
      ∫⁻ z : Base, fibreIntegral (c := c) F (z,q) := by
  let shift (z : Base) : Base := (z.1, z.2 + remainderMomentum c q)
  let G (u : Base × Shell (n+1)) := F (shift u.1, u.2, q)
  have hshift : Measurable shift :=
    measurable_fst.prodMk (measurable_snd.add measurable_const)
  have hG : Measurable G :=
    hF.comp ((hshift.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
  have hp : MeasurePreserving shift (volume : Measure Base) volume := by
    have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_add_right (volume : Measure Space3) (remainderMomentum c q))
    exact h
  calc
    _ = ∫⁻ z : Base, ∫⁻ k, G (z,k) ∂vacancyMovingFibre c z :=
      lintegral_vacancyPhysicalGraph c hG
    _ = _ := by
      have hm : Measurable (fun z : Base => fibreIntegral (c := c) F (z,q)) :=
        (fibreIntegral_measurable (c := c) hF).comp (measurable_id.prodMk measurable_const)
      have hcomp := hp.lintegral_comp hm
      simpa only [fibreIntegral, shift, add_sub_cancel_right, G] using hcomp

/-- The joint physical graph integral on the hard and filling occupations is
the full recoil disintegration in Lebesgue hard energy and centre momentum. -/
theorem joint_recoil_lintegral {F : Base × Coefficient (n := n) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ v, F (centreTotals c v, v) ∂(volume : Measure (Shell (n+1))).prod occupationMeasure) =
      ∫⁻ z : Base, ∫⁻ v, F (z,v) ∂H.hardMeasure.recoiling z.1 z.2 := by
  let : SFinite occupationMeasure := by unfold occupationMeasure; infer_instance
  have hLeft : Measurable (fun v : Coefficient (n := n) => F (centreTotals c v, v)) :=
    hF.comp ((centreTotals_measurable (c := c) (n := n)).prodMk measurable_id)
  rw [lintegral_prod_symm _ hLeft.aemeasurable]
  simp_rw [integral_at_fixed_filling (c := c) hF]
  rw [← lintegral_lintegral_swap (f := fun (z : Base) (q : Occupation) =>
    fibreIntegral (c := c) F (z,q)) (fibreIntegral_measurable (c := c) hF).aemeasurable]
  apply lintegral_congr
  intro z
  have hz : Measurable (fun v : Coefficient (n := n) => F (z,v)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ q, fibreIntegral (c := c) F (z,q) ∂occupationMeasure) =
    ∫⁻ v, F (z,v) ∂occupationMeasure.bind (kernel c n z.1 z.2)
  rw [Measure.lintegral_bind (kernel_measurable c n z.1 z.2).aemeasurable hz.aemeasurable]
  exact lintegral_congr fun q =>
    (lintegral_map hz (measurable_id.prodMk measurable_const)).symm

/-- The recoil section integral is jointly measurable in the base and any
external measurable parameter, including the full travelling occupation. -/
theorem measurable_recoil_lintegral {S : Type*} [MeasurableSpace S]
    {T : S → Base} {F : S × Coefficient (n := n) → ℝ≥0∞}
    (hT : Measurable T) (hF : Measurable F) :
    Measurable (fun z => ∫⁻ v, F (z,v) ∂H.hardMeasure.recoiling (T z).1 (T z).2) := by
  let : SFinite occupationMeasure := by unfold occupationMeasure; infer_instance
  let V (z : S × Occupation) : Base :=
    ((T z.1).1, (T z.1).2 - remainderMomentum c z.2)
  have hV : Measurable V := (hT.fst.comp measurable_fst).prodMk
    ((hT.snd.comp measurable_fst).sub ((measurable_remainderMomentum c).comp measurable_snd))
  let G (z : (S × Occupation) × Shell (n + 1)) := F (z.1.1, z.2, z.1.2)
  have hG : Measurable G :=
    hF.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hEq (z : S) :
      (∫⁻ v, F (z,v) ∂H.hardMeasure.recoiling (T z).1 (T z).2) =
        ∫⁻ q, ∫⁻ k, G ((z,q),k) ∂vacancyMovingFibre c (V (z,q)) ∂occupationMeasure := by
    have hz : Measurable (fun v : Coefficient (n := n) => F (z,v)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ v, F (z,v) ∂occupationMeasure.bind (kernel c n (T z).1 (T z).2)) = _
    rw [Measure.lintegral_bind (kernel_measurable c n (T z).1 (T z).2).aemeasurable hz.aemeasurable]
    exact lintegral_congr fun q =>
      lintegral_map hz (measurable_id.prodMk measurable_const)
  rw [funext hEq]
  exact (measurable_fibre_lintegral (c := c) hV hG).lintegral_prod_right'

/-- The joint physical read includes all travelling occupancies with the
original occupation measure. Only the hard and filling blocks are
disintegrated in the base variables. -/
theorem travelling_recoil_lintegral
    {F : Base × (Occupation × Coefficient (n := n)) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ e, F (centreTotals c e.2, e)
      ∂occupationMeasure.prod ((volume : Measure (Shell (n+1))).prod occupationMeasure)) =
      ∫⁻ z : Base, ∫⁻ e, F (z,e) ∂occupationMeasure.prod (H.hardMeasure.recoiling z.1 z.2) := by
  let : SFinite occupationMeasure := by unfold occupationMeasure; infer_instance
  have hLeft : Measurable (fun e : Occupation × Coefficient (n := n) =>
      F (centreTotals c e.2, e)) :=
    hF.comp ((centreTotals_measurable.comp measurable_snd).prodMk measurable_id)
  rw [lintegral_prod _ hLeft.aemeasurable]
  have hSection (t : Occupation) : Measurable (fun e : Base × Coefficient (n := n) =>
      F (e.1,t,e.2)) := hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hStep (t : Occupation) :
      (∫⁻ v, F (centreTotals c v,t,v) ∂(volume : Measure (Shell (n+1))).prod occupationMeasure) =
        ∫⁻ z : Base, ∫⁻ v, F (z,t,v) ∂H.hardMeasure.recoiling z.1 z.2 :=
    joint_recoil_lintegral H (hSection t)
  simp_rw [hStep]
  have hMeas : Measurable (fun w : Occupation × Base =>
      ∫⁻ v, F (w.2,w.1,v) ∂H.hardMeasure.recoiling w.2.1 w.2.2) :=
    measurable_recoil_lintegral H measurable_snd
      (hF.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))
  rw [lintegral_lintegral_swap (f := fun (t : Occupation) (z : Base) =>
    ∫⁻ v, F (z,t,v) ∂H.hardMeasure.recoiling z.1 z.2) hMeas.aemeasurable]
  apply lintegral_congr
  intro z
  have hz : Measurable (fun e : Occupation × Coefficient (n := n) => F (z,e)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod _ hz.aemeasurable).symm

end QG.Scalar.Binding.HardFibreProduct
