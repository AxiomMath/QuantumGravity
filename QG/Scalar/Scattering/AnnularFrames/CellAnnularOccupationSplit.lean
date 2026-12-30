import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

/-! Conditional coordinates for one occupation with ordered active and spectator slots. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel

open private appendMomentum appendMomentum_zero appendMomentum_snoc measurable_appendMomentum
  lintegral_spectatorMomentumMeasure_snoc from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

private theorem spectatorMomentumMeasure_zero :
    spectatorMomentumMeasure 0 = Measure.dirac (0 : Shell 0) := by
  rw [spectatorMomentumMeasure]
  have h : (fun p : Shell 0 => ENNReal.ofReal (onShell p)) = 1 := by
    funext p
    simp [onShell]
  rw [h, withDensity_one]
  exact Measure.volume_pi_eq_dirac _

private theorem measurable_occupationFibreIntegral_append (a n : ℕ) (P : Four)
    {F : Shell (2+(a+n)) → ℝ≥0∞} (hF : Measurable F) : Measurable (fun k : Shell n =>
      occupationFibreIntegral a (P - total k) (fun q => F (appendMomentum a n q k))) := by
  have hT : Measurable (fun k : Shell n => P - total k) := by unfold total nullVec; fun_prop
  have hA : Measurable (fun z : Shell n × Shell (2+a) => F (appendMomentum a n z.2 z.1)) :=
    hF.comp (measurable_appendMomentum a n measurable_snd measurable_fst)
  exact measurable_occupationFibreIntegral_param a hT hA

/-- The full fixed-total occupation integral splits off the labelled spectators.
The active shell uses the total left after all their momenta are subtracted. -/
theorem occupationFibreIntegral_append (a n : ℕ) (P : Four)
    {F : Shell (2+(a+n)) → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral (a+n) P F =
      ∫⁻ k, occupationFibreIntegral a (P - total k) (fun q => F (appendMomentum a n q k))
        ∂spectatorMomentumMeasure n := by
  induction n generalizing P with
  | zero =>
    rw [spectatorMomentumMeasure_zero,
      lintegral_dirac' _ (measurable_occupationFibreIntegral_append a 0 P hF)]
    simp [appendMomentum_zero, total]
  | succ n ih =>
    rw [lintegral_spectatorMomentumMeasure_snoc n
      (measurable_occupationFibreIntegral_append a (n+1) P hF)]
    change (∫⁻ k, occupationFibreIntegral (a+n) (P - nullVec k)
      (fun q => F (Fin.snoc q k)) ∂occupationLegMeasure) = _
    refine lintegral_congr fun k => ?_
    have hFk : Measurable (fun q : Shell (2+(a+n)) => F (Fin.snoc q k)) :=
      hF.comp ((measurable_shell_snoc (2+(a+n))).comp (measurable_id.prodMk measurable_const))
    rw [ih (P - nullVec k) hFk]
    refine lintegral_congr fun p => ?_
    rw [total_shell_snoc, show P - nullVec k - total p = P - (total p + nullVec k) by abel]
    simp only [appendMomentum_snoc]

private def occupationSplitKernel (a n : ℕ) (P : Four) (k : Shell n) :
    Measure (Shell n × Shell (2+a)) :=
  (occupationFibreMeasure a (P - total k)).map (fun q => (k, q))

private theorem measurable_occupationSplitKernel (a n : ℕ) (P : Four) :
    Measurable (occupationSplitKernel a n P) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  let F : Shell n × Shell (2+a) → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_one.indicator hS
  have hT : Measurable (fun k : Shell n => P - total k) := by unfold total nullVec; fun_prop
  have h (k : Shell n) : occupationSplitKernel a n P k S =
      occupationFibreIntegral a (P - total k) (fun q => F (k, q)) := by
    rw [← lintegral_indicator_one hS, occupationSplitKernel,
      lintegral_map hF measurable_prodMk_left]
    exact lintegral_occupationFibreMeasure _ _ (hF.comp measurable_prodMk_left)
  simp_rw [h]
  exact measurable_occupationFibreIntegral_param a hT hF

/-- The physical measure on labelled spectators and their conditional active shell. -/
def occupationSplitMeasure (a n : ℕ) (P : Four) : Measure (Shell n × Shell (2+a)) :=
  (spectatorMomentumMeasure n).bind (occupationSplitKernel a n P)

theorem lintegral_occupationSplitMeasure (a n : ℕ) (P : Four)
    {F : Shell n × Shell (2+a) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂occupationSplitMeasure a n P) =
      ∫⁻ k, ∫⁻ q, F (k, q) ∂occupationFibreMeasure a (P - total k) ∂spectatorMomentumMeasure n := by
  rw [occupationSplitMeasure,
    Measure.lintegral_bind (measurable_occupationSplitKernel a n P).aemeasurable hF.aemeasurable]
  refine lintegral_congr fun k => ?_
  rw [occupationSplitKernel, lintegral_map hF measurable_prodMk_left]

/-- Reassemble the physical shell with the active slots first. -/
def occupationSplitAppend (a n : ℕ) (z : Shell n × Shell (2+a)) : Shell (2+(a+n)) :=
  appendMomentum a n z.2 z.1

theorem occupationSplitAppend_measurePreserving (a n : ℕ) (P : Four) :
    MeasurePreserving (occupationSplitAppend a n) (occupationSplitMeasure a n P)
      (occupationFibreMeasure (a+n) P) := by
  have hA : Measurable (occupationSplitAppend a n) :=
    measurable_appendMomentum a n measurable_snd measurable_fst
  refine ⟨hA, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  have hFA : Measurable (fun z => F (occupationSplitAppend a n z)) := hF.comp hA
  rw [lintegral_map hF hA, lintegral_occupationSplitMeasure a n P hFA,
    lintegral_occupationFibreMeasure _ _ hF, occupationFibreIntegral_append a n P hF]
  refine lintegral_congr fun k => ?_
  exact lintegral_occupationFibreMeasure _ _ (hF.comp
    (measurable_appendMomentum a n measurable_id measurable_const))

end QG.Scalar.Scattering.AnnularFrame
