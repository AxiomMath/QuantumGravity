import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement

/-! Differentiation against compact solid angle on the positive radius axis. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

private theorem solidAngle_integral_hasDerivAt {r : ℝ} (hr : 0 < r)
    {F D : Angle × ℝ → ℝ}
    (hF : ContinuousOn F {p | 0 < p.2}) (hD : ContinuousOn D {p | 0 < p.2})
    (hd : ∀ n : Angle, ∀ t > 0, HasDerivAt (fun u => F (n,u)) (D (n,t)) t) :
    HasDerivAt (fun t => ∫ n : Angle, F (n,t) ∂solid) (∫ n : Angle, D (n,r) ∂solid) r := by
  let a := r / 2
  let b := r + 1
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have ha : 0 < a := half_pos hr
  have hN : Ioo a b ∈ 𝓝 r := Ioo_mem_nhds (half_lt_self hr) (by dsimp [b]; linarith)
  obtain ⟨M,hM⟩ := ((isCompact_univ : IsCompact (univ : Set Angle)).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
      (hD.mono fun p hp => ha.trans_le hp.2.1)
  have hFt (t : ℝ) (ht : 0 < t) : Continuous (fun n : Angle => F (n,t)) :=
    (hF.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ht)
  have hDt : Continuous (fun n : Angle => D (n,r)) :=
    (hD.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hr)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := solid)
    (F := fun t n => F (n,t)) (F' := fun t n => D (n,t)) (bound := fun _ => M) hN
    (Filter.mem_of_superset hN fun t ht => (hFt t (ha.trans ht.1)).aestronglyMeasurable)
    ((hFt r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hDt.aestronglyMeasurable
    (ae_of_all _ fun n t ht => hM (x := (n,t)) ⟨mem_univ _,Ioo_subset_Icc_self ht⟩)
    (integrable_const M)
    (ae_of_all _ fun n t ht => hd n t (ha.trans ht.1))).2

end QG.Scalar.Laboratory
