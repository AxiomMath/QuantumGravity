import QG.Scalar.Geometry.Radial.Evolution.RadialADMMargin
import QG.Scalar.Geometry.MassVariation.MassRayMixed
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Exact continuation data have a common nonzero scalar source on every
compact entrance date set. The witness survives placed order-six errors. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology NNReal ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol Dirichlet
open QG.ScalarModel.BH (units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

private def scalarSliceReading (slot : Option Axis) (y : Amp) (x : Space3) : ℝ :=
  match slot with
  | none => velocity y sc x
  | some i => partialD (position y sc) i x

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem continuation_centre_scalar_reading_ne_zero (A : QG.Canonical.BH.Continuation g J)
    (t : ℝ) : ∃ slot x, scalarSliceReading slot (A.y t) x ≠ 0 := by
  let y := A.y t
  let a := A.a t
  let u (x : Space3) := ScalarModel.BH.conf (A.D t) ‖x‖
  let Y := a.1.2
  let W (x : Space3) := u x ^ 4 • radialLongitudinal Y x
  by_contra! h
  have hv (x : Space3) : velocity y sc x = 0 := h none x
  have hf (i : Axis) (x : Space3) : partialD (position y sc) i x = 0 := h (some i) x
  obtain ⟨hy, _, _, hχ, hconf, hstat, _⟩ := A.lift t
  obtain ⟨hPDE, _, hM, _, hEnd⟩ := hconf
  have hχ' (x : Space3) : a.1.1 x = u x ^ 4 - 1 := (hχ x).1
  have hpos (x : Space3) : 0 ≤ u x := Real.sqrt_nonneg _
  obtain ⟨hm, hψ, _, _, _, hW⟩ := Energy.radial_fields hstat hy hχ' hpos hEnd
  have hP : spatialMomentum units y a = radialLongitudinal Y := scalar_momentum_longitudinal units hy a
  have hW' (i j : Axis) : momentumVector ((Energy.data y).metric units (Energy.potentials a))
      ((Energy.data y).momentum units (Energy.potentials a)) i j = fun x => W x i j := by
    rw [Energy.metric_data, Energy.momentum_data, hm, hP]
    funext x
    change ((Energy.conformalMetric u x) * radialLongitudinal Y x) i j = _
    rw [Energy.conformalMetric, Matrix.smul_mul, Matrix.one_mul]
  have hY (i : Axis) : Y i ∈ auxFields a := by
    simp only [auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  have hdiv (i : Axis) (x : Space3) : (∑ j, partialD (fun z => W z i j) j x) = 0 := by
    have hd := (hPDE x).2.1 i
    change (∑ j, partialD (fun z => (u z^4 • spatialMomentum units y a z) i j) j x) = _ at hd
    rwa [hP, hv, zero_mul, zero_div] at hd
  have hzero := longitudinal_zero_of_divergence_zero hψ
    (fun i => (hstat.regular _ (hY i)).1 2) (fun i => hstat.dirichlet _ (hY i))
    (fun i j => (hstat.regular _ (hY i)).2.2 j)
    (fun i j => hW' i j ▸ (hW i).1 j) (fun i j => hW' i j ▸ (hW i).2 j) hdiv
  have hLap (x : Space3) : grad2 u x = 0 := by
    have he := (hPDE x).2.2
    change -grad2 u x = Real.pi * (∑ i, partialD (position y sc) i x ^ 2) * u x +
      (Real.pi * velocity y sc x ^ 2 + 32 * Real.pi^2 *
        dot3 (u x ^ 4 • spatialMomentum units y a x) (u x ^ 4 • spatialMomentum units y a x)) *
        u x ^ (-7 : ℤ) at he
    simpa [hf, hv, hP, hzero, dot3] using he
  change -(∫ x, grad2 u x) / (2*Real.pi) = 1 at hM
  simp [hLap] at hM

private theorem continuation_centre_scalar_reading_continuousAt
    (A : QG.Canonical.BH.Continuation g J) (slot : Option Axis) (t : ℝ) (x : Space3) :
    ContinuousAt (fun p : ℝ × Space3 => scalarSliceReading slot (A.y p.1) p.2) (t,x) := by
  let K : Set ℝ := {t}
  obtain ⟨I, hI, _, hKI, _, _, _, d, _, ε, hε, _, _, _, _, hMove⟩ := A.moves K isCompact_singleton
  have ht : t ∈ K := by simp [K]
  obtain ⟨hcentre, _, _, hslab, _⟩ := hMove t ht
  have hadm : QG.Canonical.BH.RegularFlow.admissible (A.y t) ε (A.y t) :=
    ⟨(A.lift t).2.1, by simpa only [sub_self, xNorm_zero] using hε⟩
  have hs := (hslab _ hadm).2.1 1
  have hfields (s : ℝ) (hs : s ∈ I) := RegularSlices.fields_congr (hcentre s hs)
  have hcon : ContinuousOn (fun p : ℝ × Space3 => scalarSliceReading slot (A.y p.1) p.2)
      (I ×ˢ (univ : Set Space3)) := by
    cases slot with
    | none =>
      apply ((hs.2.2 sc).2.continuousOn).congr
      intro p hp
      simp only [scalarSliceReading, (hfields p.1 hp.1).2]
    | some i =>
      apply (continuousOn_partialD_of_joint_contDiff hI (hs.2.2 sc).1 i).congr
      intro p hp
      simp only [scalarSliceReading, (hfields p.1 hp.1).1]
  exact hcon.continuousAt ((hI.prod isOpen_univ).mem_nhds ⟨hKI ht, mem_univ x⟩)

private theorem continuation_centre_scalar_reading_box
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ slot x r e, 0 < r ∧ 0 < e ∧ ∀ s ∈ ball t r, ∀ z ∈ ball x r,
      2*e < |scalarSliceReading slot (A.y s) z| := by
  obtain ⟨slot, x, hn⟩ := continuation_centre_scalar_reading_ne_zero A t
  let e := |scalarSliceReading slot (A.y t) x| / 4
  have he : 0 < e := div_pos (abs_pos.mpr hn) (by norm_num)
  have hgap : 2*e < |scalarSliceReading slot (A.y t) x| := by dsimp only [e] at *; linarith
  have hc := (continuation_centre_scalar_reading_continuousAt A slot t x).abs
  have hE : ∀ᶠ p : ℝ × Space3 in 𝓝 (t,x), 2*e < |scalarSliceReading slot (A.y p.1) p.2| :=
    hc.tendsto.eventually (Ioi_mem_nhds hgap)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hE
  refine ⟨slot, x, r, e, hr, he, fun s hs z hz => hb (s,z) ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨hs,hz⟩

private theorem scalarSliceReading_sub_bound : ∃ C > (0 : ℝ), ∀ u v : Amp,
    SmoothEnergy u → SmoothEnergy v → ∀ slot x,
      |scalarSliceReading slot u x - scalarSliceReading slot v x| ≤ C * xNorm 6 (u - v) := by
  obtain ⟨G, hG, hGrad⟩ := pointwiseFields_xNorm_two
  refine ⟨G, hG, fun u v hu hv slot x => ?_⟩
  have hD : SmoothEnergy (u - v) := fun m => x_sub (hu m) (hv m)
  have hbound := (hGrad (u - v) hD sc x).trans
    (mul_le_mul_of_nonneg_left (lower_X (show 2 ≤ 6 by decide) (hD 6)).2 hG.le)
  have hsub : scalarSliceReading slot u x - scalarSliceReading slot v x =
      scalarSliceReading slot (u - v) x := by
    cases slot with
    | none =>
      simp only [scalarSliceReading, ← velocityEvaluation_eq le_rfl (hu 2),
        ← velocityEvaluation_eq le_rfl (hv 2), ← velocityEvaluation_eq le_rfl (hD 2),
        coordinates_sub (hu 2) (hv 2), map_sub]
    | some i =>
      simp only [scalarSliceReading, ← positionGradientEvaluation_eq hu i,
        ← positionGradientEvaluation_eq hv i, ← positionGradientEvaluation_eq hD i,
        coordinates_sub (hu 2) (hv 2), map_sub]
  rw [hsub, ← Real.norm_eq_abs]
  cases slot with
  | none => simp only [scalarSliceReading]; linarith [norm_nonneg (position (u-v) sc x),
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (partialD (position (u-v) sc) i x))]
  | some i =>
    apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (partialD (position (u-v) sc) j x))
      (Finset.mem_univ i))
    linarith [norm_nonneg (position (u-v) sc x), norm_nonneg (velocity (u-v) sc x)]

private theorem scalarSliceEnergy_ge_ball (y : Amp) (hy : SmoothEnergy y) (slot : Option Axis)
    {x : Space3} {r e : ℝ} (he : 0 ≤ e)
    (hball : ∀ z ∈ ball x r, e ≤ |scalarSliceReading slot y z|) :
    (volume (ball x r)).toReal * e^2 ≤ scalarSliceEnergy y := by
  let f (x : Space3) := (∑ i, partialD (position y sc) i x ^ 2) + velocity y sc x ^ 2
  have hgrad (i : Axis) := (positionDerivative_l2_xNorm_two [i] (by simp) (by simp) hy sc).1
  have hvel := (velocityDerivative_l2_xNorm_two [] (by simp) hy sc).1
  have hfi : Integrable f :=
    (integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq (hgrad i).aestronglyMeasurable).mp (hgrad i)).add
      ((memLp_two_iff_integrable_sq hvel.aestronglyMeasurable).mp hvel)
  have hnonneg (z : Space3) : 0 ≤ ∑ i, partialD (position y sc) i z ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoint (z : Space3) (hz : z ∈ ball x r) : e^2 ≤ f z := by
    have hb := pow_le_pow_left₀ he (hball z hz) 2
    rw [sq_abs] at hb
    apply hb.trans
    cases slot with
    | none => exact le_add_of_nonneg_left (hnonneg z)
    | some i =>
      exact (Finset.single_le_sum (f := fun j => partialD (position y sc) j z ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right (sq_nonneg _))
  calc
    _ = ∫ z in ball x r, e^2 := by simp [Measure.real]
    _ ≤ ∫ z in ball x r, f z := setIntegral_mono_on
      (integrableOn_const measure_ball_lt_top.ne) hfi.integrableOn measurableSet_ball hpoint
    _ ≤ scalarSliceEnergy y := by
      change _ ≤ ∫ x, f x
      rw [← integral_add_compl measurableSet_ball hfi]
      exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_ball.compl
        (fun z _ => add_nonneg (hnonneg z) (sq_nonneg _)))

/-- A fixed compact entrance-date set gives a positive scalar energy
floor throughout a common placed order-six neighbourhood. -/
theorem continuation_scalarSliceEnergy_floor (A : QG.Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) : ∃ d > (0 : ℝ), ∃ m > (0 : ℝ), ∀ t ∈ K, ∀ y : Amp,
      SmoothEnergy y → xNorm 6 (y - A.y t) < d → m ≤ scalarSliceEnergy y := by
  classical
  by_cases hKn : K.Nonempty
  · obtain ⟨C, hC, hdist⟩ := scalarSliceReading_sub_bound
    choose slot x r e hr he hc using fun t : K => continuation_centre_scalar_reading_box A (t : ℝ)
    let U (t : K) := ball (t : ℝ) (r t)
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball)
      (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩, mem_ball_self (hr ⟨t,ht⟩)⟩)
    have hFn : F.Nonempty := by
      obtain ⟨t,ht⟩ := hKn
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hF ht)
      exact ⟨i,hi⟩
    let E (t : K) := e t / C
    let M (t : K) := (volume (ball (x t) (r t))).toReal * (e t)^2
    let d := F.inf' hFn E
    let m := F.inf' hFn M
    have hmp (t : K) : 0 < M t := mul_pos
      (ENNReal.toReal_pos (measure_ball_pos volume _ (hr t)).ne' measure_ball_lt_top.ne)
      (pow_pos (he t) 2)
    refine ⟨d, (Finset.lt_inf'_iff _).2 (fun t _ => div_pos (he t) hC),
      m, (Finset.lt_inf'_iff _).2 (fun t _ => hmp t), fun t ht y hy hd => ?_⟩
    obtain ⟨s, hs, hst⟩ := mem_iUnion₂.mp (hF ht)
    have hδ : C * xNorm 6 (y - A.y t) < e s := by
      rw [mul_comm, ← lt_div_iff₀ hC]
      exact hd.trans_le (Finset.inf'_le E hs)
    refine (Finset.inf'_le M hs).trans (scalarSliceEnergy_ge_ball y hy (slot s) (he s).le ?_)
    intro z hz
    have hLarge := hc s t hst z hz
    have hSmall := (hdist y (A.y t) hy (A.lift t).2.1 (slot s) z).trans_lt hδ
    have hh := abs_sub_abs_le_abs_sub (scalarSliceReading (slot s) (A.y t) z)
      (scalarSliceReading (slot s) y z)
    rw [abs_sub_comm] at hh
    linarith only [hLarge, hSmall, hh]
  · refine ⟨1, one_pos, 1, one_pos, fun t ht => ?_⟩
    exact (hKn ⟨t,ht⟩).elim

/-- A uniform ADM margin follows for the actual selected radial solves
inside a sufficiently small placed neighbourhood of a compact date set. -/
theorem continuation_radial_adm_margin (A : QG.Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) : ∃ d > (0 : ℝ), ∃ lower > (0 : ℝ), ∀ t ∈ K,
      ∀ (q : Amp) (ψ : ℝ → ℝ), xNorm 6 (toEnergy units q - A.y t) < d →
      regularSolve q (A.solve t (toEnergy units q)) ψ → lower ≤ mass ψ := by
  obtain ⟨d₁, hd₁, m, hm, hf⟩ := continuation_scalarSliceEnergy_floor A hK
  obtain ⟨I, _, _, hKI, _, _, _, d₂, hd₂, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  obtain ⟨lower, hl, hAdm⟩ := onBranch_radial_adm_margin B hm
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, lower, hl, fun t ht q ψ hnear hsolve => ?_⟩
  exact hAdm (hB t (hKI ht)) (hnear.trans_le (min_le_right _ _)) hsolve
    (hf t ht _ hsolve.1 (hnear.trans_le (min_le_left _ _)))


end QG.Scalar.Geometry
