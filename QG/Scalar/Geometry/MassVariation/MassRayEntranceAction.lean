import QG.Scalar.Geometry.MassVariation.MassRayTranslatedImplicit
import QG.Scalar.Geometry.Dirichlet.Weighted
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialAction

/-! Finiteness, margins and compact action criticality of the actual
weak stationary germ on the wide entrance chart. -/

noncomputable section
open Filter Set MeasureTheory
open scoped BoundedContinuousFunction ContDiff Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048

open private strongRayValues_continuous from QG.Scalar.Geometry.MassVariation.MassRayStrongPairingContinuity
open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private exists_uniform_pos_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayMargin

private theorem nativeDirichlet_contDiff_two (u : ScalarCompletion 6) :
    ContDiff ℝ 2 (⇑(dirichletValue 4 u)) := by
  have h := dirichletValue_contDiffOn_time_space 2 (I := univ) isOpen_univ (s := 4)
    (by decide) (f := fun _ => u) contDiffOn_const
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 (fun x : Space3 => ((0 : ℝ),x)))

/-- Completed order-six increments have the physical Dirichlet end and
the spatial L² gradient and L⁶ value representatives. -/
theorem nativeAuxiliaryIncrement_dirichlet (u : AuxiliarySlot → ScalarCompletion 6) (q : AuxiliarySlot) :
    let f := auxiliarySlot (nativeAuxiliaryIncrement u) q
    ContDiff ℝ 2 f ∧ Tendsto f (Bornology.cobounded Space3) (𝓝 0) ∧
      (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume := by
  rw [nativeAuxiliaryIncrement_slot]
  let r : ScalarCompletion 2 := dirichletForget (by decide) (u q)
  have he : (⇑(dirichletValue 4 (u q)) : Function3) = fun x => scalarValue x r := rfl
  have hs := nativeDirichlet_contDiff_two (u q)
  have hG (i : Axis) : MemLp (partialD (dirichletValue 4 (u q)) i) 2 volume :=
    (Lp.memLp _).ae_eq (he.symm ▸ gradientRate_ae i r)
  have ht : Tendsto (⇑(dirichletValue 4 (u q)) : Function3) (Bornology.cobounded Space3) (𝓝 0) :=
    he ▸ scalarValue_tendsto r
  refine ⟨hs, ht, hG, memLp_six_of_decay (hs.of_le (by norm_num)) hG ?_⟩
  rw [← Metric.cobounded_eq_cocompact]
  exact ht

/-- The entire completed entrance ball has the physical C² fields
and Dirichlet end, gradient and value conditions. -/
theorem continuation_strongRay_auxiliary_dirichlet
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (z : StrongRayParameter) :
    ∀ f ∈ auxFields (strongRayAuxiliary (A.a t) z),
      ContDiff ℝ 2 f ∧ Tendsto f (Bornology.cobounded Space3) (𝓝 0) ∧
        (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume := by
  obtain ⟨_,_,_,_,_,hstat,_⟩ := A.lift t
  intro f hf
  obtain ⟨q,rfl⟩ := mem_auxFields_iff.mp hf
  have hq := auxiliarySlot_mem (A.a t) q
  obtain ⟨hs,hEnd,hL₂⟩ := hstat.regular _ hq
  obtain ⟨hc,he,h₂,h₆⟩ := nativeAuxiliaryIncrement_dirichlet z.2 q
  rw [auxiliarySlot_strongRayAuxiliary]
  refine ⟨(hs 2).add hc, ?_, ?_, (hstat.dirichlet _ hq).add h₆⟩
  · change Tendsto (fun x => auxiliarySlot (A.a t) q x +
      auxiliarySlot (nativeAuxiliaryIncrement z.2) q x) _ _
    simpa only [add_zero] using hEnd.add he
  · intro i
    have heq : partialD (auxiliarySlot (A.a t) q +
        auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i =
        partialD (auxiliarySlot (A.a t) q) i +
          partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i := by
      funext x
      simp only [partialD, fderiv_add ((hs 2).differentiable (by norm_num) x)
        (hc.differentiable (by norm_num) x), add_apply, Pi.add_apply]
    rw [heq]
    exact (hL₂ i).add (h₂ i)

/-- Bounded values with a positive determinant floor give the finite
canonical action on each physical increment in the completed chart. -/
theorem continuation_strongRay_action_finite
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ r > (0 : ℝ), ∀ z : StrongRayParameter, ‖z‖ < r →
      Energy.finite units (A.y t + z.1 • w) 0 (strongRayAuxiliary (A.a t) z) := by
  have hy := (A.lift t).2.1
  obtain ⟨r,hr,m,_,hm,_,hdet⟩ := continuationStrongRay_det_range A t w hw
  obtain ⟨R,_,_,hmargin⟩ := continuation_centre_value_margin A t
  obtain ⟨C,_,hclose⟩ := strongRayValue_sub_le hy hw (A.a t)
  refine ⟨r,hr,fun z hz => ?_⟩
  let y := A.y t + z.1 • w
  let a := strongRayAuxiliary (A.a t) z
  have hyz : SmoothEnergy y := fun n => x_add (hy n) (x_smul _ (hw n))
  have hA := ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
  have hc := (strongRayValues_continuous hy hw (A.a t) hA).comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : Space3 => (z,x)))
  have hs := continuation_strongRay_auxiliary_dirichlet A t z
  apply zeroSource_finite_of_bounded_values units y a (R := R + C * ‖z‖) hm hc
  · intro x
    calc
      ‖(baseDensityValues units y a x).coords‖ ≤
          ‖(baseDensityValues units (A.y t) (A.a t) x).coords‖ +
          ‖(baseDensityValues units y a x).coords -
            (baseDensityValues units (A.y t) (A.a t) x).coords‖ := by
        let X := (baseDensityValues units y a x).coords
        let Y := (baseDensityValues units (A.y t) (A.a t) x).coords
        have hXY : Y + (X - Y) = X := by abel
        change ‖X‖ ≤ ‖Y‖ + ‖X-Y‖
        calc
          ‖X‖ = ‖Y + (X-Y)‖ := congrArg norm hXY.symm
          _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (hmargin x).1 (hclose z x)
  · exact fun x => (hdet z hz x).1
  · intro i
    have hd (f : Function3) (hf : f ∈ auxFields a) : Differentiable ℝ f :=
      (hs f hf).1.differentiable (by norm_num)
    have he (x : Space3) :
        (baseDensityRates units y a x).entry i = freeMassRate y i x +
          ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i * partialD (auxiliarySlot a l.1) l.2 x := by
      rw [baseDensityRates_eq_free_add hyz hd, congrFun (rateDirection_eq_sum a i) x, Finset.sum_apply]
      rfl
    simp_rw [he]
    exact (freeMassRate_memLp hyz i).add (memLp_finsetSum _ fun l _ =>
      ((hs _ (auxiliarySlot_mem a l.1)).2.2.1 l.2).const_mul (rateGradientEntry l i))

/-- On a smaller strong ball all completions retain the spatial
positive-definiteness and the positive lapse of the actual entrance. -/
theorem continuation_strongRay_margins
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ r > (0 : ℝ), ∀ z : StrongRayParameter, ‖z‖ < r →
      ∀ x, (spatialMetric units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) x).PosDef ∧
        0 < 1 + (strongRayAuxiliary (A.a t) z).2.1 x := by
  obtain ⟨hyScalar,hy,_,hfield,_,hstat,_⟩ := A.lift t
  obtain ⟨hmetric,hψ,hψC,hψEnd⟩ := conformal_stationary_geometry hstat hyScalar
    (fun x => (hfield x).1) (fun x => Real.sqrt_nonneg _)
  obtain ⟨m,hm,hmx⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one
    (hψC 0).continuous hψ hψEnd
  have hn := hstat.regular _ (auxiliarySlot_mem (A.a t) (true, none))
  have hL : Continuous (fun x => 1 + (A.a t).2.1 x) :=
    continuous_const.add (hn.1 0).continuous
  have hLEnd : Tendsto (fun x => 1 + (A.a t).2.1 x) (Bornology.cobounded Space3) (𝓝 1) := by
    change Tendsto (fun x => 1 + auxiliarySlot (A.a t) (true, none) x) _ _
    simpa only [add_zero] using tendsto_const_nhds.add hn.2.1
  obtain ⟨l,hl,hlx⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one hL
    (fun x => (hstat.margins x).2.1) hLEnd
  obtain ⟨d,hd,hdm⟩ := small_metric_bounds
  obtain ⟨C,hC,hclose⟩ := strongRayValue_sub_le hy hw (A.a t)
  let e := min (l/2) (d * m^4)
  have he : 0 < e := lt_min (half_pos hl) (mul_pos hd (pow_pos hm _))
  refine ⟨e/(C+1), div_pos he (by positivity), fun z hz x => ?_⟩
  let y := A.y t + z.1 • w
  let a := strongRayAuxiliary (A.a t) z
  let P₀ := spatialMetric units (A.y t) (A.a t) x
  let M := spatialMetric units y a x
  let ψ := conf (A.D t) ‖x‖
  have hsmall : C * ‖z‖ < e :=
    (mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) (norm_nonneg _)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < C+1)).mp hz)
  have hval := (hclose z x).trans_lt hsmall
  let V := (baseDensityValues units y a x).coords -
    (baseDensityValues units (A.y t) (A.a t) x).coords
  have hentry (i j : Axis) : ‖M i j - P₀ i j‖ < e := by
    change ‖V.1 i j‖ < e
    exact ((norm_le_pi_norm (V.1 i) j).trans
      ((norm_le_pi_norm V.1 i).trans (norm_fst_le V))).trans_lt hval
  have hlam : ‖a.2.1 x - (A.a t).2.1 x‖ < e := by
    change ‖V.2.1‖ < e
    exact ((norm_fst_le V.2).trans (norm_snd_le V)).trans_lt hval
  have hp : 0 < ψ^4 := pow_pos ((hm.trans_le (hmx x))) _
  let N : Mat3 := (ψ^4)⁻¹ • M
  have hyz : SmoothEnergy y := fun n => x_add (hy n) (x_smul _ (hw n))
  have hsym : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [M, spatialMetric, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hyz i j).1, show kr i j = kr j i by simp [kr, eq_comm]]
  have hN (i j : Axis) : ‖N i j - kr i j‖ < d := by
    have hP : P₀ i j = ψ^4 * kr i j := by
      simp [P₀, hmetric, Energy.conformalMetric, ψ, Matrix.one_apply, kr]
    have hh := hentry i j
    rw [hP] at hh
    have heq : N i j - kr i j = (ψ^4)⁻¹ * (M i j - ψ^4 * kr i j) := by
      change (ψ^4)⁻¹ * M i j - kr i j = _
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    rw [heq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul]
    apply (div_lt_iff₀ hp).mpr
    exact (hh.trans_le (min_le_right _ _)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (hmx x) 4) hd.le)
  have hNm : N.PosDef := by
    have h := (hdm N (hsym.smul _) hN).1.add
      (Matrix.PosDef.one.smul (by norm_num : 0 < (2 : ℝ)⁻¹))
    simpa only [sub_add_cancel] using h
  refine ⟨?_,?_⟩
  · have hh := hNm.smul hp
    simpa only [N, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using hh
  · rw [Real.norm_eq_abs] at hlam
    have hlt := (abs_lt.mp hlam).1
    have he' : e ≤ l/2 := min_le_left _ _
    linarith [hlx x]

/-- The actual order-six implicit germ gives the canonical stationary
lift along every smooth free-energy ray through a radial entrance. A
single signed interval works for the joint smoothness of all eight fields. -/
theorem continuation_entrance_action_germ
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ 4 Z 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t + s • w) 0
        (strongRayAuxiliary (A.a t) (s,Z s))) ∧
      (∀ᶠ z in 𝓝 (0 : StrongRayParameter),
        Energy.Stationary units (A.y t + z.1 • w) 0 (strongRayAuxiliary (A.a t) z) →
          Z z.1 = z.2) ∧
      ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
        ContDiffOn ℝ ∞ (fun p : ℝ × Space3 =>
          auxiliarySlot (strongRayAuxiliary (A.a t) (p.1,Z p.1)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨_,_,B,hB⟩ := A.stationary {t} isCompact_singleton 6
  have hInv := (hB t (by simp)).2.2.1
  obtain ⟨Z,hZ₀,hZ,hweak⟩ := continuation_entrance_weak_stationary_germ A t hInv w hw
  obtain ⟨r,hr,hfin⟩ := continuation_strongRay_action_finite A t w hw
  obtain ⟨b,hb,hm⟩ := continuation_strongRay_margins A t w hw
  have hnear : Tendsto (fun s : ℝ => (s,Z s)) (𝓝 0) (𝓝 (0 : StrongRayParameter)) := by
    have h := (continuousAt_id.prodMk hZ.continuousAt).tendsto
    change Tendsto (fun s : ℝ => (s,Z s)) (𝓝 0) (𝓝 (0,0))
    simpa only [id_eq,hZ₀] using h
  have heq : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v, QG.ScalarModel.variation v →
      weakVariation units (A.y t + s • w) (strongRayAuxiliary (A.a t) (s,Z s)) v = 0 :=
    (hnear.eventually hweak).mono fun _ h => h.mpr rfl
  have hsmooth := continuation_stationary_germ_eventually_auxFields_smooth A t hInv w hw Z hZ₀
    hZ.continuousAt heq
  refine ⟨Z,hZ₀,hZ,?_,?_,continuation_stationary_germ_smooth_auxiliary A t hInv w hw Z hZ₀
    hZ.continuousAt heq⟩
  swap
  · filter_upwards [hweak] with z hz hstat
    apply hz.mp
    intro v hv
    have hy : SmoothEnergy (A.y t + z.1 • w) := fun n =>
      x_add ((A.lift t).2.1 n) (x_smul z.1 (hw n))
    have hderiv := zeroSource_action_hasDerivAt_weakVariation
      (Energy.regularPoint_of_stationary hstat hy) hy (fun f hf => (hstat.regular f hf).1)
      hstat.defined hv
    exact hderiv.unique (hstat.critical v hv)
  filter_upwards [heq, hsmooth,
    hnear.eventually (Metric.ball_mem_nhds (0 : StrongRayParameter) hr),
    hnear.eventually (Metric.ball_mem_nhds (0 : StrongRayParameter) hb)] with s hs hsmooth hsr hsb
  have hy : SmoothEnergy (A.y t + s • w) := fun n => x_add ((A.lift t).2.1 n) (x_smul s (hw n))
  have hsa := continuation_strongRay_auxiliary_dirichlet A t (s,Z s)
  have hfinite := hfin (s,Z s) (by simpa only [Metric.mem_ball, dist_zero_right] using hsr)
  have hmargins := hm (s,Z s) (by simpa only [Metric.mem_ball, dist_zero_right] using hsb)
  obtain ⟨hcrit,hplane⟩ := AuxiliaryPrice.zeroSource_action_conditions_of_compact_weak hy
    (fun f hf => (hsa f hf).1) hmargins hfinite hs
  exact ⟨fun f hf => ⟨hsmooth f hf,(hsa f hf).2.1,(hsa f hf).2.2.1⟩,
    fun f hf => (hsa f hf).2.2.2,
    fun x => ⟨(hmargins x).1,(hmargins x).2,zeroSource_margins (hmargins x).1 (hmargins x).2⟩,
    hfinite,hcrit,hplane⟩

end QG.Scalar.Geometry.Dirichlet
