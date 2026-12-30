import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
import QG.Boson.Motion.Continuity

/-! The actual angular and wave-join columns of the stationary opening. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Recognition QG.Canonical QG.Boson QG.Scalar.Scattering
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalOpeningContinuation

open QG.Canonical.BH.IdleLaw (Feed fieldContinued)
open QG.Witness (pairWith pairTotal pullNorm)
open private partnerSpinFrame_closed from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
open private spatialFrame from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation
open private rotateOrdinary from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerControlledSplit
open private historyTensor from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryData
open private cartesianAmp pairAmp_cartesian cartesianAmp_radialAmplitude
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
open private openingSelector openingSelector_positive physicalTaper_measurable physicalTaper_bound
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private exponential_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves

private theorem op_le {H K : Hilbert} (T : H.E →L[ℂ] K.E) (hT : ‖T‖ ≤ 1)
    (u : H.E) : ‖T u‖ ≤ ‖u‖ :=
  (T.le_opNorm u).trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hT (norm_nonneg u))

private theorem continuous_action {A : Type*} [TopologicalSpace A] {H K : Hilbert}
    {T : A → H.E →L[ℂ] K.E} (hT : ∀ a, ‖T a‖ ≤ 1)
    (h : ∀ v, Continuous (fun a => T a v)) {v : A → H.E} (hv : Continuous v) :
    Continuous (fun a => T a (v a)) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have ha : Tendsto (fun b => dist (v b) (v a)) (𝓝 a) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hv.continuousAt
  have hb := tendsto_iff_dist_tendsto_zero.mp ((h (v a)).continuousAt (x := a))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [add_zero] using ha.add hb)
  intro b
  refine (dist_triangle _ (T b (v a)) _).trans (add_le_add ?_ le_rfl)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact op_le _ (hT b) _

private theorem continuous_on_total {A ι : Type} [TopologicalSpace A] {H K : Hilbert}
    {T : A → H.E →L[ℂ] K.E} {u : ι → H.E} (hu : Total u) (hT : ∀ a, ‖T a‖ ≤ 1)
    (h : ∀ i, Continuous (fun a => T a (u i))) (v : H.E) :
    Continuous (fun a => T a v) := by
  have hs (f : ι →₀ ℂ) :
      Continuous (fun a => T a (Finsupp.linearCombination ℂ u f)) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact continuous_finsetSum _ fun i _ => (h i).const_smul (f i)
  refine continuous_iff_continuousAt.mpr fun a => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hu v (ε / 3) (by positivity)
  let w := Finsupp.linearCombination ℂ u f
  filter_upwards [Metric.tendsto_nhds.mp (hs f).continuousAt (ε / 3) (by positivity)] with b hb
  apply lt_of_le_of_lt (dist_triangle4 _ (T b w) (T a w) _)
  have hdist (a : A) : dist (T a v) (T a w) ≤ dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact op_le _ (hT a) _
  rw [dist_comm (T a w) (T a v)]
  change dist v w < _ at hf
  change dist (T b w) (T a w) < _ at hb
  linarith [hdist a, hdist b]

section Frame

variable {c : Constants} (x : Realized c)

private abbrev ProperFrame := {g : Mat3 // spinFrame g}

private def spatialBlock : Mat3 →ₗ[ℝ] (Four →L[ℝ] Four) where
  toFun g := (((0 : ℝ →ₗ[ℝ] ℝ).prodMap g.toEuclideanLin).toContinuousLinearMap)
  map_add' g h := by
    apply ContinuousLinearMap.ext
    intro p
    simp [map_add, Prod.mk_add_mk]
  map_smul' a g := by
    apply ContinuousLinearMap.ext
    intro p
    simp [map_smul, Prod.smul_mk]

private def timeBlock : Four →L[ℝ] Four :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (0 : Space3 →ₗ[ℝ] Space3)).toContinuousLinearMap

private theorem restFrame_continuous :
    Continuous (fun g : ProperFrame => boostMatrix (partnerRestFrame g.val g.property)) := by
  have h : Continuous (fun g : ProperFrame => timeBlock + spatialBlock g.val) :=
    continuous_const.add (spatialBlock.continuous_of_finiteDimensional.comp continuous_subtype_val)
  convert h using 1
  funext g
  apply ContinuousLinearMap.ext
  intro p
  change (p.1, g.val.toEuclideanLin p.2) = (p.1 + 0, 0 + g.val.toEuclideanLin p.2)
  rw [add_zero, zero_add]

private theorem boost_eq (A : Lorentz) : x.F.boost A = (visitSectors x).boost A := by
  apply unitaryOnTotal (visitSectors x).total
  rintro ⟨f, hf⟩
  change x.F.boost A ((visitSectors x).expVec f) = (visitSectors x).boost A ((visitSectors x).expVec f)
  rw [(visitSectors x).helicity A f hf, visitSectors_expVec x f hf, x.F.helicity A _ hf,
    visitSectors_expVec x _ (transform_valid A hf)]

private theorem rotation_continuous (v : x.H.E) :
    Continuous (fun g : ProperFrame => partnerFieldRotation x g.val v) := by
  have h := (visitSectors x).boost_continuous restFrame_continuous v
  convert h using 1
  funext g
  rw [partnerFieldRotation, dite_eq_left g.property, boost_eq]

private theorem signed_continuous (a : PartnerFrame.Signs) (v : x.H.E) :
    Continuous (fun g : ProperFrame =>
      PartnerSplit.signedAction x (partnerFieldRotation x g.val) (partnerFieldParity x) a v) := by
  let I := if a.1 then partnerFieldParity x else LinearIsometryEquiv.refl ℂ x.H.E
  let S := if a.2 then x.θ.boundary.symmetry.sign else LinearIsometryEquiv.refl ℂ x.H.E
  exact S.continuous.comp (I.continuous.comp (rotation_continuous x v))

variable {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
    {D : PartnerFrame.Data s μ} (P : PartnerPorts.Data x H F d D)

private theorem axes_continuous (a : PartnerFrame.Signs) (v : x.H.E) :
    Continuous (fun g : ProperFrame => (physicalHistoryAxes P).rotate g.val a v) := by
  let W := physicalHistoryAxes P
  let U (g : ProperFrame) := W.tensor.left.pull (unitaryOp (W.full g.val a))
  have hU (g : ProperFrame) : ‖U g‖ ≤ 1 := by
    refine (pullNorm W.tensor.left.toOperation _).trans ?_
    exact (W.full g.val a).toLinearIsometry.norm_toContinuousLinearMap_le
  have h (z : W.tensorSpace.E) : Continuous (fun g => U g z) := by
    refine continuous_on_total (pairTotal W.tensor) hU (fun p => ?_) z
    simp only [U, W.tensor.first]
    exact (pairWith W.tensor p.2).continuous.comp (signed_continuous x a p.1)
  have hv := W.split.toContinuousLinearMap.adjoint.continuous.comp (h (W.split v))
  convert hv using 1
  funext g
  exact DFunLike.congr_fun (W.rotate_eq_pull g.property a) v

/-- The actual controlled angular action, including its identity on
the complement of the closed proper-frame domain. -/
theorem axes_stronglyMeasurable (a : PartnerFrame.Signs) (v : x.H.E) :
    StronglyMeasurable (fun g : Mat3 => (physicalHistoryAxes P).rotate g a v) := by
  let : BorelSpace Mat3 := inferInstanceAs (BorelSpace (Axis → Axis → ℝ))
  borelize x.H.E
  apply Measurable.stronglyMeasurable
  apply measurable_of_restrict_of_restrict_compl partnerSpinFrame_closed.measurableSet
  · exact (axes_continuous x P a v).measurable
  · have he : (fun g : ({g : Mat3 | spinFrame g}ᶜ : Set Mat3) =>
        (physicalHistoryAxes P).rotate g.val a v) = fun _ => v := by
      funext g
      change rotateOrdinary P (historyTensor x.H) g.val a v = v
      rw [rotateOrdinary, dite_eq_right (show ¬ spinFrame g.val from g.property)]
      rfl
    change Measurable (fun g : ({g : Mat3 | spinFrame g}ᶜ : Set Mat3) =>
      (physicalHistoryAxes P).rotate g.val a v)
    rw [he]
    exact measurable_const

end Frame


section Join

private theorem normLp_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u : Lp V 2 μ) :
    ‖u‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (ae_of_all _ fun y => (norm_sq_eq_re_inner (𝕜 := ℂ) (u y)).symm)

private theorem continuous_L2_column {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (v : ℝ → Lp V 2 μ) {u : ℝ → Y → V} {R : Y → ℝ}
    (hrep : ∀ t, (v t : Y → V) =ᵐ[μ] u t)
    (hbound : ∀ t, ∀ᵐ y ∂μ, ‖u t y‖ ≤ R y)
    (hR : Integrable (fun y => R y ^ 2) μ)
    (hu : ∀ᵐ y ∂μ, Continuous (fun t => u t y)) : Continuous v := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hI : Continuous (fun t => ∫ y, ‖u t y - u a y‖ ^ 2 ∂μ) := by
    apply continuous_of_dominated (bound := fun y => 4 * R y ^ 2)
    · intro t
      exact (((Lp.aestronglyMeasurable (v t)).congr (hrep t)).sub
        ((Lp.aestronglyMeasurable (v a)).congr (hrep a))).norm.pow 2
    · intro t
      filter_upwards [hbound t, hbound a] with y ht ha
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc
        ‖u t y - u a y‖ ^ 2 ≤ (2 * R y) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          linarith [norm_sub_le (u t y) (u a y)]
        _ = _ := by ring
    · exact hR.const_mul 4
    · exact hu.mono fun y hy => (hy.sub continuous_const).norm.pow 2
  have hdist (t : ℝ) : dist (v t) (v a) = Real.sqrt (∫ y, ‖u t y - u a y‖ ^ 2 ∂μ) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (v t - v a)), normLp_sq]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v t) (v a), hrep t, hrep a] with y hd ht ha
    rw [hd, Pi.sub_apply, ht, ha]
  change Tendsto v (𝓝 a) (𝓝 (v a))
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hdist]
  simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero,
    Real.sqrt_zero] using (hI.sqrt.continuousAt (x := a)).tendsto

private theorem lineDate_norm_le (t : ℝ) : ‖lineDate t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lineDate_ae t u] with y hy
  rw [hy, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem lineDate_continuous (u : LineL2) : Continuous (fun t => lineDate t u) := by
  refine continuous_L2_column _ (u := fun t y => cis (-t*y) * u y) (R := fun y => ‖u y‖)
    (fun t => lineDate_ae t u) ?_ ?_ ?_
  · intro t
    exact ae_of_all _ fun y => by rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  · exact ae_of_all _ fun y => by unfold cis; fun_prop

private theorem scaledDatedCut_continuous (Q : Op lineHilbert) {L : ℝ} (hL : 0 < L)
    (u : LineL2) : Continuous (fun t => scaledLineCut hL (datedLineCut Q t) u) := by
  let D := lineDilation hL
  have h₁ := (lineDate_continuous (D.symm u)).comp continuous_neg
  have h₂ := Q.continuous.comp h₁
  exact D.continuous.comp (continuous_action lineDate_norm_le lineDate_continuous h₂)

private theorem radialProduct_continuous {T : ℝ → Op lineHilbert}
    (hT : ∀ b, ‖T b‖ ≤ 1) (h : ∀ v, Continuous (fun b => T b v))
    (u : RadialCoefficients) : Continuous (fun b => radialProductOperator solid (T b) u) := by
  let z := radialFubini solid u
  have hL : Continuous (fun b => (T b).compLpL 2 solid z) := by
    refine continuous_L2_column _ (u := fun b n => T b (z n)) (R := fun n => ‖z n‖)
      (fun b => (T b).coeFn_compLpL (p := 2) (μ := solid) z) ?_ ?_ ?_
    · exact fun b => ae_of_all _ fun n => op_le (T b) (hT b) (z n)
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
    · exact ae_of_all _ fun n => h (z n)
  exact (radialFubini solid).symm.continuous.comp hL

private theorem cartesianCut_continuous {T : ℝ → Op lineHilbert}
    (hT : ∀ b, ‖T b‖ ≤ 1) (h : ∀ v, Continuous (fun b => T b v))
    (u : CartesianCoefficients) : Continuous (fun b => cartesianRadialOperator (T b) u) :=
  radialChart.toContinuousLinearMap.adjoint.continuous.comp
    (radialProduct_continuous hT h (radialChart u))

private theorem ampLp_continuous {g : ℝ → Amp} (hg : ∀ t, Amplitude (g t))
    (hcart : ∀ a, Continuous (fun t => cartesianAmp (hg t) a)) :
    Continuous (fun t => ampLp (g t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have he (b : ℝ) : dist (ampLp (g b)) (ampLp (g t)) =
      Real.sqrt (∑ a, dist (cartesianAmp (hg b) a) (cartesianAmp (hg t) a) ^ 2) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (ampLp (g b) - ampLp (g t)))]
    congr 1
    simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [ampLp_inner (hg b) (hg b), ampLp_inner (hg b) (hg t), ampLp_inner (hg t) (hg t),
      pairAmp_cartesian (hg b) (hg b), pairAmp_cartesian (hg b) (hg t), pairAmp_cartesian (hg t) (hg t)]
    simp only [RCLike.re_to_complex, Complex.re_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
  change Tendsto (fun b => ampLp (g b)) (𝓝 t) (𝓝 (ampLp (g t)))
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [he]
  have h : Continuous (fun b =>
      Real.sqrt (∑ a, dist (cartesianAmp (hg b) a) (cartesianAmp (hg t) a) ^ 2)) :=
    (continuous_finsetSum _ fun a _ => ((hcart a).dist continuous_const).pow 2).sqrt
  simpa only [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, Real.sqrt_zero]
    using (h.continuousAt (x := t)).tendsto

private theorem cartesianAmp_sub {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfg : Amplitude (f - g)) (a : Component) :
    cartesianAmp hfg a = cartesianAmp hf a - cartesianAmp hg a := by
  apply Lp.ext
  filter_upwards [(hfg.1 a).coeFn_toLp, (hf.1 a).coeFn_toLp, (hg.1 a).coeFn_toLp,
    Lp.coeFn_sub (cartesianAmp hf a) (cartesianAmp hg a)] with k h h₁ h₂ hsub
  exact h.trans ((congrArg₂ (· - ·) h₁.symm h₂.symm).trans hsub.symm)

private theorem cartesianAmp_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfg : Amplitude (f + g)) (a : Component) :
    cartesianAmp hfg a = cartesianAmp hf a + cartesianAmp hg a := by
  apply Lp.ext
  filter_upwards [(hfg.1 a).coeFn_toLp, (hf.1 a).coeFn_toLp, (hg.1 a).coeFn_toLp,
    Lp.coeFn_add (cartesianAmp hf a) (cartesianAmp hg a)] with k h h₁ h₂ hadd
  exact h.trans ((congrArg₂ (· + ·) h₁.symm h₂.symm).trans hadd.symm)

private theorem coherent_pairs_total {c : Constants} (x : Realized c) {K : Hilbert}
    (J : Split x.H x.H K) :
    Total (fun p : ValidAmp × ValidAmp => J.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val)) := by
  let S := (Submodule.span ℂ (range (fun p : ValidAmp × ValidAmp =>
    J.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val)))).topologicalClosure
  have hclosed : IsClosed (S : Set K.E) := Submodule.isClosed_topologicalClosure _
  have extend (A : x.H.E →L[ℂ] K.E) (hA : ∀ f : ValidAmp, A (x.F.expVec f.val) ∈ S)
      (u : x.H.E) : A u ∈ S := by
    have hspan : Submodule.span ℂ (range (fun f : ValidAmp => x.F.expVec f.val)) ≤
        S.comap A.toLinearMap := Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hA f)
    have hclosure : closure ((Submodule.span ℂ (range (fun f : ValidAmp =>
        x.F.expVec f.val))) : Set x.H.E) ⊆ (A ⁻¹' (S : Set K.E)) :=
      closure_minimal hspan (hclosed.preimage A.continuous)
    exact hclosure (((totalSpan _).mp (exponential_total x.F)) u)
  have hp (u v : x.H.E) : J.pair u v ∈ S := by
    refine extend (pairWith (QG.Scalar.Records.swapLegs J) u) (fun g => ?_) v
    exact extend (pairWith J (x.F.expVec g.val)) (fun f =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self (f,g)))) u
  apply (totalSpan _).mpr
  apply Dense.of_closure
  apply ((totalSpan _).mp (pairTotal J)).mono
  rw [← Submodule.topologicalClosure_coe]
  exact Submodule.span_le.mpr (by rintro _ ⟨⟨u,v⟩, rfl⟩; exact hp u v)

private theorem merge_continuous {c : Constants} (x : Realized c) {K : Hilbert}
    (J : Split x.H x.H K) (T : ℝ → Op lineHilbert) (hT : ∀ b, IsStarProjection (T b))
    (hpos : ∀ b, PositiveFrequencyRange (T b)) (h : ∀ v, Continuous (fun b => T b v))
    (v : K.E) : Continuous (fun b => mergeLift x.F J (physicalWaveProjection (T b) (hT b) (hpos b)) v) := by
  let P b := physicalWaveProjection (T b) (hT b) (hpos b)
  refine continuous_on_total (coherent_pairs_total x J) (fun b => mergeLift_contraction x.F J (P b))
    (fun (p : ValidAmp × ValidAmp) => ?_) v
  simp only [mergeLift_expVec x.F J (P _) p.1.property p.2.property]
  let g b := (P b).merge p.1.val p.2.val
  have hg b : Amplitude (g b) := (P b).valid_merge p.1.property p.2.property
  have hc : Continuous (fun b => ampLp (g b)) := by
    refine ampLp_continuous hg (fun a => ?_)
    have he (b : ℝ) : cartesianAmp (hg b) a =
        cartesianRadialOperator (T b) (cartesianAmp p.1.property a) +
          (cartesianAmp p.2.property a - cartesianRadialOperator (T b) (cartesianAmp p.2.property a)) := by
      calc
        _ = cartesianAmp ((P b).valid _ p.1.property) a +
            cartesianAmp ((P b).valid_reject p.2.property) a :=
          cartesianAmp_add ((P b).valid _ p.1.property) ((P b).valid_reject p.2.property) (hg b) a
        _ = cartesianAmp ((P b).valid _ p.1.property) a +
            (cartesianAmp p.2.property a - cartesianAmp ((P b).valid _ p.2.property) a) :=
          congrArg (_ + ·) (cartesianAmp_sub p.2.property ((P b).valid _ p.2.property)
            ((P b).valid_reject p.2.property) a)
        _ = _ := by
          exact congrArg₂ (fun u v => u + (cartesianAmp p.2.property a - v))
            (cartesianAmp_radialAmplitude (hpos b) p.1.property a)
            (cartesianAmp_radialAmplitude (hpos b) p.2.property a)
    simp only [he]
    have hn b : ‖T b‖ ≤ 1 := (hT b).norm_le _
    exact (cartesianCut_continuous hn h _).add (continuous_const.sub (cartesianCut_continuous hn h _))
  change Continuous (fun b => x.F.expVec (g b))
  rw [show (fun b => x.F.expVec (g b)) = fun b => (visitSectors x).expVec (g b) from
    funext fun b => (visitSectors_expVec x _ (hg b)).symm]
  refine continuous_iff_continuousAt.mpr fun b => ?_
  exact (visitSectors x).expVec_tendsto hg (hg b) hc.continuousAt

/-- The wave join acts strongly continuously on every column of its
original tensor carrier. -/
theorem join_continuous {c : Constants} (x : Realized c) (H : Harmonics)
    (s : IdleLaw.Setting) (v : (openingWaveCombine x H s).total.E) :
    Continuous (fun t => (openingWaveCombine x H s).mix t v) := by
  let hc := (openingFrequency_taper s).1
  let hχ := (openingFrequency_taper s).2
  let B := r s.1 ^ (9 / 4 : ℝ)
  let hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let Q := openingSelector hc hχ B
  let T (t : ℝ) := scaledLineCut hL (datedLineCut Q t)
  have hT (b : ℝ) : IsStarProjection (T b) := scaledLineCut_project hL (datedLineCut_project
    (timeSelector_project (physicalTaper_measurable hc) (physicalTaper_bound hχ) B) b)
  have hp (b : ℝ) : PositiveFrequencyRange (T b) := scaledLineCut_positiveFrequency hL
    (datedLineCut_positiveFrequency (openingSelector_positive hc hχ B) b)
  exact merge_continuous x (openingWaveCombine x H s).joint T hT hp (scaledDatedCut_continuous Q hL) v

end Join

section Opening

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
    (E : PhysicalStationaryOpening.Inputs B l.val.val)

local notation "P" => PhysicalStationaryOpening.opening D q l E

/-- The opening's exact packed keys are the original retained radial L² vectors. -/
theorem packed_key_memLp (j : Fin (P).packed.n) : MemLp ((P).packed.key j) 2 volume := by
  change MemLp ((packedRadialKeys l.val.val
    (PackedRadialBins.reserve_pos ((D.dyad l.val.val.1 l.property).margin ⟨l.val, rfl⟩))).vector j : Wave)
    2 volume
  exact Lp.memLp _

/-- The only supplied measurable columns are those of the finite inverse
signed admission on the actual feed. -/
abbrev SignedAdmissionMeasurable {b : Radius} {p : Body.Calibration b} (G : Feed p P) : Prop :=
  ∀ (a : PartnerFrame.Signs) (j : Fin (P).orient),
    StronglyMeasurable (fun g : Mat3 => (G.admission.rotate g a).symm (ket j))

theorem measurableInputs {b : Radius} {p : Body.Calibration b} (G : Feed p P)
    (h : SignedAdmissionMeasurable D q l E G) : PhysicalPackedContinuationL2.MeasurableInputs G where
  entrance := h
  angular := axes_stronglyMeasurable x E.ports
  join := fun v => (join_continuous x B.H l.val.val v).stronglyMeasurable

/-- The original continued field lies in L² on Haar times recoil volume. -/
theorem fieldContinued_memLp {b : Radius} {p : Body.Calibration b} (G : Feed p P)
    (h : SignedAdmissionMeasurable D q l E G) (v : x.H.E)
    (a : PartnerFrame.Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot) :
    MemLp (fun k : Mat3 × Four => fieldContinued G v k.1 a z k.2) 2 ((P).frame.μ.prod volume) :=
  PhysicalPackedContinuationL2.fieldContinued_memLp G (measurableInputs D q l E G h) v a z

/-- The per-frame L² witnesses required by the registered travelling read. -/
theorem fieldContinued_sections {b : Radius} {p : Body.Calibration b} (G : Feed p P)
    (h : SignedAdmissionMeasurable D q l E G) (v : x.H.E) (z : QG.ScalarModel.BH.IdleLaw.Slot) :
    ∀ᵐ g ∂(P).frame.μ, ∀ a : PartnerFrame.Signs, MemLp (fieldContinued G v g a z) 2 volume :=
  PhysicalPackedContinuationL2.fieldContinued_sections G v z
    (fun a => fieldContinued_memLp D q l E G h v a z)

/-- Bare physical packed coefficient synthesis with the original radial keys. -/
theorem exists_packedCoefficient {b : Radius} {p : Body.Calibration b} (G : Feed p P)
    (h : SignedAdmissionMeasurable D q l E G) (v : x.H.E) (z : QG.ScalarModel.BH.IdleLaw.Slot) :
    ∃ V : PhysicalPolygonRead.Coefficients P,
      PhysicalPolygonResidualCoefficients.CoefficientIdentity G v z V :=
  PhysicalPackedContinuationL2.exists_packedCoefficient G (measurableInputs D q l E G h) v z
    (packed_key_memLp D q l E)

end Opening

end QG.Scalar.Microscopic.PhysicalOpeningContinuation
