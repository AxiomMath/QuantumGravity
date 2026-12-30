import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalRadialChart
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-! The same positive-frequency projection on all angular and
polarization coordinates, in the physical momentum chart. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel QG.Boson QG.Scalar.Scattering
open scoped Classical InnerProductSpace ENNReal ComplexConjugate

namespace QG.Scalar.Microscopic

private abbrev polar := radialChart.toContinuousLinearMap

private abbrev productCut (T : Op lineHilbert) := radialProductOperator solid T

private theorem productCut_fubini (T : Op lineHilbert) (u : RadialCoefficients) :
    radialFubini solid (productCut T u) = T.compLpL 2 solid (radialFubini solid u) :=
  (radialFubini solid).apply_symm_apply _

private theorem productCut_symmetric {T : Op lineHilbert} (hT : IsSelfAdjoint T)
    (u v : RadialCoefficients) :
    ⟪productCut T u, v⟫_ℂ = ⟪u, productCut T v⟫_ℂ := by
  rw [← (radialFubini solid).inner_map_map, ← (radialFubini solid).inner_map_map u,
    productCut_fubini, productCut_fubini, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLpL (p := 2) (μ := solid) (radialFubini solid u),
    T.coeFn_compLpL (p := 2) (μ := solid) (radialFubini solid v)] with n hu hv
  rw [hu, hv, ← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]

private theorem productCut_idempotent {T : Op lineHilbert} (hT : IsIdempotentElem T)
    (u : RadialCoefficients) : productCut T (productCut T u) = productCut T u := by
  apply (radialFubini solid).injective
  rw [productCut_fubini, productCut_fubini T u]
  apply Lp.ext
  let g := radialFubini solid u
  let F := T.compLpL 2 solid
  filter_upwards [T.coeFn_compLpL (p := 2) (μ := solid) (F g),
    T.coeFn_compLpL (p := 2) (μ := solid) g] with n h₂ h₁
  change (F (F g)) n = (F g) n
  rw [h₂, h₁]
  exact DFunLike.congr_fun hT.eq (g n)

private theorem productCut_range {T : Op lineHilbert}
    (hT : ∀ u : LineL2, ∀ᵐ t ∂volume, t ≤ 0 → T u t = 0) (u : RadialCoefficients) :
    productCut T u ∈ range radialChart := by
  rw [radialChart_range_iff]
  apply (ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [ae_radialProductOperator_toLp T u] with n hn
    obtain ⟨hout, hin, he⟩ := hn
    filter_upwards [hout.coeFn_toLp, hT (hin.toLp _)] with t ht hz h₀
    exact ht.symm.trans (he ▸ hz h₀)
  · change MeasurableSet {p : Angle × ℝ | p.2 ≤ 0 → productCut T u p = 0}
    exact (measurableSet_le measurable_snd measurable_const).himp
      (measurableSet_eq_fun (Lp.stronglyMeasurable (productCut T u)).measurable measurable_const)

/-- A scalar radial operator acts only on the radial factor of a
separated angular profile. -/
theorem radialProductOperator_separated (T : Op lineHilbert)
    {a : Angle → ℂ} (ha : Measurable a) {u : RadialCoefficients} (z : LineL2)
    (hu : ∀ᵐ p ∂(RadialMeasure), u p = a p.1 * z p.2) :
    ∀ᵐ p ∂(RadialMeasure), productCut T u p = a p.1 * T z p.2 := by
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable (productCut T u)).measurable
    ((ha.comp measurable_fst).mul ((Lp.stronglyMeasurable (T z)).measurable.comp measurable_snd)))).mpr
  filter_upwards [ae_radialProductOperator_toLp T u, ae_ae_of_ae_prod hu] with n hn hsep
  obtain ⟨ho, hi, hT⟩ := hn
  have hi' : hi.toLp _ = a n • z := by
    apply Lp.ext
    filter_upwards [hi.coeFn_toLp, Lp.coeFn_smul (a n) z, hsep] with k hk hz hu
    exact hk.trans (hu.trans hz.symm)
  rw [hi', map_smul] at hT
  filter_upwards [ho.coeFn_toLp, Lp.coeFn_smul (a n) (T z)] with k hk hz
  exact hk.symm.trans ((congrArg (fun v : LineL2 => v k) hT).trans hz)

/-- Transport the same line operator to every angular direction by the
physical half-density chart, with the chart adjoint on the output. -/
def cartesianRadialOperator (T : Op lineHilbert) : CartesianCoefficients →L[ℂ] CartesianCoefficients :=
  polar.adjoint.comp ((productCut T).comp polar)

private theorem polar_adjoint_polar (u : CartesianCoefficients) :
    polar.adjoint (polar u) = u :=
  DFunLike.congr_fun radialChart.adjoint_comp_self u

theorem cartesianRadialOperator_polar {T : Op lineHilbert}
    (hT : ∀ u : LineL2, ∀ᵐ t ∂volume, t ≤ 0 → T u t = 0)
    (u : CartesianCoefficients) : polar (cartesianRadialOperator T u) = productCut T (polar u) := by
  obtain ⟨w, hw⟩ := productCut_range hT (polar u)
  change polar w = productCut T (polar u) at hw
  change polar (polar.adjoint (productCut T (polar u))) = _
  rw [← hw, polar_adjoint_polar]

theorem cartesianRadialOperator_symmetric {T : Op lineHilbert} (hT : IsSelfAdjoint T)
    (u v : CartesianCoefficients) :
    ⟪cartesianRadialOperator T u, v⟫_ℂ = ⟪u, cartesianRadialOperator T v⟫_ℂ := by
  change ⟪polar.adjoint (productCut T (polar u)), v⟫_ℂ =
    ⟪u, polar.adjoint (productCut T (polar v))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    productCut_symmetric hT]

theorem cartesianRadialOperator_idempotent {T : Op lineHilbert} (hproj : IsIdempotentElem T)
    (hT : ∀ u : LineL2, ∀ᵐ t ∂volume, t ≤ 0 → T u t = 0) (u : CartesianCoefficients) :
    cartesianRadialOperator T (cartesianRadialOperator T u) = cartesianRadialOperator T u := by
  change polar.adjoint (productCut T (polar (cartesianRadialOperator T u))) =
    polar.adjoint (productCut T (polar u))
  rw [cartesianRadialOperator_polar hT, productCut_idempotent hproj]


private theorem measurableSet_screen {A : Type*} [MeasurableSpace A]
    {p : A → Space3} {u : A → Fibre} (hp : Measurable p)
    (hu : ∀ j, Measurable (fun a => u a j)) : MeasurableSet {z | Screen (p z) (u z)} := by
  simp only [Screen, ofPred_forall, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hu _) (hu _)
  · exact measurableSet_eq_fun (Finset.measurable_sum _ fun _ _ => hu _) measurable_const
  · refine MeasurableSet.iInter fun j => measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact (Complex.continuous_ofReal.measurable.comp
      ((PiLp.continuous_apply _ _ i).measurable.comp hp)).mul (hu (tt i j))

private theorem lineOperator_preserves_relation {ι : Type*} [Fintype ι]
    (T : Op lineHilbert) (w : ι → ℂ) (v : ι → LineL2)
    (h : ∀ᵐ k ∂volume, ∑ i, w i * v i k = 0) :
    ∀ᵐ k ∂volume, ∑ i, w i * T (v i) k = 0 := by
  have he (z : ι → LineL2) :
      ⇑(∑ i, w i • z i) =ᵐ[volume] fun k => ∑ i, w i * z i k := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (w i) (z i))] with k hk
    exact Finset.sum_congr rfl fun i _ => hk i
  have hzero : (fun k => ∑ i, w i * v i k) =ᵐ[volume] (0 : ℝ → ℂ) := h
  have hz : (∑ i, w i • v i) = 0 :=
    Lp.ext ((he v).trans (hzero.trans (Lp.coeFn_zero _ _ _).symm))
  have ht : (∑ i, w i • T (v i)) = 0 := by
    simpa only [_root_.map_sum, map_smul, map_zero] using congrArg T hz
  exact (he _).symm.trans (ht ▸ Lp.coeFn_zero _ _ _)

private theorem lineOperator_preserves_screen (T : Op lineHilbert) (p : Space3)
    (v : Component → LineL2) (h : ∀ᵐ k ∂volume, Screen p (fun a => v a k)) :
    ∀ᵐ k ∂volume, Screen p (fun a => T (v a) k) := by
  have hsym (i j : Axis) : v (tt i j) = v (tt j i) :=
    Lp.ext (h.mono fun _ hk => hk.1 i j)
  have htrace : ∀ᵐ k ∂volume, ∑ i, T (v (tt i i)) k = 0 := by
    simpa only [one_mul] using lineOperator_preserves_relation T (fun _ : Axis => 1)
      (fun i => v (tt i i)) (h.mono fun _ hk => by simpa only [one_mul] using hk.2.1)
  have htrans (j : Axis) : ∀ᵐ k ∂volume, ∑ i, (p i : ℂ) * T (v (tt i j)) k = 0 :=
    lineOperator_preserves_relation T (fun i => (p i : ℂ)) (fun i => v (tt i j))
      (h.mono fun _ hk => hk.2.2 j)
  filter_upwards [htrace, ae_all_iff.mpr htrans] with k hr ht
  exact ⟨fun i j => congrArg (fun z : LineL2 => T z k) (hsym i j), hr, ht⟩

private theorem screen_direction {b : ℝ} (hb : b ≠ 0) (k : Space3) (f : Fibre) :
    Screen (b • k) f ↔ Screen k f := by
  refine ⟨screen_of_smul hb, fun h => screen_of_smul (inv_ne_zero hb) ?_⟩
  rwa [smul_smul, inv_mul_cancel₀ hb, one_smul]

private theorem screen_fibre {b : ℂ} (hb : b ≠ 0) (k : Space3) (f : Fibre) :
    Screen k (b • f) ↔ Screen k f := by
  refine ⟨fun h => ?_, screen_smul b⟩
  simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul] using screen_smul b⁻¹ h

private theorem radialChart_screen_iff (u : Component → CartesianCoefficients) :
    (∀ᵐ k ∂(volume : Measure Space3), Screen k (fun j => u j k)) ↔
      ∀ᵐ p ∂(RadialMeasure), Screen p.1.val (fun j => polar (u j) p) := by
  rw [ae_momentum_radial_iff (P := fun k => Screen k (fun j => u j k))
    (measurableSet_screen measurable_id
    (fun j => (Lp.stronglyMeasurable (u j)).measurable))]
  have he := ae_all_iff.mpr (fun j => radialChart_ae (u j))
  apply Filter.eventually_congr
  filter_upwards [he] with p hp
  change (0 < p.2 → Screen (p.2 • p.1.val) (fun j => u j (p.2 • p.1.val))) ↔
    Screen p.1.val (fun j => radialChart (u j) p)
  rw [show (fun j => radialChart (u j) p) = _ from funext hp]
  by_cases ht : 0 < p.2
  · simp only [ht, true_implies, radialCoefficient, ite_true]
    change Screen (p.2 • p.1.val) (fun j => u j (p.2 • p.1.val)) ↔
      Screen p.1.val ((p.2 : ℂ) • (fun j => u j (p.2 • p.1.val)))
    rw [screen_direction ht.ne', screen_fibre (Complex.ofReal_ne_zero.mpr ht.ne')]
  · simp [radialCoefficient, ht, Screen]

private theorem productCut_screen (T : Op lineHilbert) (u : Component → RadialCoefficients)
    (h : ∀ᵐ p ∂(RadialMeasure), Screen p.1.val (fun j => u j p)) :
    ∀ᵐ p ∂(RadialMeasure), Screen p.1.val (fun j => productCut T (u j) p) := by
  let o (j : Component) := productCut T (u j)
  apply (ae_prod_iff_ae_ae (measurableSet_screen
    (measurable_subtype_coe.comp measurable_fst)
    (fun j => (Lp.stronglyMeasurable (o j)).measurable))).mpr
  filter_upwards [ae_all_iff.mpr (fun j => ae_radialProductOperator_toLp T (u j)),
    ae_ae_of_ae_prod h] with n hn hs
  choose ho hi he using hn
  let v (j : Component) : LineL2 := (hi j).toLp _
  have hv : ∀ᵐ k ∂volume, Screen n.val (fun j => v j k) := by
    filter_upwards [hs, ae_all_iff.mpr (fun j => (hi j).coeFn_toLp)] with k hk he
    exact (funext he).symm ▸ hk
  have houtput (j : Component) : (fun k => T (v j) k) =ᵐ[volume] fun k => o j (n, k) := by
    change (fun k => T ((hi j).toLp _) k) =ᵐ[volume] fun k => o j (n, k)
    rw [← he j]
    exact (ho j).coeFn_toLp
  filter_upwards [lineOperator_preserves_screen T n.val v hv, ae_all_iff.mpr houtput] with k hk he
  exact funext he ▸ hk

/-- Acting fibrewise preserves the transverse, symmetric and trace-free
constraints in the original physical Cartesian polarization. -/
theorem cartesianRadialOperator_screen {T : Op lineHilbert}
    (hT : ∀ u : LineL2, ∀ᵐ t ∂volume, t ≤ 0 → T u t = 0)
    (u : Component → CartesianCoefficients)
    (hs : ∀ᵐ k ∂(volume : Measure Space3), Screen k (fun j => u j k)) :
    ∀ᵐ k ∂(volume : Measure Space3),
      Screen k (fun j => cartesianRadialOperator T (u j) k) := by
  apply (radialChart_screen_iff _).mpr
  simp_rw [cartesianRadialOperator_polar hT]
  exact productCut_screen T _ ((radialChart_screen_iff u).mp hs)


private abbrev cartesianAmp {f : Amp} (hf : Amplitude f) (a : Component) :
    CartesianCoefficients := (hf.1 a).toLp (f · a)

private theorem pairAmp_cartesian {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp f g = ∑ a, ⟪cartesianAmp hf a, cartesianAmp hg a⟫_ℂ := by
  let u := cartesianAmp hf
  let v := cartesianAmp hg
  have h₁ := ae_all_iff.mpr (fun a => (hf.1 a).coeFn_toLp)
  have h₂ := ae_all_iff.mpr (fun a => (hg.1 a).coeFn_toLp)
  calc
    pairAmp f g = ∫ k, ∑ a, ⟪u a k, v a k⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [h₁, h₂] with k hu hv
      exact Finset.sum_congr rfl fun a _ => by
        rw [show u a k = f k a from hu a, show v a k = g k a from hv a, RCLike.inner_apply']
    _ = ∑ a, ⟪u a, v a⟫_ℂ := by
      rw [integral_finsetSum Finset.univ (fun a _ => L2.integrable_inner (𝕜 := ℂ) (u a) (v a))]
      exact Finset.sum_congr rfl fun a _ => (L2.inner_def (u a) (v a)).symm

/-- Cartesian representative of the common radial operation on
transverse amplitudes. -/
def cartesianRadialAmplitude (T : Op lineHilbert) (f : Amp) : Amp :=
  if h : Amplitude f then fun k a => cartesianRadialOperator T (cartesianAmp h a) k else 0

private theorem cartesianRadialAmplitude_apply (T : Op lineHilbert) {f : Amp} (hf : Amplitude f) :
    cartesianRadialAmplitude T f = fun k a => cartesianRadialOperator T (cartesianAmp hf a) k :=
  dite_eq_left hf

theorem cartesianRadialAmplitude_valid {T : Op lineHilbert}
    (hT : ∀ u : LineL2, ∀ᵐ t ∂volume, t ≤ 0 → T u t = 0) {f : Amp} (hf : Amplitude f) :
    Amplitude (cartesianRadialAmplitude T f) := by
  rw [cartesianRadialAmplitude_apply T hf]
  refine ⟨fun a => Lp.memLp _, cartesianRadialOperator_screen hT _ ?_⟩
  filter_upwards [hf.2, ae_all_iff.mpr (fun a => (hf.1 a).coeFn_toLp)] with k hs he
  exact (funext he).symm ▸ hs

private theorem cartesianAmp_radialAmplitude {T : Op lineHilbert}
    (hT : ∀ u : LineL2, ∀ᵐ t ∂volume, t ≤ 0 → T u t = 0) {f : Amp} (hf : Amplitude f)
    (a : Component) :
    cartesianAmp (cartesianRadialAmplitude_valid hT hf) a =
      cartesianRadialOperator T (cartesianAmp hf a) := by
  apply Lp.ext
  filter_upwards [((cartesianRadialAmplitude_valid hT hf).1 a).coeFn_toLp] with k h
  exact h.trans (congrFun (congrFun (cartesianRadialAmplitude_apply T hf) k) a)

/-- The common scalar projection induces one orthogonal projection on
the screened one-particle amplitudes used by the Fock merge. -/
def physicalWaveProjection (T : Op lineHilbert) (hproj : IsStarProjection T)
    (hT : ∀ u : LineL2, ∀ᵐ t ∂volume, t ≤ 0 → T u t = 0) : WaveProjection where
  keep := cartesianRadialAmplitude T
  valid _ hf := cartesianRadialAmplitude_valid hT hf
  symmetric f g hf hg := by
    rw [pairAmp_cartesian (cartesianRadialAmplitude_valid hT hf) hg,
      pairAmp_cartesian hf (cartesianRadialAmplitude_valid hT hg)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [cartesianAmp_radialAmplitude hT hf, cartesianAmp_radialAmplitude hT hg,
        cartesianRadialOperator_symmetric hproj.isSelfAdjoint]
  idempotent f g hf hg := by
    have h₁ := cartesianRadialAmplitude_valid hT hg
    have h₂ := cartesianRadialAmplitude_valid hT h₁
    rw [pairAmp_cartesian hf h₂, pairAmp_cartesian hf h₁]
    exact Finset.sum_congr rfl fun a _ => by
      rw [cartesianAmp_radialAmplitude hT h₁, cartesianAmp_radialAmplitude hT hg,
        cartesianRadialOperator_idempotent hproj.isIdempotentElem hT]

end QG.Scalar.Microscopic
