import QG.Scalar.Scattering.Radial.OccupationRadialPV
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Scalar.Scattering.Radial.Injections

/-! Validity of the physical occupation radial transform on Fock sectors. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem ae_coe_finset_sum_smul {ι : Type*} [Fintype ι] (d : ι → ℂ)
    (a : ι → RadialScalarL2) :
    ⇑(∑ j, d j • a j) =ᵐ[volume] fun y => ∑ j, d j * a j y :=
  (Lp.coeFn_fun_finsetSum _ _).trans <| by
    filter_upwards [ae_all_iff.mpr (fun j => Lp.coeFn_smul (d j) (a j))] with y hy
    exact Finset.sum_congr rfl (fun j _ => hy j)

private theorem ae_scalar_apply_sum_zero {ι : Type*} [Fintype ι]
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (d : ι → ℂ) (a : ι → RadialScalarL2)
    (ha : ∀ᵐ y ∂volume, ∑ j, d j * a j y = 0) :
    ∀ᵐ y ∂volume, ∑ j, d j * T (a j) y = 0 := by
  have h₀ : (fun y => ∑ j, d j * a j y) =ᵐ[volume] (0 : ℝ → ℂ) := ha
  have h : (∑ j, d j • a j) = 0 :=
    Lp.ext <| (ae_coe_finset_sum_smul d a).trans (h₀.trans (Lp.coeFn_zero _ _ _).symm)
  have hT : (∑ j, d j • T (a j)) = 0 := by
    simpa only [_root_.map_sum, map_smul, map_zero] using congrArg T h
  exact (ae_coe_finset_sum_smul d (fun j => T (a j))).symm.trans <| by
    rw [hT]
    exact Lp.coeFn_zero _ _ _

private theorem ae_scalar_apply_screen {n : ℕ} (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    (p : Shell n) (a : Spins n → RadialScalarL2)
    (ha : ∀ᵐ y ∂volume, SpinScreened p (fun i => a i y)) :
    ∀ᵐ y ∂volume, SpinScreened p (fun i => T (a i) y) := by
  simp only [SpinScreened, ae_all_iff]
  intro l i
  have hsym (r s : Axis) : a (Function.update i l (tt r s)) = a (Function.update i l (tt s r)) :=
    Lp.ext (ha.mono fun y hy => (hy l i).1 r s)
  have htr : ∀ᵐ y ∂volume, ∑ r, T (a (Function.update i l (tt r r))) y = 0 := by
    simpa only [one_mul] using ae_scalar_apply_sum_zero T (fun _ : Axis => 1)
      (fun r => a (Function.update i l (tt r r))) (ha.mono fun y hy => by
        simpa only [one_mul] using (hy l i).2.1)
  have htrans (s : Axis) : ∀ᵐ y ∂volume, ∑ r, (p l r : ℂ) *
      T (a (Function.update i l (tt r s))) y = 0 :=
    ae_scalar_apply_sum_zero T (fun r : Axis => (p l r : ℂ))
      (fun r => a (Function.update i l (tt r s))) (ha.mono fun y hy => (hy l i).2.2 s)
  filter_upwards [htr, ae_all_iff.mpr htrans] with y hy hz
  exact ⟨fun r s => congrArg (fun a => T a y) (hsym r s), hy, hz⟩

private theorem measurableSet_spinScreened {X : Type*} [MeasurableSpace X] {n : ℕ}
    {p : X → Shell n} {a : X → Spins n → ℂ} (hp : Measurable p)
    (ha : ∀ i, Measurable (fun z => a z i)) : MeasurableSet {z | SpinScreened (p z) (a z)} := by
  simp only [SpinScreened, Screen, ofPred_forall, ofPred_and]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun s => measurableSet_eq_fun (ha _) (ha _)
  · refine (measurableSet_eq_fun (Finset.measurable_sum _ fun _ _ => ha _) measurable_const).inter ?_
    apply MeasurableSet.iInter
    intro s
    refine measurableSet_eq_fun (Finset.measurable_sum _ fun r _ => ?_) measurable_const
    have hpr : Measurable (fun z => p z l r) :=
      (PiLp.continuous_apply _ _ r).measurable.comp ((measurable_pi_apply l).comp hp)
    exact (Complex.continuous_ofReal.measurable.comp hpr).mul (ha _)

private theorem ae_radialProductOperator_screen {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {p : X → Shell n} (hp : Measurable p)
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (f : Spins n → Lp ℂ 2 (μ.prod (volume : Measure ℝ)))
    (hf : ∀ᵐ z ∂μ.prod (volume : Measure ℝ), SpinScreened (p z.1) (fun i => f i z)) :
    ∀ᵐ z ∂μ.prod (volume : Measure ℝ),
      SpinScreened (p z.1) (fun i => radialProductOperator μ T (f i) z) := by
  let o (i : Spins n) := radialProductOperator μ T (f i)
  have hm := measurableSet_spinScreened (hp.comp measurable_fst)
    (fun i => (Lp.stronglyMeasurable (o i)).measurable)
  apply (ae_prod_iff_ae_ae hm).mpr
  have hsec := ae_all_iff.mpr (fun i => ae_radialProductOperator_toLp (μ := μ) T (f i))
  filter_upwards [hsec, ae_ae_of_ae_prod hf] with x hx hscreen
  choose ho hi he using hx
  let a (i : Spins n) : RadialScalarL2 := (hi i).toLp _
  have hin := ae_all_iff.mpr (fun i => (hi i).coeFn_toLp)
  have hdata : ∀ᵐ y ∂volume, SpinScreened (p x) (fun i => a i y) := by
    filter_upwards [hin, hscreen] with y hy hs
    have eqfn : (fun i => a i y) = fun i => f i (x, y) := funext hy
    rwa [eqfn]
  have hout (i : Spins n) : (fun y => T (a i) y) =ᵐ[volume] fun y => o i (x, y) := by
    change (fun y => T ((hi i).toLp _) y) =ᵐ[volume] fun y => o i (x, y)
    rw [← he i]
    exact (ho i).coeFn_toLp
  filter_upwards [ae_scalar_apply_screen T (p x) a hdata, ae_all_iff.mpr hout] with y hy hz
  rw [← funext hz]
  exact hy

theorem occupationRadialProductOutput_screen {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    (u : Sector (2+n))
    (hu : ∀ i, MemLp (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2 u z.2 i)
      2 (occupationLogMassProduct n))
    (hs : ∀ᵐ z ∂occupationLogMassProduct n, SpinScreened z.1.2 (restWave ϑ z.1.1 z.1.2 u z.2)) :
    ∀ᵐ z ∂occupationLogMassProduct n,
      SpinScreened z.1.2 (occupationRadialProductOutput ϑ width u hu z) := by
  let f (i : Spins (2+n)) : Lp ℂ 2 (occupationLogMassProduct n) := (hu i).toLp _
  have hin := ae_all_iff.mpr (fun i => (hu i).coeFn_toLp)
  have hf : ∀ᵐ z ∂occupationLogMassProduct n, SpinScreened z.1.2 (fun i => f i z) := by
    filter_upwards [hin, hs] with z hz hsz
    have eqfn : (fun i => f i z) = restWave ϑ z.1.1 z.1.2 u z.2 := funext hz
    rwa [eqfn]
  exact ae_radialProductOperator_screen measurable_snd (radialWidthOperator ϑ width) f hf

private theorem ae_occupationPacket_of_cartesian (c : Constants) (n : ℕ)
    {P : Shell (2+n) → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ p ∂occupationPacketMeasure n, P (c.hbar⁻¹ • p) :=
  ((quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae h).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
        (fun p => ENNReal.ofReal (onShell p))).ae_le

theorem occupationRestWave_screen_of_ordered (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    ∀ᵐ z ∂occupationLogMassProduct n, SpinScreened z.1.2 (restWave ϑ z.1.1 z.1.2 u z.2) := by
  have hscreen : ∀ᵐ k ∂volume, SpinScreened k (cartesian c u k) :=
    hu.2.mono fun _ h l i => h i l
  have hp : ∀ᵐ p ∂occupationPacketMeasure n, SpinScreened p (u p) := by
    filter_upwards [ae_occupationPacket_of_cartesian c n hscreen, ae_invariant_cartesian c n u]
      with p hs he
    rw [← he]
    exact spinScreened_const_mul _ ((spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp hs)
  have hq : ∀ᵐ z ∂occupationLogMassProduct n, massShell z.1.2 :=
    quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_snd.ae (ae_occupationRestMeasure_massShell n))
  filter_upwards [hq, (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hp] with z hz hsz
  exact restWave_screen ϑ z.1.1 hz.1 u z.2 hsz

theorem occupationRadialTransform_screen (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    ∀ᵐ k ∂(volume : Measure (Shell (2+n))),
      SpinScreened k (cartesian c (Canonical.LogMass.transform ϑ width u) k) := by
  let h := memLp_occupationRestWave_of_ordered c ϑ n hu
  have hpv := (occupationRadialProduct_principal c ϑ hw u h).1
  apply transform_screen_ae_of_restWave c ϑ width u hpv
  have hcoord : ∀ᵐ z ∂occupationLogMassProduct n,
      ∀ᵐ y ∂(volume : Measure ℝ), SpinScreened z.1.2 (restWave ϑ z.1.1 z.1.2 u y) :=
    quasiMeasurePreserving_fst.ae (ae_ae_of_ae_prod (occupationRestWave_screen_of_ordered c ϑ n hu))
  exact (ae_occupationLogMassCoordinates_cartesian c ϑ n hcoord).mono fun _ hk _ => hk

private theorem restWave_pointwise_add {n : ℕ} (ϑ : Cutoff) (v : Space3) (q : Shell n)
    (u w : Sector n) (y : ℝ) (i : Spins n) :
    restWave ϑ v q (u + w) y i = restWave ϑ v q u y i + restWave ϑ v q w y i := by
  simp only [restWave, transport, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem restWave_pointwise_smul {n : ℕ} (ϑ : Cutoff) (v : Space3) (q : Shell n)
    (a : ℂ) (u : Sector n) (y : ℝ) (i : Spins n) :
    restWave ϑ v q (a • u) y i = a * restWave ϑ v q u y i := by
  unfold restWave transport
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]

private theorem radialReconstruct_pointwise_add {n : ℕ} (p : Shell n) (a b : Spins n → ℂ)
    (i : Spins n) :
    radialReconstruct p (a + b) i = radialReconstruct p a i + radialReconstruct p b i := by
  simp only [radialReconstruct, transport, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

private theorem radialReconstruct_pointwise_smul {n : ℕ} (p : Shell n) (a : ℂ)
    (b : Spins n → ℂ) (i : Spins n) :
    radialReconstruct p (a • b) i = a * radialReconstruct p b i := by
  unfold radialReconstruct transport
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, mul_div_assoc]

theorem occupationRadialTransform_congr (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {u v : Sector (2+n)}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (he : u =ᵐ[occupationPacketMeasure n] v) :
    cartesian c (Canonical.LogMass.transform ϑ width u) =ᵐ[volume]
      cartesian c (Canonical.LogMass.transform ϑ width v) := by
  let hu' := memLp_occupationRestWave_of_ordered c ϑ n hu
  let hv' := memLp_occupationRestWave_of_ordered c ϑ n hv
  have hproduct (i : Spins (2+n)) :
      (fun z => restWave ϑ z.1.1 z.1.2 u z.2 i) =ᵐ[occupationLogMassProduct n]
        fun z => restWave ϑ z.1.1 z.1.2 v z.2 i := by
    filter_upwards [(quasiMeasurePreserving_occupationLogMassShell ϑ n).ae he] with z hz
    have h : u (shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)) =
        v (shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)) := hz
    simp only [restWave, h]
  have ho (z : OccupationLogMassSpace n) :
      occupationRadialProductOutput ϑ width u hu' z = occupationRadialProductOutput ϑ width v hv' z := by
    funext i
    simp only [occupationRadialProductOutput, (hu' i).toLp_congr (hv' i) (hproduct i)]
  filter_upwards [(occupationRadialProduct_principal c ϑ hw u hu').2,
    (occupationRadialProduct_principal c ϑ hw v hv').2] with k hku hkv
  funext i
  simp only [cartesian, hku, hkv, ho]

theorem occupationRadialTransform_add (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {u v : Sector (2+n)}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    cartesian c (Canonical.LogMass.transform ϑ width (u + v)) =ᵐ[volume]
      cartesian c (Canonical.LogMass.transform ϑ width u) +
        cartesian c (Canonical.LogMass.transform ϑ width v) := by
  let U (i : Spins (2+n)) (z : OccupationLogMassSpace n) := restWave ϑ z.1.1 z.1.2 u z.2 i
  let V (i : Spins (2+n)) (z : OccupationLogMassSpace n) := restWave ϑ z.1.1 z.1.2 v z.2 i
  let W (i : Spins (2+n)) (z : OccupationLogMassSpace n) := restWave ϑ z.1.1 z.1.2 (u + v) z.2 i
  have hW (i : Spins (2+n)) : W i = U i + V i :=
    funext fun z => restWave_pointwise_add ϑ z.1.1 z.1.2 u v z.2 i
  let hu' := memLp_occupationRestWave_of_ordered c ϑ n hu
  let hv' := memLp_occupationRestWave_of_ordered c ϑ n hv
  have hsum (i : Spins (2+n)) : MemLp (W i) 2 (occupationLogMassProduct n) :=
    hW i ▸ (hu' i).add (hv' i)
  let O : Lp ℂ 2 (occupationLogMassProduct n) →L[ℂ] Lp ℂ 2 (occupationLogMassProduct n) :=
    radialProductOperator ((volume : Measure Space3).prod (occupationRestMeasure n)) (radialWidthOperator ϑ width)
  have ho : ∀ᵐ z ∂occupationLogMassProduct n,
      occupationRadialProductOutput ϑ width (u + v) hsum z =
        occupationRadialProductOutput ϑ width u hu' z + occupationRadialProductOutput ϑ width v hv' z := by
    have he (i : Spins (2+n)) :
        (hsum i).toLp (W i) = (hu' i).toLp (U i) + (hv' i).toLp (V i) :=
      ((hsum i).toLp_congr ((hu' i).add (hv' i)) (Eventually.of_forall (congrFun (hW i)))).trans
        ((hu' i).toLp_add (hv' i))
    have hs (i : Spins (2+n)) : ∀ᵐ z ∂occupationLogMassProduct n,
        O ((hsum i).toLp (W i)) z = O ((hu' i).toLp (U i)) z + O ((hv' i).toLp (V i)) z := by
      rw [he i, map_add]
      exact Lp.coeFn_add _ _
    exact (ae_all_iff.mpr hs).mono fun _ h => funext h
  filter_upwards [ae_occupationLogMassCoordinates_cartesian c ϑ n ho,
    (occupationRadialProduct_principal c ϑ hw (u + v) hsum).2,
    (occupationRadialProduct_principal c ϑ hw u hu').2,
    (occupationRadialProduct_principal c ϑ hw v hv').2] with k hk hs hku hkv
  funext i
  simp only [Pi.add_apply, cartesian, hs, hk, radialReconstruct_pointwise_add, hku, hkv, add_div]

theorem occupationRadialTransform_smul (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} (a : ℂ) {u : Sector (2+n)}
    (hu : Ordered (cartesian c u)) :
    cartesian c (Canonical.LogMass.transform ϑ width (a • u)) =ᵐ[volume]
      a • cartesian c (Canonical.LogMass.transform ϑ width u) := by
  let U (i : Spins (2+n)) (z : OccupationLogMassSpace n) := restWave ϑ z.1.1 z.1.2 u z.2 i
  let W (i : Spins (2+n)) (z : OccupationLogMassSpace n) := restWave ϑ z.1.1 z.1.2 (a • u) z.2 i
  have hW (i : Spins (2+n)) : W i = a • U i :=
    funext fun z => restWave_pointwise_smul ϑ z.1.1 z.1.2 a u z.2 i
  let hu' := memLp_occupationRestWave_of_ordered c ϑ n hu
  have hscaled (i : Spins (2+n)) : MemLp (W i) 2 (occupationLogMassProduct n) :=
    hW i ▸ (hu' i).const_smul a
  let O : Lp ℂ 2 (occupationLogMassProduct n) →L[ℂ] Lp ℂ 2 (occupationLogMassProduct n) :=
    radialProductOperator ((volume : Measure Space3).prod (occupationRestMeasure n)) (radialWidthOperator ϑ width)
  have ho : ∀ᵐ z ∂occupationLogMassProduct n,
      occupationRadialProductOutput ϑ width (a • u) hscaled z =
        a • occupationRadialProductOutput ϑ width u hu' z := by
    have he (i : Spins (2+n)) : (hscaled i).toLp (W i) = a • (hu' i).toLp (U i) :=
      ((hscaled i).toLp_congr ((hu' i).const_smul a) (Eventually.of_forall (congrFun (hW i)))).trans
        (MemLp.toLp_const_smul a (hu' i))
    have hs (i : Spins (2+n)) : ∀ᵐ z ∂occupationLogMassProduct n,
        O ((hscaled i).toLp (W i)) z = a * O ((hu' i).toLp (U i)) z := by
      rw [he i, map_smul]
      exact Lp.coeFn_smul _ _
    exact (ae_all_iff.mpr hs).mono fun _ h => funext h
  filter_upwards [ae_occupationLogMassCoordinates_cartesian c ϑ n ho,
    (occupationRadialProduct_principal c ϑ hw (a • u) hscaled).2,
    (occupationRadialProduct_principal c ϑ hw u hu').2] with k hk hs hku
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, cartesian, hs, hk, radialReconstruct_pointwise_smul, hku,
    mul_div_assoc]

private theorem ordered_of_ae_eq {n : ℕ} {f g : Sector n} (hf : Ordered f)
    (he : f =ᵐ[volume] g) : Ordered g := by
  refine ⟨fun i => MemLp.ae_eq (he.mono fun _ h => congrFun h i) (hf.1 i), ?_⟩
  filter_upwards [he, hf.2] with k hk hs
  rwa [← hk]

theorem occupationCartesianRadialTransform_screen (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {f : Sector (2+n)} (hf : Ordered f) :
    ∀ᵐ k ∂(volume : Measure (Shell (2+n))),
      SpinScreened k (cartesian c (Canonical.LogMass.transform ϑ width (invariant c f)) k) :=
  occupationRadialTransform_screen c ϑ hw (ordered_of_ae_eq hf (ae_cartesian_invariant c f).symm)

theorem occupationCartesianRadialTransform_add (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {f g : Sector (2+n)} (hf : Ordered f) (hg : Ordered g) :
    cartesian c (Canonical.LogMass.transform ϑ width (invariant c (f + g))) =ᵐ[volume]
      cartesian c (Canonical.LogMass.transform ϑ width (invariant c f)) +
        cartesian c (Canonical.LogMass.transform ϑ width (invariant c g)) := by
  have he : invariant c (f + g) = invariant c f + invariant c g := by
    funext p i
    simp only [invariant, Pi.add_apply, mul_add]
  rw [he]
  exact occupationRadialTransform_add c ϑ hw (ordered_of_ae_eq hf (ae_cartesian_invariant c f).symm)
    (ordered_of_ae_eq hg (ae_cartesian_invariant c g).symm)

theorem occupationCartesianRadialTransform_smul (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} (a : ℂ) {f : Sector (2+n)} (hf : Ordered f) :
    cartesian c (Canonical.LogMass.transform ϑ width (invariant c (a • f))) =ᵐ[volume]
      a • cartesian c (Canonical.LogMass.transform ϑ width (invariant c f)) := by
  have he : invariant c (a • f) = a • invariant c f := by
    funext p i
    simp only [invariant, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [he]
  exact occupationRadialTransform_smul c ϑ hw a
    (ordered_of_ae_eq hf (ae_cartesian_invariant c f).symm)

theorem occupationCartesianRadialTransform_congr (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {f g : Sector (2+n)} (hf : Ordered f)
    (he : f =ᵐ[volume] g) :
    cartesian c (Canonical.LogMass.transform ϑ width (invariant c f)) =ᵐ[volume]
      cartesian c (Canonical.LogMass.transform ϑ width (invariant c g)) := by
  have hfg : invariant c f =ᵐ[occupationPacketMeasure n] invariant c g := by
    filter_upwards [ae_occupationPacket_of_cartesian c n he] with p hp
    funext i
    simp only [invariant, hp]
  exact occupationRadialTransform_congr c ϑ hw
    (ordered_of_ae_eq hf (ae_cartesian_invariant c f).symm)
    (ordered_of_ae_eq hf (he.trans (ae_cartesian_invariant c g).symm)) hfg

private theorem symmetrize_pointwise_perm {n : ℕ} (f : Sector n) (σ : Equiv.Perm (Fin n))
    (k : Shell n) (i : Spins n) :
    symmetrize f (k ∘ σ) (i ∘ σ) = symmetrize f k i := by
  unfold symmetrize
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) => f (k ∘ τ) (i ∘ τ))

theorem exists_measurable_symmetric_representative {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    ∃ g : Sector n, (∀ i, Measurable (fun k => g k i)) ∧
      (∀ σ : Equiv.Perm (Fin n), ∀ k i, g (k ∘ σ) (i ∘ σ) = g k i) ∧ f =ᵐ[volume] g := by
  let h (i : Spins n) := (hf.1 i).aestronglyMeasurable.aemeasurable
  let g₀ (k : Shell n) (i : Spins n) := (h i).mk (fun k => f k i) k
  have hm (i : Spins n) : Measurable (fun k => g₀ k i) := (h i).measurable_mk
  have he : f =ᵐ[volume] g₀ := (ae_all_iff.mpr (fun i => (h i).ae_eq_mk)).mono fun _ hz => funext hz
  refine ⟨symmetrize g₀, fun i => ?_, symmetrize_pointwise_perm g₀, ?_⟩
  · unfold symmetrize
    refine (Finset.measurable_sum (Finset.univ : Finset (Equiv.Perm (Fin n))) ?_).div_const _
    intro σ _
    exact (hm (i ∘ σ)).comp (Boson.shell_perm_preserving σ).measurable
  · have hperm := ae_all_iff.mpr
      (fun σ : Equiv.Perm (Fin n) => (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae he)
    filter_upwards [hperm, ae_all_iff.mpr hf.2.1] with k hk hs
    funext i
    have heq (σ : Equiv.Perm (Fin n)) : g₀ (k ∘ σ) (i ∘ σ) = f k i :=
      (congrFun (hk σ).symm (i ∘ σ)).trans (hs σ i)
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [symmetrize, heq, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    exact (mul_div_cancel_left₀ _ hn).symm

theorem occupationCartesianRadialTransform_symmetric (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {f : Sector (2+n)} (hf : SymmetricSector f)
    (σ : Equiv.Perm (Fin (2+n))) :
    ∀ᵐ k ∂(volume : Measure (Shell (2+n))), ∀ i,
      cartesian c (Canonical.LogMass.transform ϑ width (invariant c f)) (k ∘ σ) (i ∘ σ) =
        cartesian c (Canonical.LogMass.transform ϑ width (invariant c f)) k i := by
  obtain ⟨g, _, hgs, he⟩ := exists_measurable_symmetric_representative hf
  have hfg := occupationCartesianRadialTransform_congr c ϑ hw ⟨hf.1, hf.2.2⟩ he
  have hEq : (fun q j => g (q ∘ σ) (j ∘ σ)) = g := funext fun q => funext (hgs σ q)
  filter_upwards [hfg, (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hfg] with k hk hp i
  rw [hp, hk, cartesian_transform_invariant_perm, hEq]

end QG.Scalar.Scattering
