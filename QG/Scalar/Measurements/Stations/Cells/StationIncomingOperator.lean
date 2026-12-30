import QG.Scalar.Measurements.Stations.Cells.StationRadialIngoingTime
import QG.Scalar.Measurements.Stations.Cells.StationRadialOperator
import QG.Scalar.Measurements.Stations.Cells.StationRadialSolve

/-! The exponentially weighted incoming integral on the capped radial strip. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Interval

namespace QG.Scalar.Measurements.Stations

open private ingoingWindow ingoingMeasure ingoingRadius ingoingKernel ingoingIntegrand
  ingoingWindow_ae ingoing_ratios ingoingIntegrand_continuous stationRadialIngoing_eq_integral
  from QG.Scalar.Measurements.Stations.Cells.StationRadialIngoingTime

set_option autoImplicit false

local notation "X" => ((ℝ × ℝ) →ᵇ ℝ)

private def incomingBulk (P : ℝ → ℝ) (L : ℝ) (f : X) (p z : ℝ × ℝ) : ℝ :=
  Real.exp (-L*(p.2*z.1+z.2)) * ingoingIntegrand P f p z

private def incomingTrace (L : ℝ) (f : X) (p : ℝ × ℝ) (y : ℝ) : ℝ :=
  Real.exp (-L*y) * f (p.1+y,p.2+y)

private def incomingValue (P : ℝ → ℝ) (T L : ℝ) (f : X) (p : ℝ × ℝ) : ℝ :=
  -((∫ z, incomingBulk P L f p z ∂ingoingMeasure T) +
    ∫ y in Ioc 0 T, incomingTrace L f p y)/2

private theorem incomingBulk_le {P : ℝ → ℝ} {T L C : ℝ} (hL : 0 < L)
    (hC : 0 ≤ C) (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv P t| ≤ C)
    (f : X) {p z : ℝ × ℝ} (hp : 0 ≤ p.2) (hz : z ∈ ingoingWindow T) :
    ‖incomingBulk P L f p z‖ ≤ (C*‖f‖) * Real.exp (-L*z.2) := by
  obtain ⟨_,hRatio,hFactor⟩ := ingoing_ratios hp hz
  have hKernel : |ingoingKernel P p.2 z| ≤ C := by
    rw [ingoingKernel,abs_mul,abs_of_nonneg hFactor.1,← mul_one C]
    exact mul_le_mul (hb _ hRatio) hFactor.2 hFactor.1 hC
  have hExp : Real.exp (-L*(p.2*z.1+z.2)) ≤ Real.exp (-L*z.2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (le_add_of_nonneg_left (mul_nonneg hp hz.1.1.le)) (neg_nonpos.mpr hL.le))
  rw [incomingBulk,ingoingIntegrand,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_mul,Real.norm_eq_abs (ingoingKernel P p.2 z)]
  calc
    _ ≤ Real.exp (-L*z.2) * (C*‖f‖) :=
      mul_le_mul hExp
        (mul_le_mul hKernel (f.norm_coe_le_norm _) (norm_nonneg _) hC)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

private theorem incomingTrace_le (L : ℝ) (f : X) (p : ℝ × ℝ) (y : ℝ) :
    ‖incomingTrace L f p y‖ ≤ ‖f‖ * Real.exp (-L*y) := by
  rw [incomingTrace,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm ‖f‖]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le

private theorem incomingExp_integrable {T L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun y : ℝ => Real.exp (-L*y)) (Ioc 0 T) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hL) 0).mono_set fun _ hy => hy.1

private theorem incomingExp_mass {T L : ℝ} (hL : 0 < L) :
    (∫ y in Ioc 0 T, Real.exp (-L*y)) ≤ 1/L := by
  calc
    _ ≤ ∫ y in Ioi (0:ℝ), Real.exp (-L*y) :=
      setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hL) 0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        ((show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ hy => hy.1).eventuallySubset)
    _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hL)]; simp

private theorem incomingBulk_regular {P : ℝ → ℝ} {T L C : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hP : Continuous (deriv P))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv P t| ≤ C) (f : X) :
    ContinuousOn (fun p => ∫ z, incomingBulk P L f p z ∂ingoingMeasure T)
      (univ ×ˢ Ici 0) ∧
    ∀ p : ℝ × ℝ, 0 ≤ p.2 → Integrable (incomingBulk P L f p) (ingoingMeasure T) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Ici 0
  have hExp : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.exp (-L*(q.1.2*q.2.1+q.2.2))) := by fun_prop
  have hJoint : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => incomingBulk P L f q.1 q.2)
      (S ×ˢ ingoingWindow T) :=
    hExp.continuousOn.mul (ingoingIntegrand_continuous hP f.continuous)
  have hMeas (p : ℝ × ℝ) (hp : p ∈ S) :
      AEStronglyMeasurable (incomingBulk P L f p) (ingoingMeasure T) := by
    rw [ingoingMeasure,Measure.prod_restrict]
    exact (hJoint.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hp,hz⟩)).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hBound (p : ℝ × ℝ) (hp : p ∈ S) : ∀ᵐ z ∂ingoingMeasure T,
      ‖incomingBulk P L f p z‖ ≤ (C*‖f‖) * Real.exp (-L*z.2) :=
    (ingoingWindow_ae T).mono fun _ hz => incomingBulk_le hL hC hb f hp.2 hz
  have hInt : Integrable (fun z : ℝ × ℝ => (C*‖f‖) * Real.exp (-L*z.2)) (ingoingMeasure T) :=
    (integrable_const _).mul_prod (incomingExp_integrable hL)
  exact ⟨continuousOn_of_dominated hMeas hBound hInt
    ((ingoingWindow_ae T).mono fun z hz => hJoint.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp,hz⟩)),
    fun p hp => hInt.mono' (hMeas p ⟨mem_univ _,hp⟩) (hBound p ⟨mem_univ _,hp⟩)⟩

private theorem incomingTrace_regular {T L : ℝ} (hL : 0 < L) (f : X) :
    Continuous (fun p => ∫ y in Ioc 0 T, incomingTrace L f p y) ∧
    ∀ p, IntegrableOn (incomingTrace L f p) (Ioc 0 T) := by
  have hf := f.continuous
  have hMeas (p : ℝ × ℝ) :
      AEStronglyMeasurable (incomingTrace L f p) (volume.restrict (Ioc 0 T)) := by
    apply Continuous.aestronglyMeasurable
    unfold incomingTrace
    fun_prop
  have hInt : IntegrableOn (fun y => ‖f‖ * Real.exp (-L*y)) (Ioc 0 T) :=
    (incomingExp_integrable hL).const_mul _
  have hBound (p : ℝ × ℝ) : ∀ᵐ y ∂volume.restrict (Ioc 0 T),
      ‖incomingTrace L f p y‖ ≤ ‖f‖ * Real.exp (-L*y) :=
    Eventually.of_forall (incomingTrace_le L f p)
  refine ⟨continuous_of_dominated hMeas hBound hInt (Eventually.of_forall fun y => ?_),
    fun p => hInt.mono' (hMeas p) (hBound p)⟩
  dsimp only [incomingTrace]
  fun_prop

private theorem incomingValue_le {P : ℝ → ℝ} {T L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv P t| ≤ C) (f : X) (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
    ‖incomingValue P T L f p‖ ≤ ((C+1)/L) * ‖f‖ := by
  have hBulk : ‖∫ z, incomingBulk P L f p z ∂ingoingMeasure T‖ ≤ (C*‖f‖)/L := by
    refine (norm_integral_le_of_norm_le
      ((integrable_const (C*‖f‖)).mul_prod (incomingExp_integrable hL))
      ((ingoingWindow_ae T).mono fun _ hz => incomingBulk_le hL hC hb f hp hz)).trans ?_
    rw [integral_prod_mul (fun _ : ℝ => C*‖f‖) (fun y : ℝ => Real.exp (-L*y)),
      integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      sub_zero,max_eq_left zero_le_one,one_smul]
    exact (mul_le_mul_of_nonneg_left (incomingExp_mass hL)
      (mul_nonneg hC (norm_nonneg f))).trans_eq (by ring)
  have hTrace : ‖∫ y in Ioc 0 T, incomingTrace L f p y‖ ≤ ‖f‖/L := by
    refine (norm_integral_le_of_norm_le ((incomingExp_integrable hL).const_mul ‖f‖)
      (Eventually.of_forall (incomingTrace_le L f p))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (incomingExp_mass hL) (norm_nonneg f)).trans_eq (by ring)
  rw [incomingValue,norm_div,norm_neg,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have h := (norm_add_le _ _).trans (add_le_add hBulk hTrace)
  calc
    _ ≤ ((C*‖f‖)/L + ‖f‖/L)/2 := div_le_div_of_nonneg_right h (by norm_num)
    _ ≤ (C+1)/L * ‖f‖ := by
      have hTotal : 0 ≤ (C+1)/L * ‖f‖ := by positivity
      rw [show ((C*‖f‖)/L + ‖f‖/L)/2 = ((C+1)/L * ‖f‖)/2 by ring]
      linarith

private theorem incomingValue_conjugate {P : ℝ → ℝ} {T L : ℝ} (hT : 0 < T)
    (f : X) (p : ℝ × ℝ) (hi : Integrable (incomingBulk P L f p) (ingoingMeasure T)) :
    stationRadialIngoing P T (fun q => Real.exp (-L*q.1) * f q) p =
      Real.exp (-L*p.1) * incomingValue P T L f p := by
  let g (q : ℝ × ℝ) := Real.exp (-L*q.1) * f q
  have hBulk : ingoingIntegrand P g p = fun z => Real.exp (-L*p.1) * incomingBulk P L f p z := by
    funext z
    dsimp only [g,ingoingIntegrand,incomingBulk,Prod.fst]
    rw [mul_add (-L),Real.exp_add]
    ring
  have hTrace (y : ℝ) : g (p.1+y,p.2+y) = Real.exp (-L*p.1) * incomingTrace L f p y := by
    dsimp only [g,incomingTrace,Prod.fst]
    rw [mul_add (-L),Real.exp_add]
    ring
  change stationRadialIngoing P T g p = _
  rw [stationRadialIngoing_eq_integral hT (hBulk.symm ▸ hi.const_mul _),hBulk,incomingValue]
  simp only [hTrace,integral_const_mul]
  ring

private theorem incomingValue_shift (P : ℝ → ℝ) (T L s : ℝ) (f g : X)
    (hfg : ∀ p : ℝ × ℝ, f p = g (p.1+s,p.2)) (p : ℝ × ℝ) :
    incomingValue P T L f p = incomingValue P T L g (p.1+s,p.2) := by
  simp only [incomingValue,incomingBulk,ingoingIntegrand,incomingTrace,hfg]
  simp only [add_right_comm p.1 _ s]

private theorem incomingValue_zero {P : ℝ → ℝ} {R T L b : ℝ}
    (f : X) (hf : ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → f p = 0)
    (p : ℝ × ℝ) (hx : 0 ≤ p.2) (hxR : p.2 ≤ R) (hp : b ≤ p.1+p.2) :
    incomingValue P T L f p = 0 := by
  have hSite (θ y : ℝ) (hθ : 0 ≤ θ) (hy : 0 ≤ y) :
      b ≤ (p.1+(p.2*θ+y)) + stationRadialRadius R (p.2*(1-θ)+y) := by
    have hRest : p.2*(1-θ) ≤ p.2 := mul_le_of_le_one_right hx (sub_le_self 1 hθ)
    have hCap : p.2*(1-θ) ≤ stationRadialRadius R (p.2*(1-θ)+y) :=
      (le_min (le_add_of_nonneg_right hy) (hRest.trans hxR)).trans (le_max_right _ _)
    nlinarith only [hp,hy,hCap]
  have hBulk : incomingBulk P L f p =ᵐ[ingoingMeasure T] fun _ => 0 :=
    (ingoingWindow_ae T).mono fun z hz => by
      have h := hf (p.1+(p.2*z.1+z.2),p.2*(1-z.1)+z.2) (hSite z.1 z.2 hz.1.1.le hz.2.1.le)
      simp only [incomingBulk,ingoingIntegrand,ingoingRadius,h,mul_zero]
  have hTrace : incomingTrace L f p =ᵐ[volume.restrict (Ioc 0 T)] fun _ => 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
      have h := hSite 0 y le_rfl hy.1.le
      simp only [mul_zero,zero_add,sub_zero,mul_one] at h
      simp only [incomingTrace,hf (p.1+y,p.2+y) h,mul_zero]
  rw [incomingValue,integral_congr_ae hBulk,integral_congr_ae hTrace]
  simp

theorem stationIncomingOperator {P : ℝ → ℝ} {R T L C : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hL : 0 < L) (hC : 0 ≤ C)
    (hP : Continuous (deriv P)) (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv P t| ≤ C) :
    ∃ B : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ), ‖B‖ ≤ (C+1)/L ∧
      (∀ (f : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ),
        stationRadialIngoing P T (fun q => Real.exp (-L*q.1) * f q)
          (p.1,stationRadialRadius R p.2) = Real.exp (-L*p.1) * B f p) ∧
      (∀ s : ℝ, ∀ f g : (ℝ × ℝ) →ᵇ ℝ, (∀ p, f p = g (p.1+s,p.2)) →
        ∀ p, B f p = B g (p.1+s,p.2)) ∧
      ∀ b : ℝ, ∀ f : (ℝ × ℝ) →ᵇ ℝ,
        (∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → f p = 0) →
        ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → B f p = 0 := by
  let clip (p : ℝ × ℝ) := (p.1,stationRadialRadius R p.2)
  have hClip : Continuous clip := by unfold clip stationRadialRadius; fun_prop
  have hx (p : ℝ × ℝ) : 0 ≤ (clip p).2 := le_max_left _ _
  have hCont (f : X) : Continuous (fun p => incomingValue P T L f (clip p)) := by
    have h := ((incomingBulk_regular (T := T) hL hC hP hb f).1.add
      (incomingTrace_regular (T := T) hL f).1.continuousOn).neg.div_const 2
    exact h.comp_continuous hClip fun p => ⟨mem_univ _,hx p⟩
  let M := (C+1)/L
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hBound (f : X) (p : ℝ × ℝ) : ‖incomingValue P T L f (clip p)‖ ≤ M * ‖f‖ :=
    incomingValue_le hL hC hb f _ (hx p)
  let B₀ : X →ₗ[ℝ] X :=
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup _ (hCont f) _ (hBound f)
      map_add' := by
        intro f g
        ext p
        let q := clip p
        have hBulk (k : X) := (incomingBulk_regular (T := T) hL hC hP hb k).2 q (hx p)
        have hTrace (k : X) := (incomingTrace_regular (T := T) hL k).2 q
        have hBulkAdd : incomingBulk P L (f+g) q = incomingBulk P L f q + incomingBulk P L g q := by
          funext z
          simp only [incomingBulk,ingoingIntegrand,BoundedContinuousFunction.add_apply,
            Pi.add_apply,mul_add]
        have hTraceAdd : incomingTrace L (f+g) q = incomingTrace L f q + incomingTrace L g q := by
          funext y
          simp only [incomingTrace,BoundedContinuousFunction.add_apply,Pi.add_apply,mul_add]
        change incomingValue P T L (f+g) q =
          incomingValue P T L f q + incomingValue P T L g q
        simp only [incomingValue,hBulkAdd,hTraceAdd,integral_add' (hBulk f) (hBulk g),
          integral_add' (hTrace f) (hTrace g)]
        ring
      map_smul' := by
        intro a f
        ext p
        let q := clip p
        have hBulkSmul : incomingBulk P L (a • f) q = fun z => a * incomingBulk P L f q z := by
          funext z
          simp only [incomingBulk,ingoingIntegrand,BoundedContinuousFunction.smul_apply,smul_eq_mul]
          ring
        have hTraceSmul : incomingTrace L (a • f) q = fun y => a * incomingTrace L f q y := by
          funext y
          simp only [incomingTrace,BoundedContinuousFunction.smul_apply,smul_eq_mul]
          ring
        change incomingValue P T L (a • f) q = a * incomingValue P T L f q
        simp only [incomingValue,hBulkSmul,hTraceSmul,integral_const_mul]
        ring }
  have hB (f : X) : ‖B₀ f‖ ≤ M * ‖f‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hCont f)
      (mul_nonneg hM (norm_nonneg f)) (hBound f)
  refine ⟨B₀.mkContinuous M hB,LinearMap.mkContinuous_norm_le B₀ hM hB,?_,?_,?_⟩
  · intro f p
    exact incomingValue_conjugate hT f (clip p)
      ((incomingBulk_regular (T := T) hL hC hP hb f).2 (clip p) (hx p))
  · intro s f g hfg p
    exact incomingValue_shift P T L s f g hfg (clip p)
  · intro b f hf p hp
    exact incomingValue_zero f hf (clip p) (hx p) (max_le hR.le (min_le_right _ _)) hp

end QG.Scalar.Measurements.Stations
