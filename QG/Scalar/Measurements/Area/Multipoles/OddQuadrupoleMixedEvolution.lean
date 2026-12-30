import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedRadial
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAnnular

/-! Radial evolution of the mixed plane superposition on the marked cone. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 600000

open private radialPlane radialPlaneD sphereMoment phaseSlope plane
  from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private mixedRadial mixedRadialD mixedRadial_hasDeriv mixedRadialD_hasDeriv
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedRadial
open private isCompact_momentumAnnulus from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAnnular

private theorem continuous_sphereMoment (m : ℕ) :
    Continuous (fun p : Space3 × ℝ => sphereMoment m p.1 p.2) := by
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have h : Continuous (fun p : (Space3 × ℝ) × Angle =>
      phaseSlope p.1.1 p.2 ^ m * plane p.1.1 (p.1.2 • p.2.val)) := by
    unfold phaseSlope plane cis
    fun_prop
  simpa only [sphereMoment, setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := solid) h
      (isCompact_univ : IsCompact (univ : Set Angle)))

private theorem continuous_radialPlane : Continuous (fun p : Space3 × ℝ => radialPlane p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_snd).mul (continuous_sphereMoment 0)

private theorem continuous_radialPlaneD : Continuous (fun p : Space3 × ℝ => radialPlaneD p.1 p.2) :=
  (continuous_sphereMoment 0).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_sphereMoment 1))

private theorem continuousOn_mixedRadial :
    ContinuousOn (fun p : Space3 × ℝ => mixedRadial p.1 p.2) {p | 0 < p.2} := by
  have hn : Continuous (fun p : Space3 × ℝ => ‖p.1‖) := continuous_fst.norm
  have hR : Continuous (fun p : Space3 × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hN : Continuous (fun p : Space3 × ℝ => (‖p.1‖ : ℂ)) := Complex.continuous_ofReal.comp hn
  have hne (p : Space3 × ℝ) (hp : p ∈ {p : Space3 × ℝ | 0 < p.2}) (m : ℕ) :
      (p.2 : ℂ)^m ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hp))
  unfold mixedRadial
  exact (((hN.pow 2).neg.continuousOn.div (hR.pow 2).continuousOn (fun p hp => hne p hp 2)).add
    (continuousOn_const.div (hR.pow 4).continuousOn (fun p hp => hne p hp 4))).mul
    continuous_radialPlane.continuousOn |>.sub
    ((continuousOn_const.div (hR.pow 3).continuousOn (fun p hp => hne p hp 3)).mul
      continuous_radialPlaneD.continuousOn)

private theorem continuousOn_mixedRadialD :
    ContinuousOn (fun p : Space3 × ℝ => mixedRadialD p.1 p.2) {p | 0 < p.2} := by
  have hR : Continuous (fun p : Space3 × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hN : Continuous (fun p : Space3 × ℝ => (‖p.1‖ : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst.norm
  have hdiv {f : Space3 × ℝ → ℂ} (hf : Continuous f) (m : ℕ) :
      ContinuousOn (fun p : Space3 × ℝ => f p / (p.2 : ℂ)^m) {p | 0 < p.2} :=
    hf.continuousOn.div (hR.pow m).continuousOn
      (fun _ hp => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hp)))
  unfold mixedRadialD
  exact ((hdiv (continuous_const.mul (hN.pow 2)) 3).sub (hdiv continuous_const 5)).mul
    continuous_radialPlane.continuousOn |>.add
    (((hdiv (hN.pow 2).neg 2).add (hdiv continuous_const 4)).mul
      continuous_radialPlaneD.continuousOn)

private theorem annulus_integral_hasDerivAt {s b r : ℝ} (hr : 0 < r)
    {F D : Space3 × ℝ → ℂ}
    (hF : ContinuousOn F (momentumAnnulus s b ×ˢ Ioi 0))
    (hD : ContinuousOn D (momentumAnnulus s b ×ˢ Ioi 0))
    (h : ∀ k ∈ momentumAnnulus s b, ∀ u > 0, HasDerivAt (fun t => F (k,t)) (D (k,u)) u) :
    HasDerivAt (fun u => ∫ k in momentumAnnulus s b, F (k,u))
      (∫ k in momentumAnnulus s b, D (k,r)) r := by
  let M := momentumAnnulus s b
  let μ : Measure Space3 := volume.restrict M
  have hM := isCompact_momentumAnnulus s b
  let : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ M).trans_lt hM.measure_lt_top⟩
  let a := r / 2
  let e := r + 1
  have ha : 0 < a := half_pos hr
  have he (t : ℝ) (ht : t ∈ Icc a e) : 0 < t := ha.trans_le ht.1
  obtain ⟨C,hC⟩ := (hM.prod (isCompact_Icc (a := a) (b := e))).exists_bound_of_continuousOn
    (hD.mono fun p hp => ⟨hp.1,he p.2 hp.2⟩)
  have hN : Ioo a e ∈ 𝓝 r := Ioo_mem_nhds (half_lt_self hr) (by dsimp [e]; linarith)
  have hFt (t : ℝ) (ht : 0 < t) : ContinuousOn (fun k => F (k,t)) M :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hk => ⟨hk,ht⟩
  have hDt : ContinuousOn (fun k => D (k,r)) M :=
    hD.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hk => ⟨hk,hr⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t k => F (k,t)) (F' := fun t k => D (k,t)) (bound := fun _ => C) hN
    (mem_of_superset hN fun t ht => (hFt t (ha.trans ht.1)).aestronglyMeasurable hM.measurableSet)
    ((hFt r hr).integrableOn_compact hM) (hDt.aestronglyMeasurable hM.measurableSet)
    ((ae_restrict_mem hM.measurableSet).mono fun k hk t ht => hC (x := (k,t))
      ⟨hk,Ioo_subset_Icc_self ht⟩)
    (integrable_const C)
    ((ae_restrict_mem hM.measurableSet).mono fun k hk t ht => h k hk t (ha.trans ht.1))).2

private def flightFrequency (k : Space3) : ℂ := -Complex.I * (‖k‖ : ℂ)

private def markedPhase (T : ℝ) (k : Space3) (r : ℝ) : ℂ := cis (-‖k‖ * (T - r))

private theorem markedPhase_hasDerivAt (T : ℝ) (k : Space3) (r : ℝ) :
    HasDerivAt (markedPhase T k) (-flightFrequency k * markedPhase T k r) r := by
  have h := (QG.Scalar.Barriers.hasDerivAt_cis (-‖k‖) (T-r)).scomp r
    ((hasDerivAt_const r T).sub (hasDerivAt_id' r))
  apply h.congr_deriv
  unfold flightFrequency markedPhase
  push_cast
  rw [Complex.real_smul]
  push_cast
  ring

/-- Mixed position moment on the cone for the reduced Fourier coefficient. -/
def mixedConePosition (s b T : ℝ) (A : Space3 → ℂ) (r : ℝ) : ℝ :=
  (∫ k in momentumAnnulus s b, (A k * markedPhase T k r) * mixedRadial k r).re

/-- The partial radial derivative sampled on the same cone. -/
def mixedConeRadial (s b T : ℝ) (A : Space3 → ℂ) (r : ℝ) : ℝ :=
  (∫ k in momentumAnnulus s b, (A k * markedPhase T k r) * mixedRadialD k r).re

/-- The partial time derivative sampled on the same cone. -/
def mixedConeTime (s b T : ℝ) (A : Space3 → ℂ) (r : ℝ) : ℝ :=
  (∫ k in momentumAnnulus s b,
    (A k * markedPhase T k r) * (flightFrequency k * mixedRadial k r)).re

/-- Partial radial derivative of the reduced position integral at fixed time. -/
theorem mixedConePosition_fixedTime_hasDerivAt {s b : ℝ} (t : ℝ) {A : Space3 → ℂ}
    (hA : ContinuousOn A (momentumAnnulus s b)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u => mixedConePosition s b (t+u) A u)
      (mixedConeRadial s b (t+r) A r) r := by
  let K := momentumAnnulus s b ×ˢ Ioi (0 : ℝ)
  let C (k : Space3) := A k * cis (-‖k‖ * t)
  have hc : Continuous (fun k : Space3 => cis (-‖k‖ * t)) := by unfold cis; fun_prop
  have hC : ContinuousOn (fun p : Space3 × ℝ => C p.1) K :=
    (hA.mul hc.continuousOn).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hd := annulus_integral_hasDerivAt (s := s) (b := b)
    (F := fun p => C p.1 * mixedRadial p.1 p.2)
    (D := fun p => C p.1 * mixedRadialD p.1 p.2) hr
    (hC.mul (continuousOn_mixedRadial.mono fun _ hp => hp.2))
    (hC.mul (continuousOn_mixedRadialD.mono fun _ hp => hp.2))
    (fun k _ _ hu => (mixedRadial_hasDeriv k hu).const_mul (C k))
  have he (u : ℝ) (k : Space3) : markedPhase (t+u) k u = cis (-‖k‖ * t) := by
    unfold markedPhase
    rw [add_sub_cancel_right]
  have hd' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd
  change HasDerivAt (fun u => (∫ k in momentumAnnulus s b, C k * mixedRadial k u).re)
      (∫ k in momentumAnnulus s b, C k * mixedRadialD k r).re r at hd'
  simpa only [mixedConePosition,mixedConeRadial,he,C] using hd'

/-- The projected chain and free evolution equations on a positive marked
cone, integrated against Lebesgue measure on the fixed annulus. -/
theorem mixedCone_hasDerivAt {s b : ℝ} (T : ℝ) {A : Space3 → ℂ}
    (hA : ContinuousOn A (momentumAnnulus s b)) {r : ℝ} (hr : 0 < r) :
    let q := mixedConePosition s b T A
    let qr := mixedConeRadial s b T A
    let qt := mixedConeTime s b T A
    HasDerivAt q (qr r - qt r) r ∧
      DifferentiableAt ℝ qt r ∧
      HasDerivAt qr (-deriv qt r - 4 / r * qr r + 4 / r^2 * q r) r := by
  let K := momentumAnnulus s b ×ˢ Ioi (0 : ℝ)
  let U (p : Space3 × ℝ) := A p.1 * markedPhase T p.1 p.2
  let F (p : Space3 × ℝ) := U p * mixedRadial p.1 p.2
  let B (p : Space3 × ℝ) := U p * mixedRadialD p.1 p.2
  let L (p : Space3 × ℝ) := flightFrequency p.1
  let G (p : Space3 × ℝ) := U p * (L p * mixedRadial p.1 p.2)
  let D (p : Space3 × ℝ) := B p - G p
  let Dg (p : Space3 × ℝ) := L p * D p
  let E (p : Space3 × ℝ) := -4 / (p.2 : ℂ) * B p + 4 / (p.2 : ℂ)^2 * F p
  have hM := isCompact_momentumAnnulus s b
  have hPhase : Continuous (fun p : Space3 × ℝ => markedPhase T p.1 p.2) := by
    unfold markedPhase cis
    fun_prop
  have hL : Continuous L := by
    unfold L flightFrequency
    fun_prop
  have hU : ContinuousOn U K :=
    (hA.comp continuous_fst.continuousOn fun _ hp => hp.1).mul hPhase.continuousOn
  have hR : Continuous (fun p : Space3 × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hRne (p : Space3 × ℝ) (hp : p ∈ K) : (p.2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hp.2)
  have hF : ContinuousOn F K := hU.mul (continuousOn_mixedRadial.mono fun _ hp => hp.2)
  have hB : ContinuousOn B K := hU.mul (continuousOn_mixedRadialD.mono fun _ hp => hp.2)
  have hG : ContinuousOn G K :=
    hU.mul (hL.continuousOn.mul (continuousOn_mixedRadial.mono fun _ hp => hp.2))
  have hD : ContinuousOn D K := hB.sub hG
  have hDg : ContinuousOn Dg K := hL.continuousOn.mul hD
  have hE : ContinuousOn E K :=
    ((continuousOn_const.div hR.continuousOn hRne).mul hB).add
      ((continuousOn_const.div (hR.pow 2).continuousOn fun p hp => pow_ne_zero 2 (hRne p hp)).mul hF)
  have hFd (k : Space3) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun t => F (k,t)) (D (k,u)) u := by
    have h := ((markedPhase_hasDerivAt T k u).mul (mixedRadial_hasDeriv k hu)).const_mul (A k)
    convert h using 1
    · funext t
      simp only [F,U,Pi.mul_apply,mul_assoc]
    · dsimp [D,B,G,U,L]
      ring
  have hGd (k : Space3) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun t => G (k,t)) (Dg (k,u)) u := by
    convert (hFd k u hu).const_mul (flightFrequency k) using 1
    funext t
    dsimp [G,F,U,L]
    ring
  have hBGd (k : Space3) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun t => B (k,t) + G (k,t)) (E (k,u)) u := by
    have h := (((markedPhase_hasDerivAt T k u).mul
      (mixedRadialD_hasDeriv k hu)).const_mul (A k)).add (hGd k u hu)
    convert h using 1
    · funext t
      simp only [B,U,Pi.add_apply,Pi.mul_apply,mul_assoc]
    · dsimp [B,E,F,Dg,D,G,U,L,flightFrequency]
      ring_nf
      rw [Complex.I_sq]
      ring
  have hIF (P : Space3 × ℝ → ℂ) (hP : ContinuousOn P K) :
      IntegrableOn (fun k => P (k,r)) (momentumAnnulus s b) :=
    (hP.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hk => ⟨hk,hr⟩).integrableOn_compact hM
  have h1 := (annulus_integral_hasDerivAt hr hF hD (fun k _ u hu => hFd k u hu))
  have h2 := (annulus_integral_hasDerivAt hr hG hDg (fun k _ u hu => hGd k u hu))
  have h3 := (annulus_integral_hasDerivAt hr (hB.add hG) hE (fun k _ u hu => hBGd k u hu))
  have hqt := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h2
  change HasDerivAt (mixedConeTime s b T A) _ r at hqt
  refine ⟨?_, hqt.differentiableAt, ?_⟩
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h1
    apply h.congr_deriv
    change (∫ k in momentumAnnulus s b, B (k,r) - G (k,r)).re = _
    rw [integral_sub (hIF B hB) (hIF G hG), Complex.sub_re]
    simp only [mixedConeRadial,mixedConeTime,B,G,U,L,mul_assoc]
  · have h3' : HasDerivAt
        (fun u => mixedConeRadial s b T A u + mixedConeTime s b T A u)
        (∫ k in momentumAnnulus s b, E (k,r)).re r := by
      apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h3).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with u hu
      have hInt (P : Space3 × ℝ → ℂ) (hP : ContinuousOn P K) :
          IntegrableOn (fun k => P (k,u)) (momentumAnnulus s b) :=
        (hP.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hk => ⟨hk,hu⟩).integrableOn_compact hM
      change _ = (∫ k in momentumAnnulus s b, B (k,u) + G (k,u)).re
      rw [integral_add (hInt B hB) (hInt G hG), Complex.add_re]
      simp only [mixedConeRadial,mixedConeTime,B,G,U,L,mul_assoc]
    have h := h3'.sub hqt
    rw [← hqt.deriv] at h
    have hh : HasDerivAt (mixedConeRadial s b T A)
        ((∫ k in momentumAnnulus s b, E (k,r)).re - deriv (mixedConeTime s b T A) r) r := by
      apply h.congr_of_eventuallyEq
      exact Eventually.of_forall fun u => (add_sub_cancel_right (mixedConeRadial s b T A u)
        (mixedConeTime s b T A u)).symm
    apply hh.congr_deriv
    change (∫ k in momentumAnnulus s b, (-4 : ℂ) / (r : ℂ) * B (k,r) +
      4 / (r : ℂ)^2 * F (k,r)).re - deriv (mixedConeTime s b T A) r = _
    rw [integral_add ((hIF B hB).const_mul _) ((hIF F hF).const_mul _),
      integral_const_mul, integral_const_mul, Complex.add_re]
    rw [show (-4 : ℂ) / (r : ℂ) = ((-4 / r : ℝ) : ℂ) by norm_cast,
      show (4 : ℂ) / (r : ℂ)^2 = ((4 / r^2 : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp only [mixedConeRadial,mixedConePosition,B,F,U,mul_assoc]
    ring

end QG.Scalar.Laboratory
