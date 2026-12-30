import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadImpulse
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent
import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticTransport

/-! The exact fitted tangent of a pure quadratic Wick action. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint amplitudePoint_inner)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private riesz riesz_apply riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem quadratic_point_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    amplitudePoint (amplitude_add hf hg) = amplitudePoint hf + amplitudePoint hg :=
  Subtype.ext (ampLp_add hf hg)

private theorem quadratic_point_smul {f : Amp} (hf : Amplitude f) (s : ℝ) :
    amplitudePoint (amplitude_smul (s : ℂ) hf) = s • amplitudePoint hf :=
  Subtype.ext (ampLp_smul (s : ℂ) hf)

private theorem quadratic_point_ae {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : amplitudePoint hf = amplitudePoint hg) : f =ᵐ[volume] g := by
  have h' : ampLp f = ampLp g := congrArg Subtype.val h
  exact (frameRep_ampLp hf).symm.trans (h' ▸ frameRep_ampLp hg)

private def tangentConfiguration : realFrameSpace →L[ℝ] amplitudeSpace := by
  let C (u : realFrameSpace) := amplitudePoint (config_valid u)
  refine LinearMap.mkContinuous
    { toFun := C
      map_add' := fun u v => by
        rw [← quadratic_point_add]
        exact Subtype.ext (ampLp_congr (config_valid _) (amplitude_add (config_valid _) (config_valid _))
          (config_add u v))
      map_smul' := fun s u => by
        rw [← quadratic_point_smul]
        exact Subtype.ext (ampLp_congr (config_valid _) (amplitude_smul _ (config_valid _))
          (config_smul s u)) } 1 ?_
  intro u
  change ‖ampLp (configuration u)‖ ≤ 1*‖u‖
  have h := config_isometry.dist_eq u 0
  rw [ampLp_congr (config_valid 0) zero_amplitude config_zero,ampLp_zero,dist_zero_right,dist_zero_right] at h
  simpa only [one_mul] using h.le

private def tangentShiftValue (u : amplitudeSpace) : realFrameSpace := shift (point_repr u).choose

private theorem tangentShiftValue_point {f : Amp} (hf : Amplitude f) :
    tangentShiftValue (amplitudePoint hf) = shift f := by
  obtain ⟨hg,hgPoint⟩ := (point_repr (amplitudePoint hf)).choose_spec
  apply ext_inner_left ℝ
  intro u
  rw [tangentShiftValue,shift_inner u hg,shift_inner u hf,
    ← amplitudePoint_inner (config_valid u) hg,hgPoint,amplitudePoint_inner]

private theorem tangentShiftValue_bound (u : amplitudeSpace) :
    ‖tangentShiftValue u‖ ≤ 2*‖u‖ := by
  obtain ⟨f,hf,hu⟩ := point_repr u
  have hNorm : ‖amplitudePoint hf‖ = normAmp f := ampLp_norm hf
  rw [← hu,tangentShiftValue_point,hNorm]
  exact shift_bound hf

private def tangentShift : amplitudeSpace →L[ℝ] realFrameSpace := by
  let A : amplitudeSpace →ₗ[ℝ] realFrameSpace :=
    { toFun := tangentShiftValue
      map_add' := fun u v => by
        obtain ⟨f,hf,rfl⟩ := point_repr u
        obtain ⟨g,hg,rfl⟩ := point_repr v
        rw [← quadratic_point_add,tangentShiftValue_point,tangentShiftValue_point,tangentShiftValue_point,
          shift_add hf hg]
      map_smul' := fun s u => by
        obtain ⟨f,hf,rfl⟩ := point_repr u
        rw [← quadratic_point_smul,tangentShiftValue_point,tangentShiftValue_point,shift_smul s hf]
        rfl }
  exact A.mkContinuous 2 (fun u => tangentShiftValue_bound u)

private theorem tangentShift_configuration (u : realFrameSpace) :
    tangentShift (tangentConfiguration u) = 0 := by
  change tangentShiftValue (amplitudePoint (config_valid u)) = 0
  rw [tangentShiftValue_point,shift_config]

private theorem tangentRiesz_norm (p : WhiteLinear) :
    ‖(riesz p : realFrameSpace)‖ = ‖p‖ :=
  (InnerProductSpace.toDual ℝ realFrameSpace).symm.norm_map p

private def tangentRiesz : WhiteLinear →L[ℝ] realFrameSpace :=
  LinearMap.mkContinuous
    { toFun := riesz
      map_add' := map_add (InnerProductSpace.toDual ℝ realFrameSpace).symm
      map_smul' := fun s p => riesz_smul p s } 1
    (fun p => by
      change ‖(riesz p : realFrameSpace)‖ ≤ 1*‖p‖
      rw [tangentRiesz_norm,one_mul])

private def quadraticCorrection (P : WickForm) : amplitudeSpace →L[ℝ] amplitudeSpace :=
  tangentConfiguration.comp (tangentRiesz.comp (P.B.comp tangentShift))

private theorem quadraticCorrection_apply (P : WickForm) (u : amplitudeSpace) :
    quadraticCorrection P u = tangentConfiguration (riesz (P.B (tangentShift u))) := rfl

private theorem quadraticCorrection_nilpotent (P : WickForm) (u : amplitudeSpace) :
    quadraticCorrection P (quadraticCorrection P u) = 0 := by
  rw [quadraticCorrection_apply,quadraticCorrection_apply,tangentShift_configuration,map_zero]
  have hr : (riesz (0 : WhiteLinear) : realFrameSpace) = 0 :=
    map_zero (InnerProductSpace.toDual ℝ realFrameSpace).symm
  rw [hr,map_zero]

private def quadraticTangentMap (P : WickForm) (t : ℝ) : amplitudeSpace →L[ℝ] amplitudeSpace :=
  ContinuousLinearMap.id ℝ amplitudeSpace + (-2*t) • quadraticCorrection P

private theorem quadraticTangentMap_apply (P : WickForm) (t : ℝ) (u : amplitudeSpace) :
    quadraticTangentMap P t u = u + (-2*t) • quadraticCorrection P u := rfl

private theorem quadraticTangentMap_cancel (P : WickForm) (t : ℝ) (u : amplitudeSpace) :
    quadraticTangentMap P (-t) (quadraticTangentMap P t u) = u := by
  simp only [quadraticTangentMap_apply,map_add,map_smul,quadraticCorrection_nilpotent,smul_zero,add_zero]
  rw [add_assoc,← add_smul]
  simp

private def quadraticTangent (P : WickForm) (t : ℝ) : amplitudeSpace ≃L[ℝ] amplitudeSpace where
  toLinearEquiv :=
    { (quadraticTangentMap P t).toLinearMap with
      invFun := quadraticTangentMap P (-t)
      left_inv := quadraticTangentMap_cancel P t
      right_inv := fun u => by
        change quadraticTangentMap P t (quadraticTangentMap P (-t) u) = u
        simpa only [neg_neg] using quadraticTangentMap_cancel P (-t) u }
  continuous_toFun := (quadraticTangentMap P t).continuous
  continuous_invFun := (quadraticTangentMap P (-t)).continuous

private theorem quadraticTangent_point (P : WickForm) (hLin : P.L = 0)
    (t : ℝ) {f : Amp} (hf : Amplitude f) :
    quadraticTangent P t (amplitudePoint hf) =
      amplitudePoint (P.quadraticShearLabel_valid t hf) := by
  let d : realFrameSpace := riesz (P.B (shift f))
  have hLin' : (P.translated (shift f)).L = (2 : ℝ) • P.B (shift f) := by
    simp only [WickForm.translated,hLin,zero_add]
  have hDrift : (P.translated (shift f)).drift t = (-2*t) • d := by
    rw [WickForm.drift,hLin']
    change (-t) • riesz ((2 : ℝ) • (P.B (shift f) : WhiteLinear)) = _
    rw [riesz_smul,smul_smul]
    congr 1
    ring
  change quadraticTangentMap P t (amplitudePoint hf) = _
  rw [quadraticTangentMap_apply,quadraticCorrection_apply]
  change amplitudePoint hf + (-2*t) • tangentConfiguration (riesz (P.B (tangentShiftValue (amplitudePoint hf)))) = _
  rw [tangentShiftValue_point]
  have hLabel : P.quadraticShearLabel t f =ᵐ[volume] f + ((-2*t : ℝ) : ℂ) • configuration d := by
    rw [WickForm.quadraticShearLabel,hDrift]
    exact EventuallyEq.rfl.add (config_smul _ _)
  have hPoint : amplitudePoint (P.quadraticShearLabel_valid t hf) =
      amplitudePoint (amplitude_add hf (amplitude_smul ((-2*t : ℝ) : ℂ) (config_valid d))) :=
    Subtype.ext (ampLp_congr (P.quadraticShearLabel_valid t hf)
      (amplitude_add hf (amplitude_smul _ (config_valid d))) hLabel)
  rw [hPoint,quadratic_point_add hf (amplitude_smul _ (config_valid d)),
    quadratic_point_smul (config_valid d) (-2*t)]
  rfl

private theorem tangentConfiguration_pair (d : realFrameSpace) (u : amplitudeSpace) :
    2*(⟪tangentConfiguration d,u⟫_ℂ).im = ⟪d,tangentShift u⟫_ℝ := by
  obtain ⟨f,hf,rfl⟩ := point_repr u
  change 2*(⟪amplitudePoint (config_valid d),amplitudePoint hf⟫_ℂ).im =
    ⟪d,tangentShiftValue (amplitudePoint hf)⟫_ℝ
  rw [tangentShiftValue_point,amplitudePoint_inner,shift_inner d hf]

private theorem quadraticCorrection_pair (P : WickForm) (u v : amplitudeSpace) :
    2*(⟪quadraticCorrection P u,v⟫_ℂ).im = P.B (tangentShift u) (tangentShift v) := by
  rw [quadraticCorrection_apply,tangentConfiguration_pair,riesz_apply]

private def tangentPair (u v : amplitudeSpace) : ℝ := (⟪u,v⟫_ℂ).im

private theorem tangentPair_add_left (u v w : amplitudeSpace) :
    tangentPair (u+v) w = tangentPair u w + tangentPair v w :=
  (congrArg Complex.im (inner_add_left (𝕜 := ℂ) u v w)).trans (Complex.add_im _ _)

private theorem tangentPair_add_right (u v w : amplitudeSpace) :
    tangentPair u (v+w) = tangentPair u v + tangentPair u w :=
  (congrArg Complex.im (inner_add_right (𝕜 := ℂ) u v w)).trans (Complex.add_im _ _)

private theorem tangentPair_smul_left (s : ℝ) (u v : amplitudeSpace) :
    tangentPair (s • u) v = s*tangentPair u v := by
  refine (congrArg Complex.im (inner_smul_left (𝕜 := ℂ) u v (s : ℂ))).trans ?_
  change (conj (s : ℂ)*⟪u,v⟫_ℂ).im = s*(⟪u,v⟫_ℂ).im
  rw [Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

private theorem tangentPair_smul_right (s : ℝ) (u v : amplitudeSpace) :
    tangentPair u (s • v) = s*tangentPair u v := by
  refine (congrArg Complex.im (inner_smul_right (𝕜 := ℂ) u v (s : ℂ))).trans ?_
  simp [tangentPair,Complex.mul_im]

private theorem quadraticTangent_symplectic (P : WickForm) (t : ℝ) (u v : amplitudeSpace) :
    (⟪quadraticTangent P t u,quadraticTangent P t v⟫_ℂ).im = (⟪u,v⟫_ℂ).im := by
  have h₁ := quadraticCorrection_pair P u v
  have h₂ := quadraticCorrection_pair P v u
  rw [P.symm (tangentShift v) (tangentShift u)] at h₂
  have hCross : (⟪u,quadraticCorrection P v⟫_ℂ).im = -(⟪quadraticCorrection P u,v⟫_ℂ).im := by
    have hOpp : (⟪u,quadraticCorrection P v⟫_ℂ).im = -(⟪quadraticCorrection P v,u⟫_ℂ).im :=
      inner_im_symm (𝕜 := ℂ) u (quadraticCorrection P v)
    linarith only [h₁,h₂,hOpp]
  have hZero : (⟪quadraticCorrection P u,quadraticCorrection P v⟫_ℂ).im = 0 := by
    have h := quadraticCorrection_pair P u (quadraticCorrection P v)
    have hShift : tangentShift (quadraticCorrection P v) = 0 := by
      rw [quadraticCorrection_apply,tangentShift_configuration]
    rw [hShift,map_zero] at h
    linarith only [h]
  change tangentPair u (quadraticCorrection P v) = -tangentPair (quadraticCorrection P u) v at hCross
  change tangentPair (quadraticCorrection P u) (quadraticCorrection P v) = 0 at hZero
  change tangentPair (quadraticTangentMap P t u) (quadraticTangentMap P t v) = tangentPair u v
  simp only [quadraticTangentMap_apply,tangentPair_add_left,tangentPair_add_right,
    tangentPair_smul_left,tangentPair_smul_right,hCross,hZero]
  ring

private theorem quadraticCorrection_bound (P : WickForm) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u v : realFrameSpace, |P.B u v| ≤ K*‖u‖*‖v‖) (u : amplitudeSpace) :
    ‖quadraticCorrection P u‖ ≤ 2*K*‖u‖ := by
  obtain ⟨f,hf,rfl⟩ := point_repr u
  let a := shift f
  have hOp : ‖P.B a‖ ≤ K*‖a‖ := (P.B a).opNorm_le_bound (by positivity) fun v => by
    simpa only [Real.norm_eq_abs] using h a v
  have hShift : ‖a‖ ≤ 2*‖amplitudePoint hf‖ := by
    change ‖shift f‖ ≤ 2*‖ampLp f‖
    rw [ampLp_norm hf]
    exact shift_bound hf
  have hC (d : realFrameSpace) : ‖tangentConfiguration d‖ = ‖d‖ := by
    change ‖ampLp (configuration d)‖ = ‖d‖
    have h := config_isometry.dist_eq d 0
    rwa [ampLp_congr (config_valid 0) zero_amplitude config_zero,ampLp_zero,dist_zero_right,dist_zero_right] at h
  rw [quadraticCorrection_apply,hC]
  change ‖riesz (P.B (tangentShiftValue (amplitudePoint hf)))‖ ≤ _
  rw [tangentShiftValue_point]
  change ‖(InnerProductSpace.toDual ℝ realFrameSpace).symm (P.B a)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact hOp.trans ((mul_le_mul_of_nonneg_left hShift hK).trans_eq (by ring))

/-- A bounded quadratic family at vanishing times implements a fitted
tangent whose inverse tends strongly to the identity. -/
theorem fittedTangentAt_quadratic {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (P : ℕ → WickForm) (hLin : ∀ n, (P n).L = 0) (hScalar : ∀ n, (P n).r = 0)
    (hB : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ u v : realFrameSpace, |(P n).B u v| ≤ K*‖u‖*‖v‖)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {V : ℕ → Unitary H H}
    (hAction : ∀ᶠ n in atTop, ∃ θ : ℝ, ∀ v, cis θ • V n v = (P n).action S B (t n) v) :
    FittedTangentAt S V atTop := by
  obtain ⟨K,hK⟩ := hB
  let K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hCost : ∀ᶠ n in atTop, ∀ u : amplitudeSpace, ‖quadraticCorrection (P n) u‖ ≤ 2*K'*‖u‖ :=
    hK.mono fun n hn u => quadraticCorrection_bound (P n) hK'
      (fun u v => (hn u v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)) (norm_nonneg v))) u
  let T (n : ℕ) := quadraticTangent (P n) (t n)
  refine ⟨T,LinearIsometryEquiv.refl ℂ amplitudeSpace,1+4*K',fun n u v => quadraticTangent_symplectic (P n) (t n) u v,?_,?_,?_⟩
  · intro u
    change Tendsto (fun n => quadraticTangentMap (P n) (-(t n)) u) atTop (𝓝 u)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hRate : Tendsto (fun n => (4*K'*‖u‖)*|t n|) atTop (𝓝 0) := by
      simpa only [abs_zero,mul_zero] using ht.abs.const_mul (4*K'*‖u‖)
    filter_upwards [hCost,hRate.eventually_lt_const hε] with n hCost hRate
    rw [dist_eq_norm,quadraticTangentMap_apply,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul]
    simp only [abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ((mul_le_mul_of_nonneg_left (hCost u) (by positivity)).trans_eq (by ring)).trans_lt hRate
  · have ht₁ : ∀ᶠ n in atTop, |t n| ≤ 1 := by
      exact ht.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1)
    filter_upwards [hCost,ht₁] with n hCost ht₁
    change ‖quadraticTangentMap (P n) (-(t n))‖ ≤ 1+4*K'
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [quadraticTangentMap_apply]
    calc
      _ ≤ ‖u‖ + ‖(-2 * -(t n)) • quadraticCorrection (P n) u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 2*(2*K'*‖u‖) := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul]
        simp only [abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add le_rfl (mul_le_mul
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₁ (by norm_num : (0 : ℝ) ≤ 2))
          (hCost u) (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  · filter_upwards [hAction] with n ⟨θ,hθ⟩
    intro f g hf hg hPoint v
    change quadraticTangent (P n) (t n) (amplitudePoint hf) = amplitudePoint hg at hPoint
    rw [quadraticTangent_point (P n) (hLin n) (t n) hf] at hPoint
    have hg' := (P n).quadraticShearLabel_valid (t n) hf
    have hEq : g =ᵐ[volume] (P n).quadraticShearLabel (t n) f :=
      (quadratic_point_ae hg' hg hPoint).symm
    rw [S.displacement_congr hg hg' hEq]
    have h := (P n).quadratic_action_displacement S B (hLin n) (hScalar n) (t n) hf v
    rw [← hθ,← hθ,map_smul] at h
    have h' := congrArg (fun u : H.E => cis (-θ) • u) h
    simpa only [smul_smul,cis_neg_mul,one_smul] using h'.symm

/-- The exact moving impulse implements a fitted tangent under a uniform
bilinear bound on the comoving quadratic. -/
theorem broadImpulse_tangent {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {L b : ℕ → ℝ} (hsmall : SmallSignal L b)
    {a g : ℕ → Amp} (hPos : ∀ᶠ n in atTop, Amplitude (a n))
    (hg : ∀ᶠ n in atTop, g n = idealImpulseExit A (L n) (a n) (dilate (L n) ((L n*b n) • f)))
    (hK : ∃ K : ℝ, ∀ {l : ℝ} (hl : 0 < l) (u v : realFrameSpace),
      |(responseLargeKickQuadratic A hl f).B u v| ≤ K*‖u‖*‖v‖) :
    let U := fun n => A.W S B (dilate (L n) ((L n*b n) • f))
    let V := fun n => ((pulseLabFrame x S (L n) (a n)).trans (U n)).trans
      (pulseLabFrame x S (L n) (g n)).symm
    FittedTangentAt S V atTop := by
  classical
  intro U V
  let P (n : ℕ) := if hn : 0 < L n then responseLargeKickQuadratic A hn f
    else responseLargeKickQuadratic A (L := 1) zero_lt_one f
  have hLin (n : ℕ) : (P n).L = 0 := by
    unfold P
    split <;> simp [responseLargeKickQuadratic,WickForm.pullback,WickForm.quadraticPart]
  have hScalar (n : ℕ) : (P n).r = 0 := by
    unfold P
    split <;> rfl
  let t (n : ℕ) := (-1/c.hbar)*b n
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t,mul_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).const_mul (-1/c.hbar)
  obtain ⟨K,hK⟩ := hK
  have hl := hsmall.1.eventually_gt_atTop 0
  refine fittedTangentAt_quadratic S B P hLin hScalar ⟨K,?_⟩ ht ?_
  · filter_upwards [hl] with n hn
    simpa only [P,dite_eq_left hn] using hK hn
  · filter_upwards [hl,hPos,hg] with n hn ha hg
    refine ⟨idealImpulseAngle A (L n) (a n) (dilate (L n) ((L n*b n) • f)),fun v => ?_⟩
    dsimp only [V,U,t]
    rw [hg,show P n = responseLargeKickQuadratic A hn f by simp only [P,dite_eq_left hn]]
    exact broadImpulse_action A S B hF hn hf.1 ha (b n) v

end QG.Scalar.Dynamics.Radiation
