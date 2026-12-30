import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularPowers

/-! Uniform compact Schwartz estimates for every centered scalar
angular residual on the original scaled cube. -/

noncomputable section
open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev GrazingAngularParameters :=
  Space3 × Space3 × Space3 × ℝ × ℝ × ℝ

private abbrev Domain := GrazingAngularParameters × Space3

private def jointD (i : Axis) (F : Domain → ℂ) (p : Domain) : ℂ :=
  fderiv ℝ F p (0, axis i)

private theorem jointD_section {F : Domain → ℂ} (hF : Differentiable ℝ F)
    (p : GrazingAngularParameters) (x : Space3) (i : Axis) :
    jointD i F (p,x) = grazingD i (fun y => F (p,y)) x := by
  let L := ContinuousLinearMap.inr ℝ GrazingAngularParameters Space3
  have hMap : HasFDerivAt (fun y => (p, y)) L x := by
    simpa [L] using (L.hasFDerivAt (x := x)).const_add (p, 0)
  have hd := (hF (p, x)).hasFDerivAt.comp x hMap
  change HasFDerivAt (fun y => F (p,y)) ((fderiv ℝ F (p,x)).comp L) x at hd
  rw [grazingD, hd.fderiv]
  rfl

@[fun_prop] private theorem jointD_smooth {F : Domain → ℂ}
    (hF : ContDiff ℝ ∞ F) (i : Axis) : ContDiff ℝ ∞ (jointD i F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem jointD_zero_off {F : Domain → ℂ} {H : Set Space3} (hH : IsClosed H)
    (hF : ∀ p x, x ∉ H → F (p,x) = 0)
    (i : Axis) (p : GrazingAngularParameters) (x : Space3) (hx : x ∉ H) :
    jointD i F (p,x) = 0 := by
  have hE : F =ᶠ[𝓝 (p,x)] (fun _ => 0) :=
    Filter.mem_of_superset
      ((hH.isOpen_compl.preimage continuous_snd).mem_nhds hx)
      (fun y hy => hF y.1 y.2 hy)
  unfold jointD
  rw [hE.fderiv_eq]
  simp

private def jointPosition (p : Domain) : Space3 :=
  p.1.1 + (p.1.2.2.2.1 * p.1.2.2.2.2.1^4) • p.2

@[fun_prop] private theorem jointPosition_smooth : ContDiff ℝ ∞ jointPosition := by
  unfold jointPosition
  fun_prop

private def jointRotation (i : Axis) (F : Domain → ℂ) (p : Domain) : ℂ :=
  ∑ j : Axis, (Null.crossMatrix (jointPosition p) i j : ℂ) * jointD j F p

@[fun_prop] private theorem jointRotation_smooth {F : Domain → ℂ}
    (hF : ContDiff ℝ ∞ F) (i : Axis) : ContDiff ℝ ∞ (jointRotation i F) :=
  ContDiff.sum fun j _ => ((grazingCrossCoefficient_smooth i j).comp jointPosition_smooth).mul
    (jointD_smooth hF j)

private theorem jointRotation_zero_off {F : Domain → ℂ} {H : Set Space3} (hH : IsClosed H)
    (hF : ∀ p x, x ∉ H → F (p,x) = 0)
    (i : Axis) (p : GrazingAngularParameters) (x : Space3) (hx : x ∉ H) :
    jointRotation i F (p,x) = 0 := by
  simp [jointRotation, jointD_zero_off hH hF _ _ _ hx]

private theorem jointRotation_section {F : Domain → ℂ} (hF : ContDiff ℝ ∞ F)
    (p : GrazingAngularParameters) (x : Space3) (i : Axis) :
    jointRotation i F (p,x) =
      grazingAngularChartOperator p.1 (p.2.2.2.1 * p.2.2.2.2.1^4) i
        (fun y => F (p,y)) x := by
  simp only [jointRotation, jointPosition, grazingAngularChartOperator,
    jointD_section (hF.differentiable (by simp))]

private def jointAngularVariation (i : Axis) (p : Domain) : ℂ :=
  ((p.1.2.2.2.1 * grazingCross p.2 p.1.2.2.1 i : ℝ) : ℂ)

@[fun_prop] private theorem jointAngularVariation_smooth (i : Axis) :
    ContDiff ℝ ∞ (jointAngularVariation i) := by
  unfold jointAngularVariation
  simp only [Complex.ofReal_mul, grazingCross_apply, Complex.ofReal_sum]
  have hδ : ContDiff ℝ ∞ (fun p : Domain => (p.1.2.2.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have hq (j : Axis) : ContDiff ℝ ∞ (fun p : Domain => (p.1.2.2.1 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (show ContDiff ℝ ∞ (fun p : Domain => p.1.2.2.1) by fun_prop))
  exact hδ.mul (ContDiff.sum fun j _ =>
    ((grazingCrossCoefficient_smooth i j).comp contDiff_snd).mul (hq j))

private def jointAngularPhase (i : Axis) (p : Domain) : ℂ :=
  Complex.I * ((p.1.2.1 i : ℂ) + (p.1.2.2.2.2.1 : ℂ)^2 * jointAngularVariation i p)

@[fun_prop] private theorem jointAngularPhase_smooth (i : Axis) :
    ContDiff ℝ ∞ (jointAngularPhase i) := by
  have hε : ContDiff ℝ ∞ (fun p : Domain => (p.1.2.2.2.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have hv : ContDiff ℝ ∞ (fun p : Domain => (p.1.2.1 i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (show ContDiff ℝ ∞ (fun p : Domain => p.1.2.1) by fun_prop))
  exact contDiff_const.mul (hv.add ((hε.pow 2).mul (jointAngularVariation_smooth i)))

private def jointAngularResidual (F : Domain → ℂ) (p : Domain) : ℂ :=
  let v := p.1.2.1
  let ε := (p.1.2.2.2.2.1 : ℂ)
  let t := (p.1.2.2.2.2.2 : ℂ)
  ∑ i : Axis, ((2 * (v i : ℂ) * jointAngularVariation i p + ε^2 * (jointAngularVariation i p)^2) * F p -
    ε * t * (jointAngularPhase i p * jointRotation i F p +
      jointRotation i (fun y => jointAngularPhase i y * F y) p) -
    ε^4 * t^2 * jointRotation i (jointRotation i F) p)

private theorem jointAngularResidual_smooth {F : Domain → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (jointAngularResidual F) := by
  unfold jointAngularResidual
  apply ContDiff.sum
  intro i _
  have hvi : ContDiff ℝ ∞ (fun p : Domain => (p.1.2.1 i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (show ContDiff ℝ ∞ (fun p : Domain => p.1.2.1) by fun_prop))
  have hε : ContDiff ℝ ∞ (fun p : Domain => (p.1.2.2.2.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have ht : ContDiff ℝ ∞ (fun p : Domain => (p.1.2.2.2.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have hPhase := jointAngularPhase_smooth i
  have hVar := jointAngularVariation_smooth i
  have hRot := jointRotation_smooth hF i
  have hRotPhase := jointRotation_smooth (hPhase.mul hF) i
  have hRotRot := jointRotation_smooth hRot i
  exact ((((contDiff_const.mul hvi).mul hVar).add ((hε.pow 2).mul (hVar.pow 2))).mul hF).sub
    ((hε.mul ht).mul ((hPhase.mul hRot).add hRotPhase)) |>.sub
    (((hε.pow 4).mul (ht.pow 2)).mul hRotRot)

private theorem jointAngularResidual_zero_off {F : Domain → ℂ} {H : Set Space3}
    (hH : IsClosed H) (hF : ∀ p x, x ∉ H → F (p,x) = 0)
    (p : GrazingAngularParameters) (x : Space3) (hx : x ∉ H) :
    jointAngularResidual F (p,x) = 0 := by
  unfold jointAngularResidual
  have hPhase (i : Axis) (p : GrazingAngularParameters) (x : Space3) (hx : x ∉ H) :
      jointAngularPhase i (p,x) * F (p,x) = 0 := by rw [hF p x hx, mul_zero]
  have hRotPhase (i : Axis) :
      jointRotation i (fun y => jointAngularPhase i y * F y) (p,x) = 0 :=
    jointRotation_zero_off hH (F := fun y => jointAngularPhase i y * F y) (hPhase i) i p x hx
  simp [hF p x hx, jointRotation_zero_off hH hF _ _ _ hx, hRotPhase,
    jointRotation_zero_off hH (fun p x hx => jointRotation_zero_off hH hF _ p x hx) _ _ _ hx]


private theorem jointAngularResidual_section {F : Domain → ℂ} (hF : ContDiff ℝ ∞ F)
    (p : GrazingAngularParameters) (x : Space3) :
    jointAngularResidual F (p,x) =
      grazingAngularScaledResidual p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
        (fun y => F (p,y)) x := by
  unfold jointAngularResidual grazingAngularScaledResidual
  apply Finset.sum_congr rfl
  intro i _
  rw [jointRotation_section (F := fun y => jointAngularPhase i y * F y)
    ((jointAngularPhase_smooth i).mul hF)]
  simp only [jointRotation_section hF, jointRotation_section (jointRotation_smooth hF i),
    jointAngularPhase,
    jointAngularVariation, grazingAngularScaledPhase, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- Uniform Schwartz seminorms for the residual after any fixed number
of centered angular steps. The compact parameter set is for the
rescaled chart variables, and may meet zero resolution scale. -/
theorem grazingAngularScaledResidual_iterate_envelopes
    (b : 𝓢(Space3, ℂ)) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    {A : Set GrazingAngularParameters} (hA : IsCompact A) (m : ℕ) :
    ∃ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) ∧ ∀ p ∈ A,
      ∃ e : 𝓢(Space3, ℂ), (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i e ≤ S i) ∧
        ∀ y, e y = (grazingAngularScaledResidual p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          p.2.2.2.2.2)^[m] b y := by
  let base : Domain → ℂ := fun p => b p.2
  let G := jointAngularResidual
  have hSmooth (k : ℕ) : ContDiff ℝ ∞ (G^[k] base) := by
    induction k with
    | zero => exact (b.smooth ⊤).comp contDiff_snd
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact jointAngularResidual_smooth ih
  have hZero (k : ℕ) (p : GrazingAngularParameters) (x : Space3) (hx : x ∉ H) :
      G^[k] base (p,x) = 0 := by
    induction k generalizing p x with
    | zero => exact hb x hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact jointAngularResidual_zero_off hH.isClosed ih p x hx
  have sectionIter (k : ℕ) (p : GrazingAngularParameters) (x : Space3) :
      G^[k] base (p,x) = (grazingAngularScaledResidual p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2)^[k] b x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change jointAngularResidual (G^[k] base) (p,x) = _
      rw [jointAngularResidual_section (hSmooth k), funext ih, Function.iterate_succ_apply']
  obtain ⟨S, hS, bound⟩ := grazingCompactEnvelope_uniform (hSmooth m) hA hH (hZero m)
  exact ⟨S, hS, fun p hp => ⟨grazingCompactEnvelope (hSmooth m) hH (hZero m) p,
    bound p hp, sectionIter m p⟩⟩

end QG.Scalar.Laboratory.NativePilotAdmission
