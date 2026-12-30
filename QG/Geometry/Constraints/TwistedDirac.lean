import QG.Geometry.Constraints.Frame
import QG.Geometry.Constraints.FlatDirac
import QG.Geometry.Constraints.WithConstant
import Mathlib.Analysis.SpecificLimits.Normed

/-! A weighted perturbation of the flat Pauli operator, with a decaying
analytic correction to every constant spinor on one neighborhood. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry
open ScalarModel

private abbrev Domain := SobSpin 8 0
private abbrev Source := SobSpin 7 1
private abbrev Component := Sob 7 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem analytic_comp_clm {U V Z : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f : E → V →L[ℝ] Z} {g : E → U →L[ℝ] V}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (fun y => f y ∘L g y) 0 :=
  ((ContinuousLinearMap.compL ℝ U V Z).analyticAt_bilinear _).comp (hf.prod hg)

private def spinRows {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : SpinIndex → U →L[ℝ] Component) : U →L[ℝ] Source :=
  ∑ r, ContinuousLinearMap.single ℝ (fun _ : SpinIndex => Component) r ∘L L r

private theorem spinRows_apply {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : SpinIndex → U →L[ℝ] Component) (u : U) (r : SpinIndex) :
    spinRows L u r = L r u := by
  simp [spinRows, _root_.sum_apply, ContinuousLinearMap.single_apply, Pi.single_apply]

private theorem spinRows_analytic {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : E → SpinIndex → U →L[ℝ] Component}
    (h : ∀ r, AnalyticAt ℝ (fun y => L y r) 0) :
    AnalyticAt ℝ (fun y => spinRows (L y)) 0 :=
  Finset.analyticAt_fun_sum _ fun r _ => analytic_comp_clm analyticAt_const (h r)

private def lower : Sob 8 0 →L[ℝ] Sob 7 0 := forgetOrder 8 0 7 0

private def firstTerm (a : Sob 8 0) (i : Axis) (t : SpinIndex) : Domain →L[ℝ] Component :=
  sobMul 6 0 1 (lower a) ∘L (sobDeriv 7 0 i ∘L ContinuousLinearMap.proj t)

private def zeroTerm (b : Component) (t : SpinIndex) : Domain →L[ℝ] Component :=
  sobMul 6 1 0 b ∘L (lower ∘L ContinuousLinearMap.proj t)

private def constantTerm (b : Component) (t : SpinIndex) : Spinor →L[ℝ] Component :=
  (ContinuousLinearMap.proj t : Spinor →L[ℝ] ℝ).smulRight b

private def perturbation (a : Axis → SpinIndex → SpinIndex → Sob 8 0)
    (b : SpinIndex → SpinIndex → Component) : Domain →L[ℝ] Source :=
  spinRows fun r => (∑ i, ∑ t, firstTerm (a i r t) i t) + ∑ t, zeroTerm (b r t) t

private def forcing (b : SpinIndex → SpinIndex → Component) : Spinor →L[ℝ] Source :=
  spinRows fun r => ∑ t, constantTerm (b r t) t

private theorem perturbation_analytic
    {a : E → Axis → SpinIndex → SpinIndex → Sob 8 0} {b : E → SpinIndex → SpinIndex → Component}
    (ha : ∀ i r t, AnalyticAt ℝ (fun y => a y i r t) 0)
    (hb : ∀ r t, AnalyticAt ℝ (fun y => b y r t) 0) :
    AnalyticAt ℝ (fun y => perturbation (a y) (b y)) 0 := by
  apply spinRows_analytic
  intro r
  apply AnalyticAt.fun_add
  · refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun t _ => ?_
    let L : Sob 7 0 →L[ℝ] Component →L[ℝ] Component := sobMul 6 0 1
    have hL := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (F := Component →L[ℝ] Component)
      L (lower (a 0 i r t))
    have hLower : AnalyticAt ℝ (fun y => lower (a y i r t)) 0 :=
      (lower.analyticAt (a 0 i r t)).comp_of_eq (f := fun y : E => a y i r t) (ha i r t) rfl
    have hMul : AnalyticAt ℝ (fun y => L (lower (a y i r t))) 0 :=
      hL.comp_of_eq (f := fun y : E => lower (a y i r t)) hLower rfl
    exact analytic_comp_clm hMul analyticAt_const
  · refine Finset.analyticAt_fun_sum _ fun t _ => ?_
    let L : Component →L[ℝ] Sob 7 0 →L[ℝ] Component := sobMul 6 1 0
    have hL := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (F := Sob 7 0 →L[ℝ] Component) L (b 0 r t)
    have hMul : AnalyticAt ℝ (fun y => L (b y r t)) 0 :=
      hL.comp_of_eq (f := fun y : E => b y r t) (hb r t) rfl
    exact analytic_comp_clm hMul analyticAt_const

private theorem forcing_analytic {b : E → SpinIndex → SpinIndex → Component}
    (hb : ∀ r t, AnalyticAt ℝ (fun y => b y r t) 0) :
    AnalyticAt ℝ (fun y => forcing (b y)) 0 := by
  apply spinRows_analytic
  intro r
  refine Finset.analyticAt_fun_sum _ fun t _ => ?_
  let L := ContinuousLinearMap.smulRightL ℝ Spinor Component (ContinuousLinearMap.proj t)
  exact (ContinuousLinearMap.analyticAt (F := Spinor →L[ℝ] Component) L _).comp (hb r t)

private theorem solve_operators
    {Q : E → Domain →L[ℝ] Source} {F : E → Spinor →L[ℝ] Source}
    (hQ0 : Q 0 = 0) (hF0 : F 0 = 0) (hQ : AnalyticAt ℝ Q 0) (hF : AnalyticAt ℝ F 0) :
    ∃ W : E → Spinor →L[ℝ] Domain, W 0 = 0 ∧ AnalyticAt ℝ W 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ u, flatDirac 7 0 (W y u) + Q y (W y u) + F y u = 0 := by
  let _ : CompleteSpace (Domain →L[ℝ] Domain) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℝ)
  let D := diracEquiv 5
  let J : Source →L[ℝ] Domain := D.symm
  let M : E → Domain →L[ℝ] Domain := fun y => 1 + J ∘L Q y
  have hM0 : M 0 = 1 := by
    dsimp only [M]
    rw [hQ0, ContinuousLinearMap.comp_zero]
    exact add_zero (1 : Domain →L[ℝ] Domain)
  have hM : AnalyticAt ℝ M 0 := analyticAt_const.fun_add (analytic_comp_clm analyticAt_const hQ)
  have hUnit0 : IsUnit (M 0) := by rw [hM0]; exact isUnit_one
  have hInv : AnalyticAt ℝ Ring.inverse (M 0) :=
    analyticAt_inverse (𝕜 := ℝ) (A := Domain →L[ℝ] Domain) hUnit0.unit
  let W : E → Spinor →L[ℝ] Domain := fun y => -(Ring.inverse (M y) ∘L (J ∘L F y))
  have hW : AnalyticAt ℝ W 0 :=
    (analytic_comp_clm (hInv.comp hM) (analytic_comp_clm analyticAt_const hF)).neg
  refine ⟨W, ?_, hW, ?_⟩
  · dsimp only [W]
    rw [hF0, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    exact neg_zero (G := Spinor →L[ℝ] Domain)
  have hOpen : IsOpen {L : Domain →L[ℝ] Domain | IsUnit L} :=
    Units.isOpen (R := Domain →L[ℝ] Domain)
  have hN : {L : Domain →L[ℝ] Domain | IsUnit L} ∈ 𝓝 (M 0) := hOpen.mem_nhds hUnit0
  have hUnits : ∀ᶠ y in 𝓝 0, IsUnit (M y) := hM.continuousAt.tendsto hN
  filter_upwards [hUnits] with y hy u
  have hMul := Ring.mul_inverse_cancel (M y) hy
  have hMW : M y (W y u) = -(J (F y u)) := by
    have he := congrArg (fun L : Domain →L[ℝ] Domain => L (J (F y u))) hMul
    change M y (Ring.inverse (M y) (J (F y u))) = J (F y u) at he
    change M y (-(Ring.inverse (M y) (J (F y u)))) = _
    rw [map_neg, he]
  have h : W y u + J (Q y (W y u)) = -(J (F y u)) := hMW
  have hJ (f : Source) : D (J f) = f := D.apply_symm_apply f
  have he := congrArg (fun v => D v) h
  simp only [map_add, map_neg, hJ] at he
  exact eq_neg_iff_add_eq_zero.mp he

private theorem lower_eval (v : Sob 8 0) (x : Space3) :
    sobValue 6 0 (lower v) x = sobValue 7 0 v x :=
  congrFun (sobValue_forget (s := 7) (t := 6) (d := 0) (e := 0) (by decide) le_rfl v) x

private theorem spinD_constant_add (u : Spinor) (v : Domain) (i : Axis) (x : Space3) (t : SpinIndex) :
    spinD (fun p r => u r + sobValue 7 0 (v r) p) i x t = sobValue 6 1 (sobDeriv 7 0 i (v t)) x := by
  rw [spinD]
  change partialD (fun p => u t + sobValue 7 0 (v t) p) i x = _
  simp only [partialD, fderiv_const_add]
  exact congrFun (sobValue_deriv 6 0 i (v t)) x

/-- Small analytic perturbations of the flat Dirac operator admit analytic
weighted corrections that solve the equation for every constant spinor. -/
theorem twisted_dirac (A : E → Axis → Space3 → EndSpin) (B : E → Space3 → EndSpin)
    (hA : ∀ i r t, SobGerm 7 0 false (fun y x => A y i x r t))
    (hB : ∀ r t, SobGerm 6 1 false (fun y x => B y x r t)) :
    ∃ W : E → Spinor →L[ℝ] SobSpin 8 0, W 0 = 0 ∧ AnalyticAt ℝ W 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ (u : Spinor) (x : Space3),
        let ψ : SpinField := fun p r => u r + sobValue 7 0 (W y u r) p
        (∑ i, (pauli i + A y i x) *ᵥ spinD ψ i x) + B y x *ᵥ ψ x = 0 := by
  classical
  choose a ha0 ha haRep _ using hA
  choose b hb0 hb hbRep _ using hB
  let Q := fun y => perturbation (fun i r t => a i r t y) (fun r t => b r t y)
  let F := fun y => forcing (fun r t => b r t y)
  have hQ0 : Q 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    funext r
    simp only [Q, perturbation, spinRows_apply, firstTerm, zeroTerm,
      ha0, hb0, map_zero, _root_.zero_apply, ContinuousLinearMap.zero_comp, Finset.sum_const_zero, add_zero,
      Pi.zero_apply]
  have hF0 : F 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    funext r
    simp only [F, forcing, spinRows_apply, _root_.sum_apply, constantTerm, hb0,
      ContinuousLinearMap.smulRight_apply, smul_zero, Finset.sum_const_zero, _root_.zero_apply, Pi.zero_apply]
  obtain ⟨W, hW0, hW, he⟩ := solve_operators hQ0 hF0 (perturbation_analytic ha hb) (forcing_analytic hb)
  have hArep : ∀ᶠ y in 𝓝 0, ∀ i r t, ∀ x, A y i x r t = sobValue 7 0 (a i r t y) x := by
    simp only [eventually_all]
    exact fun i r t => (haRep i r t).mono fun _ h x => congrFun h x
  have hBrep : ∀ᶠ y in 𝓝 0, ∀ r t, ∀ x, B y x r t = sobValue 6 1 (b r t y) x := by
    simp only [eventually_all]
    exact fun r t => (hbRep r t).mono fun _ h x => congrFun h x
  refine ⟨W, hW0, hW, ?_⟩
  filter_upwards [he, hArep, hBrep] with y hy ha_y hb_y u x
  let v := W y u
  let ψ : SpinField := fun p r => u r + sobValue 7 0 (v r) p
  change (∑ i, (pauli i + A y i x) *ᵥ spinD ψ i x) + B y x *ᵥ ψ x = 0
  funext r
  have hx := congrArg (fun z : Source => sobEval 6 1 x (z r)) (hy u)
  change sobEval 6 1 x ((flatDirac 7 0 v + Q y v + F y u) r) = sobEval 6 1 x 0 at hx
  simp only [Pi.add_apply, map_add, map_zero, flatDirac_apply, Q, F, perturbation, forcing,
    spinRows_apply, _root_.add_apply, _root_.sum_apply, map_sum, map_smul, smul_eq_mul, firstTerm, zeroTerm, constantTerm,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply] at hx
  have hfirst (i : Axis) (t : SpinIndex) :
      sobEval 6 1 x (sobMul 6 0 1 (lower (a i r t y)) (sobDeriv 7 0 i (v t))) =
        A y i x r t * spinD ψ i x t := by
    exact (congrFun (sobValue_mul 6 0 1 _ _) x).trans (by rw [lower_eval, ← ha_y, spinD_constant_add])
  have hzero (t : SpinIndex) :
      sobEval 6 1 x (sobMul 6 1 0 (b r t y) (lower (v t))) =
        B y x r t * sobValue 7 0 (v t) x := by
    exact (congrFun (sobValue_mul 6 1 0 _ _) x).trans (by rw [lower_eval, ← hb_y])
  have hderiv (i : Axis) (t : SpinIndex) :
      sobEval 6 1 x (sobDeriv 7 0 i (v t)) = spinD ψ i x t :=
    (spinD_constant_add u v i x t).symm
  have hcoeff (t : SpinIndex) : sobEval 6 1 x (b r t y) = B y x r t := (hb_y r t x).symm
  simp only [hfirst, hzero, hderiv, hcoeff] at hx
  have hconst (t : SpinIndex) : u t * B y x r t = B y x r t * u t := mul_comm _ _
  have hval (t : SpinIndex) : ψ x t = u t + sobValue 7 0 (v t) x := rfl
  simp_rw [hconst] at hx
  simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct, Matrix.add_apply, Pi.zero_apply,
    hval, add_mul, mul_add, Finset.sum_add_distrib]
  calc
    _ = _ := by ac_rfl
    _ = 0 := hx

end QG.Geometry
