import QG.Scalar.Geometry.Dirichlet.ScalarCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Fields
open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

private theorem flight_frame_exp_functional {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] V) (L : V →L[ℝ] ℝ) (a : ℝ) (h : ∀ v, L (B v) = a * L v) (v : V) :
    L (NormedSpace.exp B v) = Real.exp a * L v := by
  have hPow (n : ℕ) : L ((B ^ n) v) = a ^ n * L v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' B, mul_apply_eq_comp, h, ih, pow_succ' a, mul_assoc]
  let eval := L.comp (ContinuousLinearMap.apply ℝ V v)
  have hSum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (a ^ n * L v))
      (L (NormedSpace.exp B v)) := by
    simpa only [eval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      map_smul, smul_apply, smul_eq_mul, hPow] using
      eval.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hReal : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (a ^ n * L v))
      (Real.exp a * L v) := by
    simpa only [smul_eq_mul, mul_assoc, Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_right (L v)
  exact hSum.unique hReal

local notation "S" => ScalarCompletion 2
local notation "V" => ℝ × S
local notation "Op" => V →L[ℝ] V

theorem flight_frame_scalar_log :
    ∃ r : ScalarCompletion 2 → ScalarCompletion 2, r 0 = 0 ∧ AnalyticAt ℝ r 0 ∧
      ∀ᶠ u in 𝓝 0, ∀ x, scalarValue x (r u) = Real.log (1 + scalarValue x u) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ S
  let snd := ContinuousLinearMap.snd ℝ ℝ S
  let put := ContinuousLinearMap.inr ℝ ℝ S
  let M : S →L[ℝ] S →L[ℝ] S := scalarMul
  let compose := ContinuousLinearMap.compL ℝ V S S
  let post : (S →L[ℝ] S) →L[ℝ] (V →L[ℝ] S) :=
    ContinuousLinearMap.flipₗᵢ ℝ (S →L[ℝ] S) (V →L[ℝ] S) (V →L[ℝ] S) compose snd
  let B : S →L[ℝ] V →L[ℝ] S :=
    ContinuousLinearMap.smulRightL ℝ V S fst + post.comp M
  let A : S →L[ℝ] Op := ((ContinuousLinearMap.compL ℝ V S V) put).comp B
  have hA (u : S) (z : V) : A u z = (0, z.1 • u + scalarMul u z.2) := rfl
  let e : V := (1, 0)
  let ev : Op →L[ℝ] S := snd.comp (ContinuousLinearMap.apply ℝ V e)
  let : IsTopologicalRing Op :=
    @NonUnitalSeminormedRing.toIsTopologicalRing Op
      ContinuousLinearMap.toSeminormedRing.toNonUnitalSeminormedRing
  let expOp : Op → Op := NormedSpace.exp
  let E (u : S) := ev (expOp (A u))
  have hE0 : E 0 = 0 := by
    dsimp only [E, expOp]
    rw [map_zero, NormedSpace.exp_zero]
    rfl
  have hAAnalytic : AnalyticAt ℝ A (0 : S) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := S) (F := Op) A 0
  have hExpAnalytic : AnalyticAt ℝ expOp (A 0) :=
    NormedSpace.exp_analytic (𝕂 := ℝ) (A 0)
  have hEvalAnalytic : AnalyticAt ℝ ev (expOp (A 0)) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Op) (F := S) ev _
  have hEAnalytic : AnalyticAt ℝ E (0 : S) :=
    hEvalAnalytic.comp (f := fun u : S => expOp (A u))
      (hExpAnalytic.comp hAAnalytic)
  have hExpDeriv : HasFDerivAt expOp (1 : Op →L[ℝ] Op) (A 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Op)
  have hDerivative : ev.comp ((1 : Op →L[ℝ] Op).comp A) = ContinuousLinearMap.id ℝ S := by
    apply ContinuousLinearMap.ext
    intro u
    change (A u e).2 = u
    rw [hA]
    simp [e]
  have hEDeriv : HasFDerivAt E (ContinuousLinearMap.id ℝ S) 0 := by
    rw [← hDerivative]
    have hAAt : HasFDerivAt A A (0 : S) := ContinuousLinearMap.hasFDerivAt A
    have hEvalAt : HasFDerivAt ev ev (expOp (A 0)) := ContinuousLinearMap.hasFDerivAt ev
    have hComp : HasFDerivAt (expOp ∘ ⇑A)
        ((1 : Op →L[ℝ] Op).comp A) 0 :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := S) (F := Op) (G := Op)
        (f := ⇑A) (f' := A) (g := expOp) (g' := (1 : Op →L[ℝ] Op))
        0 hExpDeriv hAAt
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := S) (F := Op) (G := S)
      (f := expOp ∘ ⇑A) (f' := (1 : Op →L[ℝ] Op).comp A) (g := ⇑ev) (g' := ev)
      0 hEvalAt hComp
  have hFirst (u : S) : (NormedSpace.exp (A u) e).1 = 1 := by
    have h := flight_frame_exp_functional (A u) fst 0 (fun z => by rw [hA]; simp [fst]) e
    rw [Real.exp_zero, one_mul] at h
    exact h
  let L (x : Space3) : V →L[ℝ] ℝ := fst + (scalarValue x).comp snd
  have hL (x : Space3) (z : V) : L x z = z.1 + scalarValue x z.2 := rfl
  have hEigen (u : S) (x : Space3) (z : V) : L x (A u z) = scalarValue x u * L x z := by
    rw [hA, hL, hL]
    change 0 + scalarValue x (z.1 • u + scalarMul u z.2) = _
    rw [zero_add, map_add, map_smul]
    change z.1 * scalarValue x u + scalarValue x (scalarMul u z.2) = _
    rw [show scalarValue x (scalarMul u z.2) = scalarValue x u * scalarValue x z.2
      from scalarMul_apply u z.2 x]
    ring
  have hEValue (u : S) (x : Space3) : 1 + scalarValue x (E u) = Real.exp (scalarValue x u) := by
    have h := flight_frame_exp_functional (A u) (L x) (scalarValue x u) (hEigen u x) e
    rw [hL, hL, hFirst] at h
    change 1 + scalarValue x (E u) = _ * (1 + scalarValue x 0) at h
    rwa [map_zero, add_zero, mul_one] at h
  let sum : S × S →L[ℝ] S := ContinuousLinearMap.fst ℝ S S + ContinuousLinearMap.snd ℝ S S
  let F (z : S × S) := sum z - E (sum z)
  have hF0 : F 0 = 0 := by simp [F, hE0]
  have hFAnalytic : AnalyticAt ℝ F 0 :=
    (sum.analyticAt 0).sub (hEAnalytic.comp_of_eq (sum.analyticAt 0) (map_zero sum))
  have hEAtSum : HasFDerivAt E (ContinuousLinearMap.id ℝ S) (sum 0) := by
    rw [map_zero]
    exact hEDeriv
  have hFDeriv : HasFDerivAt F (0 : S × S →L[ℝ] S) 0 := by
    have h := sum.hasFDerivAt.sub (hEAtSum.comp (0 : S × S) sum.hasFDerivAt)
    rw [ContinuousLinearMap.id_comp, sub_self] at h
    exact h
  obtain ⟨w, hw0, hwAnalytic, hFixed, _⟩ := analytic_fixed_point hFAnalytic hF0 hFDeriv
  let r (u : S) := u + w u
  refine ⟨r, by simp [r, hw0], analyticAt_id.add hwAnalytic, ?_⟩
  filter_upwards [hFixed] with u hu x
  have hEu : E (r u) = u := by
    change u + w u - E (u + w u) = w u at hu
    apply add_left_cancel (a := w u)
    exact (sub_eq_iff_eq_add.mp hu).symm.trans (add_comm u (w u))
  have hx := hEValue (r u) x
  rw [hEu] at hx
  rw [hx, Real.log_exp]

end QG.Scalar.Fields
