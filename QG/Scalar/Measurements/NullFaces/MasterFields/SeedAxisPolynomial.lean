import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisPolynomial
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads

/-! Realize displacement values, gradients and Hessians by a Cartesian polynomial. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.ADM (d4_time d4_comm_at)
open QG.Scalar.Geometry.Gauge (d4_sum d4_mul)
open private axisPolynomial axisPolynomial_smooth axisPolynomial_spatial
  axisConstant_d4 spatialCoord_d4 spatialCoord_smooth from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisPolynomial
open private faceCartesianAssemble faceCartesianAssemble_components faceCartesian_d4_eventuallyEq
  from QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet
open private dadd from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem seedAxis_polynomial_jet
    {I : Set ℝ} (hI : IsOpen I) {A : ℝ → ℝ} {B : Index → ℝ → ℝ}
    {C : Index → Index → ℝ → ℝ}
    (hA : ∀ n : ℕ, ContDiffOn ℝ n A I)
    (hB : ∀ i (n : ℕ), ContDiffOn ℝ n (B i) I)
    (hC : ∀ k i (n : ℕ), ContDiffOn ℝ n (C k i) I)
    (hSym : ∀ t ∈ I, ∀ k i, C k i t = C i k t)
    (hAt : ∀ t ∈ I, HasDerivAt A (B 0 t) t)
    (hBt : ∀ t ∈ I, ∀ i, HasDerivAt (B i) (C 0 i t) t) :
    let F := axisPolynomial A (fun i => B i.succ) (fun i j => C i.succ j.succ)
    (∀ n : ℕ, ContDiffOn ℝ n F (Prod.fst ⁻¹' I)) ∧
    (∀ t ∈ I, F (t,0) = A t) ∧
    (∀ t ∈ I, ∀ i, d4 F i (t,0) = B i t) ∧
    (∀ t ∈ I, ∀ k i, d4 (d4 F i) k (t,0) = C k i t) := by
  intro F
  let S : Set Four := Prod.fst ⁻¹' I
  have hS : IsOpen S := hI.preimage continuous_fst
  have hF (n : ℕ) : ContDiffOn ℝ n F S :=
    axisPolynomial_smooth (hA n) (fun i => hB i.succ n) (fun i j => hC i.succ j.succ n)
  have hVal (t : ℝ) : F (t,0) = A t := by simp [F,axisPolynomial]
  have hSpatial (p : Four) (hp : p ∈ S) (i : Axis) :
      d4 F i.succ p = B i.succ p.1 + ∑ j : Axis, C i.succ j.succ p.1 * p.2 j :=
    axisPolynomial_spatial
      (((hA 1).contDiffAt (hI.mem_nhds hp)).differentiableAt one_ne_zero)
      (fun j => ((hB j.succ 1).contDiffAt (hI.mem_nhds hp)).differentiableAt one_ne_zero)
      (fun k j => ((hC k.succ j.succ 1).contDiffAt (hI.mem_nhds hp)).differentiableAt one_ne_zero)
      (fun a b => hSym p.1 hp a.succ b.succ) i
  have hFirst (t : ℝ) (ht : t ∈ I) (i : Index) : d4 F i (t,0) = B i t := by
    cases i using Fin.cases with
    | zero =>
      rw [d4_time (((hF 1).contDiffAt (hS.mem_nhds ht)).differentiableAt one_ne_zero)]
      simpa only [funext hVal] using (hAt t ht).deriv
    | succ i =>
      rw [hSpatial (t,0) ht]
      simp
  have hTime (t : ℝ) (ht : t ∈ I) (i : Index) :
      d4 (d4 F i) 0 (t,0) = C 0 i t := by
    have hD : DifferentiableAt ℝ (d4 F i) (t,0) :=
      ((((hF 2).contDiffAt (hS.mem_nhds ht)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have hNear : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds ht
    have hEq : (fun s : ℝ => d4 F i (s,0)) =ᶠ[𝓝 t] B i :=
      hNear.mono fun s hs => hFirst s hs i
    rw [d4_time hD,hEq.deriv_eq]
    exact (hBt t ht i).deriv
  refine ⟨hF,fun t _ => hVal t,hFirst,fun t ht k i => ?_⟩
  cases k using Fin.cases with
  | zero => exact hTime t ht i
  | succ k =>
    cases i using Fin.cases with
    | zero =>
      rw [d4_comm_at ((hF 2).contDiffAt (hS.mem_nhds ht)),hTime t ht]
      exact hSym t ht 0 k.succ
    | succ i =>
      let G (p : Four) := B i.succ p.1 + ∑ j : Axis, C i.succ j.succ p.1 * p.2 j
      have hNear : ∀ᶠ p in 𝓝 ((t,0) : Four), p ∈ S := hS.mem_nhds ht
      have hG : d4 F i.succ =ᶠ[𝓝 ((t,0) : Four)] G :=
        hNear.mono fun p hp => hSpatial p hp i
      rw [(faceCartesian_d4_eventuallyEq hG k.succ).eq_of_nhds]
      have hb : DifferentiableAt ℝ (B i.succ) t :=
        ((hB i.succ 1).contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero
      have hc (j : Axis) : DifferentiableAt ℝ (C i.succ j.succ) t :=
        ((hC i.succ j.succ 1).contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero
      have hx (j : Axis) : DifferentiableAt ℝ (fun p : Four => p.2 j) (t,0) :=
        (spatialCoord_smooth j (m := 1)).differentiable one_ne_zero _
      have hterm (j : Axis) : DifferentiableAt ℝ
          (fun p : Four => C i.succ j.succ p.1 * p.2 j) (t,0) :=
        ((hc j).comp (t,0) differentiableAt_fst).mul (hx j)
      have hBB : DifferentiableAt ℝ (fun p : Four => B i.succ p.1) (t,0) :=
        hb.comp (t,0) differentiableAt_fst
      have hSum : DifferentiableAt ℝ
          (fun p : Four => ∑ j : Axis, C i.succ j.succ p.1 * p.2 j) (t,0) :=
        DifferentiableAt.fun_sum fun j _ => hterm j
      change d4 (fun p : Four => B i.succ p.1 + ∑ j : Axis, C i.succ j.succ p.1 * p.2 j)
        k.succ (t,0) = _
      rw [dadd hBB hSum,
        axisConstant_d4 hb,d4_sum Finset.univ (fun j _ => hterm j),zero_add]
      have he (j : Axis) : d4 (fun p : Four => C i.succ j.succ p.1 * p.2 j) k.succ (t,0) =
          if j = k then C i.succ j.succ t else 0 := by
        have hCC : DifferentiableAt ℝ (fun p : Four => C i.succ j.succ p.1) (t,0) :=
          (hc j).comp (t,0) differentiableAt_fst
        rw [d4_mul hCC (hx j),axisConstant_d4 (hc j),
          spatialCoord_d4]
        simp only [zero_mul,zero_add,mul_ite,mul_one,mul_zero]
      simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hSym t ht i.succ k.succ]

/-- Make a single smooth Cartesian displacement from its compatible
first and second jets on the entire observer line. -/
theorem seedAxis_displacement_of_jets {I : Set ℝ} (hI : IsOpen I)
    {A : Index → ℝ → ℝ} {B : Index → Index → ℝ → ℝ} {C : Index → Index → Index → ℝ → ℝ}
    (hA : ∀ a (n : ℕ), ContDiffOn ℝ n (A a) I)
    (hB : ∀ i a (n : ℕ), ContDiffOn ℝ n (B i a) I)
    (hC : ∀ k i a (n : ℕ), ContDiffOn ℝ n (C k i a) I)
    (hSym : ∀ t ∈ I, ∀ k i a, C k i a t = C i k a t)
    (hAt : ∀ t ∈ I, ∀ a, HasDerivAt (A a) (B 0 a t) t)
    (hBt : ∀ t ∈ I, ∀ i a, HasDerivAt (B i a) (C 0 i a t) t) :
    ∃ X : Four → Four, (∀ n : ℕ, ContDiffOn ℝ n X (Prod.fst ⁻¹' I)) ∧
      ∀ t ∈ I, ∀ a, at4 (X (t,0)) a = A a t ∧
        (∀ i, d4 (fun p => at4 (X p) a) i (t,0) = B i a t) ∧
        ∀ k i, d4 (d4 (fun p => at4 (X p) a) i) k (t,0) = C k i a t := by
  let F (a : Index) := axisPolynomial (A a) (fun i => B i.succ a) (fun i j => C i.succ j.succ a)
  have hF (a : Index) := seedAxis_polynomial_jet hI (hA a) (fun i => hB i a) (fun k i => hC k i a)
    (fun t ht k i => hSym t ht k i a) (fun t ht => hAt t ht a) (fun t ht i => hBt t ht i a)
  refine ⟨faceCartesianAssemble F, fun n => ContDiffOn.sum fun a _ => ((hF a).1 n).smul contDiffOn_const,
    fun t ht a => ?_⟩
  have hEq := faceCartesianAssemble_components F a
  exact ⟨(congrFun hEq (t,0)).trans ((hF a).2.1 t ht),
    fun i => by rw [hEq]; exact (hF a).2.2.1 t ht i,
    fun k i => by rw [hEq]; exact (hF a).2.2.2 t ht k i⟩

end QG.Scalar.Laboratory
