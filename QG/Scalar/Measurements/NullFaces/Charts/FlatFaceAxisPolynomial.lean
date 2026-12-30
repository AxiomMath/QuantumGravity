import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisCoefficients

/-! The Cartesian value and first spatial jet of the quadratic covector. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply d4_mul d4_sum)
open private dadd from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def axisPolynomial (A : ℝ → ℝ) (B : Axis → ℝ → ℝ) (C : Axis → Axis → ℝ → ℝ)
    (p : Four) : ℝ :=
  A p.1 + (∑ i : Axis, B i p.1 * p.2 i) +
    1/2 * ∑ i : Axis, ∑ j : Axis, C i j p.1 * (p.2 i * p.2 j)

private theorem spatialCoord_d4 (i k : Axis) (p : Four) :
    d4 (fun q : Four => q.2 i) k.succ p = if i = k then 1 else 0 := by
  change d4 (coordinate i.succ) k.succ p = _
  rw [d4,(coordinate i.succ).fderiv]
  simp [coordinate_apply,at4,unit4,axis,PiLp.single_apply,eq_comm]

private theorem spatialCoord_smooth (i : Axis) {m : ℕ∞ω} :
    ContDiff ℝ m (fun q : Four => q.2 i) :=
  (coordinate i.succ).contDiff

private theorem axisPolynomial_smooth {I : Set ℝ} {m : ℕ}
    {A : ℝ → ℝ} {B : Axis → ℝ → ℝ} {C : Axis → Axis → ℝ → ℝ}
    (hA : ContDiffOn ℝ m A I) (hB : ∀ i, ContDiffOn ℝ m (B i) I)
    (hC : ∀ i j, ContDiffOn ℝ m (C i j) I) :
    ContDiffOn ℝ m (axisPolynomial A B C) (Prod.fst ⁻¹' I) := by
  exact ((hA.comp contDiffOn_fst (fun _ hp => hp)).add
      (ContDiffOn.sum fun i _ => ((hB i).comp contDiffOn_fst (fun _ hp => hp)).mul
        (spatialCoord_smooth i).contDiffOn)).add
    (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hC i j).comp contDiffOn_fst (fun _ hp => hp)).mul
        (((spatialCoord_smooth i).mul (spatialCoord_smooth j)).contDiffOn)))

private theorem axisConstant_d4 {p : Four} {f : ℝ → ℝ}
    (h : DifferentiableAt ℝ f p.1) (k : Axis) :
    d4 (fun q : Four => f q.1) k.succ p = 0 := by
  change (fderiv ℝ (f ∘ Prod.fst) p) (unit4 k.succ) = _
  rw [fderiv_comp p h differentiableAt_fst, fderiv_fst]
  simp [unit4]

private theorem axisPolynomial_spatial {p : Four}
    {A : ℝ → ℝ} {B : Axis → ℝ → ℝ} {C : Axis → Axis → ℝ → ℝ}
    (hA : DifferentiableAt ℝ A p.1) (hB : ∀ i, DifferentiableAt ℝ (B i) p.1)
    (hC : ∀ i j, DifferentiableAt ℝ (C i j) p.1)
    (hs : ∀ i j, C i j p.1 = C j i p.1) (k : Axis) :
    d4 (axisPolynomial A B C) k.succ p = B k p.1 + ∑ i : Axis, C k i p.1 * p.2 i := by
  let x (i : Axis) : Four → ℝ := fun q => q.2 i
  let l (i : Axis) : Four → ℝ := fun q => B i q.1*x i q
  let q (i j : Axis) : Four → ℝ := fun p => C i j p.1*(x i p*x j p)
  have hx (i : Axis) : DifferentiableAt ℝ (x i) p :=
    (spatialCoord_smooth i (m := 1)).contDiffAt.differentiableAt one_ne_zero
  have hBt (i : Axis) : DifferentiableAt ℝ (fun p : Four => B i p.1) p :=
    (hB i).comp p differentiableAt_fst
  have hCt (i j : Axis) : DifferentiableAt ℝ (fun p : Four => C i j p.1) p :=
    (hC i j).comp p differentiableAt_fst
  have hl (i : Axis) : DifferentiableAt ℝ (l i) p := (hBt i).mul (hx i)
  have hq (i j : Axis) : DifferentiableAt ℝ (q i j) p := (hCt i j).mul ((hx i).mul (hx j))
  have hL := DifferentiableAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Axis)) => hl i)
  have hRow (i : Axis) := DifferentiableAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset Axis)) => hq i j)
  have hQ := DifferentiableAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Axis)) => hRow i)
  have hl' (i : Axis) : d4 (l i) k.succ p = B i p.1*(if i = k then 1 else 0) := by
    rw [d4_mul (hBt i) (hx i),axisConstant_d4 (hB i),spatialCoord_d4]
    ring
  have hq' (i j : Axis) : d4 (q i j) k.succ p =
      C i j p.1 * ((if i = k then 1 else 0)*x j p + x i p*(if j = k then 1 else 0)) := by
    have hprod : DifferentiableAt ℝ (fun p => x i p*x j p) p := (hx i).mul (hx j)
    rw [d4_mul (hCt i j) hprod,axisConstant_d4 (hC i j),d4_mul (hx i) (hx j)]
    change (0*_) + C i j p.1*(d4 (fun p : Four => p.2 i) k.succ p*x j p+
      x i p*d4 (fun p : Four => p.2 j) k.succ p) = _
    rw [spatialCoord_d4,spatialCoord_d4]
    ring
  have hlSum : d4 (fun p => ∑ i, l i p) k.succ p = B k p.1 := by
    rw [d4_sum Finset.univ (fun i _ => hl i)]
    simp only [hl',mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hqSum : d4 (fun p => ∑ i, ∑ j, q i j p) k.succ p = 2 * ∑ i, C k i p.1*x i p := by
    rw [d4_sum Finset.univ (fun i _ => hRow i)]
    simp_rw [d4_sum Finset.univ (fun j _ => hq _ j),hq',mul_add,Finset.sum_add_distrib, mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Finset.sum_comm (f := fun i j => C i j p.1 * ((if i = k then 1 else 0)*x j p))]
    simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [hs _ k]
    ring
  change d4 (fun p => A p.1+(∑ i, l i p)+1/2*(∑ i, ∑ j, q i j p)) k.succ p = _
  have hAA : DifferentiableAt ℝ (fun p : Four => A p.1) p := hA.comp p differentiableAt_fst
  have hHalf : DifferentiableAt ℝ (fun p => (1:ℝ)/2 * (∑ i, ∑ j, q i j p)) p :=
    (differentiableAt_const _).mul hQ
  have hAL : DifferentiableAt ℝ (fun p => A p.1+(∑ i, l i p)) p := hAA.add hL
  rw [dadd hAL hHalf,dadd hAA hL,axisConstant_d4 hA,hlSum,
    d4_mul (differentiableAt_const ((1:ℝ)/2)) hQ,hqSum]
  rw [show d4 (fun _ : Four => (1:ℝ)/2) k.succ p = 0 by simp [d4]]
  simp [x]


/-- The lowered polynomial covector used for the observer normalization. -/
def flatFaceAxisCovector (H : ℝ → Tensor) (S : Axis → ℝ → Tensor) (i : Index) : Function4 :=
  axisPolynomial (flatFaceAxisA H S i) (flatFaceAxisB H S i) (flatFaceAxisC H S i)

/-- The polynomial at the observer axis has its prescribed zeroth and
spatial first jet. Off the axis the same derivative is affine in space. -/
theorem flatFaceAxisPolynomial_spatialJet {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {H : ℝ → Tensor} {S : Axis → ℝ → Tensor} {m : ℕ}
    (hH : ∀ i j, ContDiffOn ℝ (m+2 : ℕ) (fun t => H t i j) I)
    (hS : ∀ k i j, ContDiffOn ℝ (m+2 : ℕ) (fun t => S k t i j) I)
    (hsH : ∀ t ∈ I, (H t).IsSymm) (hsS : ∀ t ∈ I, ∀ k, (S k t).IsSymm)
    (i : Index) :
    let X := flatFaceAxisCovector H S i
    ContDiffOn ℝ (m+1 : ℕ) X (Prod.fst ⁻¹' I) ∧
      (∀ t, X (t,0) = flatFaceAxisA H S i t) ∧
      ∀ p, p.1 ∈ I → ∀ k : Axis,
        d4 X k.succ p = flatFaceAxisB H S i k p.1 +
          ∑ j : Axis, flatFaceAxisC H S i k j p.1*p.2 j := by
  intro X
  have hC := flatFaceAxisCoefficients_smooth (m := m+1) hI hc h0 hH hS i
  have hA := (hC 0 0).1
  have hB (j : Axis) := (hC j 0).2.1
  have hC' (j k : Axis) := (hC j k).2.2
  refine ⟨axisPolynomial_smooth hA hB hC',fun t => by simp [X,flatFaceAxisCovector,axisPolynomial],
    fun p hp k => ?_⟩
  have hn := hI.mem_nhds hp
  have hLe : 1 ≤ (↑(m+2) : ℕ∞ω) := by norm_cast; omega
  have hLe' : 1 ≤ (↑(m+1) : ℕ∞ω) := by norm_cast; omega
  exact axisPolynomial_spatial (((hA.contDiffAt hn).of_le hLe').differentiableAt one_ne_zero)
    (fun j => (((hB j).contDiffAt hn).of_le hLe').differentiableAt one_ne_zero)
    (fun j l => (((hC' j l).contDiffAt hn).of_le hLe').differentiableAt one_ne_zero)
    (fun j l => (flatFaceAxisCoefficients_cancel hI hc h0 hp
      (fun a b => (hH a b).of_le hLe) (fun a b d => (hS a b d).of_le hLe)
      hsH (hsS p.1 hp) 0 j l).2.2.2.2.2.2 i) k

/-- Time, mixed and spatial rows at the normalizing Cartesian axis. -/
theorem flatFaceAxisPolynomial_axisJet {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) (h0 : 0 ∈ I)
    {H : ℝ → Tensor} {S : Axis → ℝ → Tensor}
    (hH : ∀ i j, ContDiffOn ℝ 3 (fun t => H t i j) I)
    (hS : ∀ k i j, ContDiffOn ℝ 3 (fun t => S k t i j) I)
    (hsH : ∀ t ∈ I, (H t).IsSymm) (hsS : ∀ t ∈ I, ∀ k, (S k t).IsSymm)
    (i : Index) {t : ℝ} (ht : t ∈ I) :
    let X := flatFaceAxisCovector H S i
    d4 X 0 (t,0) = deriv (flatFaceAxisA H S i) t ∧
    ∀ k : Axis,
      d4 X k.succ (t,0) = flatFaceAxisB H S i k t ∧
      d4 (d4 X 0) k.succ (t,0) = deriv (flatFaceAxisB H S i k) t ∧
      ∀ j : Axis, d4 (d4 X j.succ) k.succ (t,0) = flatFaceAxisC H S i j k t := by
  intro X
  obtain ⟨hX,hVal,hSpatial⟩ := flatFaceAxisPolynomial_spatialJet (m := 1) hI hc h0 hH hS hsH hsS i
  let O := (Prod.fst : Four → ℝ) ⁻¹' I
  have hO : IsOpen O := hI.preimage continuous_fst
  have hOn : (t,0) ∈ O := ht
  have hX' := hX.contDiffAt (hO.mem_nhds hOn)
  have hD (j : Index) : DifferentiableAt ℝ (d4 X j) (t,0) :=
    ((hX'.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ (2 : ℕ∞ω))).clm_apply
      (contDiffAt_const (c := unit4 j))).differentiableAt one_ne_zero
  have hT := QG.Scalar.Geometry.ADM.d4_time (hX'.differentiableAt (by norm_num))
  change d4 X 0 (t,0) = deriv (fun s => X (s,0)) t at hT
  rw [show (fun s => X (s,0)) = flatFaceAxisA H S i from funext hVal] at hT
  refine ⟨hT,fun k => ⟨by simpa using hSpatial (t,0) ht k,?_,?_⟩⟩
  · rw [QG.Scalar.Geometry.ADM.d4_comm_at hX' 0 k.succ, QG.Scalar.Geometry.ADM.d4_time (hD k.succ)]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hI.mem_nhds ht] with s hs
    simpa using hSpatial (s,0) hs k
  · intro j
    have he : d4 X j.succ =ᶠ[𝓝 (t,(0 : Space3))] fun p =>
        flatFaceAxisB H S i j p.1 + ∑ l : Axis, flatFaceAxisC H S i j l p.1*p.2 l := by
      filter_upwards [hO.mem_nhds hOn] with p hp
      exact hSpatial p hp j
    change (fderiv ℝ (d4 X j.succ) (t,0)) (unit4 k.succ) = _
    rw [he.fderiv_eq]
    change d4 (fun p => flatFaceAxisB H S i j p.1 +
      ∑ l : Axis, flatFaceAxisC H S i j l p.1*p.2 l) k.succ (t,0) = _
    have h := flatFaceAxisCoefficients_smooth (m := 2) hI hc h0 hH hS i
    have hB : DifferentiableAt ℝ (flatFaceAxisB H S i j) t :=
      ((h j k).2.1.contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
    have hC (l : Axis) : DifferentiableAt ℝ (flatFaceAxisC H S i j l) t :=
      ((h j l).2.2.contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
    have hCt (l : Axis) : DifferentiableAt ℝ
        (fun p : Four => flatFaceAxisC H S i j l p.1) (t,0) := by
      change DifferentiableAt ℝ (flatFaceAxisC H S i j l ∘ Prod.fst) (t,(0 : Space3))
      exact (hC l).comp _ differentiableAt_fst
    have hu (l : Axis) : DifferentiableAt ℝ
        (fun p : Four => flatFaceAxisC H S i j l p.1*p.2 l) (t,0) :=
      (hCt l).mul
        ((spatialCoord_smooth l (m := 1)).contDiffAt.differentiableAt one_ne_zero)
    have hBt : DifferentiableAt ℝ (fun p : Four => flatFaceAxisB H S i j p.1) (t,0) :=
      hB.comp (t,0) differentiableAt_fst
    rw [dadd hBt (DifferentiableAt.fun_sum (fun l _ => hu l)),axisConstant_d4 hB,zero_add,
      d4_sum Finset.univ (fun l _ => hu l)]
    have hRow (l : Axis) :
        d4 (fun p : Four => flatFaceAxisC H S i j l p.1*p.2 l) k.succ (t,0) =
          flatFaceAxisC H S i j l t*(if l = k then 1 else 0) := by
      rw [d4_mul (hCt l) ((spatialCoord_smooth l (m := 1)).contDiffAt.differentiableAt one_ne_zero),
        axisConstant_d4 (hC l),spatialCoord_d4]
      ring
    simp only [hRow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end QG.Scalar.Laboratory
