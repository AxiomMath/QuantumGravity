import QG.ScalarModel.NullFace
import QG.Scalar.Geometry.Spacetime.ADMDerivatives

/-! Symmetrizing the differentiated Killing equation and its constant metric case. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry.ADM (d4_smooth_at d4_comm_at)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply d4_sum d4_mul)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem seedKilling_d4_germ {f g : Function4} {p : Four}
    (h : f =ᶠ[𝓝 p] g) (i : Index) : d4 f i p = d4 g i p :=
  congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 i)) h.fderiv_eq

private theorem seedKilling_d4_add {f g : Function4} {p : Four} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (i : Index) :
    d4 (fun q => f q + g q) i p = d4 f i p + d4 g i p := by
  simp [d4, fderiv_fun_add hf hg]

private theorem seedKilling_component_smooth {n : WithTop ℕ∞} {X : Four → Four} {p : Four}
    (hX : ContDiffAt ℝ n X p) (i : Index) : ContDiffAt ℝ n (fun q => at4 (X q) i) p := by
  simpa only [Function.comp_def, coordinate_apply] using (coordinate i).contDiff.contDiffAt.comp p hX

private theorem seedKilling_second_symm {Y : Index → Function4} {F : Index → Index → Function4}
    {p : Four} (hY : ∀ i, ContDiffAt ℝ 2 (Y i) p)
    (hEq : ∀ i j, (fun q => d4 (Y i) j q + d4 (Y j) i q) =ᶠ[𝓝 p] F i j)
    (i j k : Index) :
    2 * d4 (d4 (Y i) j) k p = d4 (F i j) k p + d4 (F i k) j p - d4 (F j k) i p := by
  have hD (a b : Index) := (d4_smooth_at (hY a) b).differentiableAt_one
  have h (a b l : Index) :
      d4 (d4 (Y a) b) l p + d4 (d4 (Y b) a) l p = d4 (F a b) l p := by
    rw [← seedKilling_d4_add (hD a b) (hD b a), seedKilling_d4_germ (hEq a b)]
  linarith [h i j k, h i k j, h j k i, d4_comm_at (hY i) k j,
    d4_comm_at (hY j) i k, d4_comm_at (hY k) i j]

/-- On an open region with constant symmetric nonsingular metric, every Cartesian
second derivative of a smooth Killing field vanishes. -/
theorem station_killing_constant_second
    {U : Set Four} (hU : IsOpen U) {g : Metric4} {A : Tensor} {X : Four → Four}
    (hg : EqOn g (fun _ => A) U) (hA : A.IsSymm) (hd : A.det ≠ 0)
    (hx : ContDiffOn ℝ ∞ X U) (hl : ∀ p ∈ U, lie g X p = 0) :
    ∀ p ∈ U, ∀ i j k : Index, d4 (d4 (fun q => at4 (X q) i) j) k p = 0 := by
  let V (a : Index) (q : Four) := at4 (X q) a
  let Y (i : Index) (q : Four) := ∑ a, A i a * V a q
  have hV (p : Four) (hp : p ∈ U) (a : Index) : ContDiffAt ℝ 2 (V a) p :=
    seedKilling_component_smooth ((hx.contDiffAt (hU.mem_nhds hp)).of_le (by simp)) a
  have hY (p : Four) (hp : p ∈ U) (a : Index) : ContDiffAt ℝ 2 (Y a) p :=
    ContDiffAt.sum fun i _ => contDiffAt_const.mul (hV p hp i)
  have hD (p : Four) (hp : p ∈ U) (i j : Index) :
      d4 (Y i) j p = ∑ a, A i a * d4 (V a) j p := by
    unfold Y
    rw [d4_sum Finset.univ (f := fun a q => A i a * V a q) (fun a _ => (differentiableAt_const _).mul
      ((hV p hp a).differentiableAt (by norm_num)))]
    apply Finset.sum_congr rfl
    intro a _
    rw [d4_mul (differentiableAt_const _) ((hV p hp a).differentiableAt (by norm_num))]
    simp [d4]
  have hEq (p : Four) (hp : p ∈ U) (i j : Index) :
      d4 (Y i) j p + d4 (Y j) i p = 0 := by
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
    have hconst (a b k : Index) : d4 (fun q => g q a b) k p = 0 := by
      have hh : (fun q => g q a b) =ᶠ[𝓝 p] fun _ => A a b :=
        hNear.mono fun q hq => congrArg (fun G : Tensor => G a b) (hg hq)
      rw [seedKilling_d4_germ hh]
      simp [d4]
    have hlie := congrArg (fun G : Tensor => G i j) (hl p hp)
    simp only [lie, Matrix.of_apply, Matrix.zero_apply, hg hp, hconst, mul_zero, zero_add,
      Finset.sum_add_distrib] at hlie
    simp only [hD p hp, V]
    rw [add_comm]
    have hs (a : Index) : A a j = A j a := hA.apply j a
    simpa only [hs] using hlie
  intro p hp i j k
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  have hSecond (a : Index) : d4 (d4 (Y a) j) k p = 0 := by
    have he := seedKilling_second_symm (hY p hp) (F := fun _ _ _ => 0)
      (fun b l => hNear.mono fun q hq => hEq q hq b l) a j k
    have hz (b : Index) : d4 (fun _ : Four => (0:ℝ)) b p = 0 := by simp [d4]
    rw [hz,hz,hz,add_zero,sub_zero] at he
    linarith
  have hMat : A.mulVec (fun a => d4 (d4 (V a) j) k p) = 0 := by
    ext a
    have hsum : d4 (d4 (Y a) j) k p = ∑ b, A a b * d4 (d4 (V b) j) k p := by
      rw [seedKilling_d4_germ (hNear.mono fun q hq => hD q hq a j)]
      have hs (b : Index) := (d4_smooth_at (hV p hp b) j).differentiableAt_one
      rw [d4_sum Finset.univ (f := fun b q => A a b * d4 (V b) j q) (fun b _ => (differentiableAt_const _).mul (hs b))]
      apply Finset.sum_congr rfl
      intro b _
      rw [d4_mul (differentiableAt_const _) (hs b)]
      simp [d4]
    change (∑ b, A a b * d4 (d4 (V b) j) k p) = 0
    exact hsum.symm.trans (hSecond a)
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hMat) i

end QG.Scalar.Measurements.Stations
