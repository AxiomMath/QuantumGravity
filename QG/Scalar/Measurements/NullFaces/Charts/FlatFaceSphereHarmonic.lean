import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

/-! Ambient polynomial representatives of the even harmonic screen. -/

noncomputable section

open Matrix MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private coordinate_partial coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private flatFaceSpherePartial_mul from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatFaceSpherePartial_add {f g : Function3} {n : Space3}
    (hf : DifferentiableAt ℝ f n) (hg : DifferentiableAt ℝ g n) (i : Axis) :
    flatFaceSpherePartial (fun x => f x + g x) i n =
      flatFaceSpherePartial f i n + flatFaceSpherePartial g i n := by
  have he (j : Axis) : partialD (fun x => f x + g x) j n = partialD f j n + partialD g j n := by
    unfold partialD
    rw [fderiv_fun_add hf hg, _root_.add_apply]
  simp only [flatFaceSpherePartial,he,mul_add,Finset.sum_add_distrib]
  ring

private theorem flatFaceSpherePartial_scale (a : ℝ) (f : Function3) (i : Axis) (n : Space3) :
    flatFaceSpherePartial (fun x => a * f x) i n = a * flatFaceSpherePartial f i n := by
  simp only [flatFaceSpherePartial,partialD_scale]
  simp_rw [show ∀ j : Axis, n j * (a * partialD f j n) = a * (n j * partialD f j n) from
    fun j => by ring, ← Finset.mul_sum]
  ring

private theorem flatFaceSpherePartial_coordinate (i j : Axis) (n : Space3) :
    flatFaceSpherePartial (fun x => x j) i n = kr j i - n i * n j := by
  simp only [flatFaceSpherePartial,coordinate_partial,kr,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem flatFaceSpherePartial_normal (f : Function3) {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i * flatFaceSpherePartial f i n) = 0 := by
  have hN : (∑ i : Axis, n i ^ 2) = 1 := by rw [← EuclideanSpace.real_norm_sq_eq,hn,one_pow]
  simp_rw [flatFaceSpherePartial,mul_sub,Finset.sum_sub_distrib,
    show ∀ i : Axis, n i * (n i * ∑ j : Axis, n j * partialD f j n) =
      n i ^ 2 * ∑ j : Axis, n j * partialD f j n from fun i => by ring,
    ← Finset.sum_mul,hN,one_mul,sub_self]

private theorem flatFaceSpherePartial_coordTrace {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, flatFaceSpherePartial (fun x => x i) i n) = 2 := by
  have hN : (∑ i : Axis, n i * n i) = 1 := by
    simp only [← pow_two,← EuclideanSpace.real_norm_sq_eq,hn,one_pow]
  simp only [flatFaceSpherePartial_coordinate,kr,ite_true,Finset.sum_sub_distrib,hN,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

private theorem flatFaceSpherePartial_radial (f : Function3) (i : Axis) (n : Space3) {a : ℝ}
    (h : (∑ j : Axis, n j * partialD f j n) = a) :
    flatFaceSpherePartial f i n = partialD f i n - n i * a := by
  rw [flatFaceSpherePartial,h]

private theorem flatFace_harmonic_jets {f : Function3} {d : ℕ}
    (hf : ContDiff ℝ 3 f) (hh : ∀ (s : ℝ) x, f (s • x) = s^(d+2)*f x)
    (hz : grad2 f = 0) (n : Space3) :
    let l : ℝ := (d : ℝ)+2
    let g (i : Axis) := partialD f i
    let A (i j : Axis) := partialD (g i) j
    (∑ i, n i * g i n) = l*f n ∧
    (∀ j, (∑ i, n i * A j i n) = (l-1)*g j n) ∧
    (∀ i j, (∑ k, n k * partialD (A i j) k n) = (l-2)*A i j n) ∧
    (∑ i, partialD (g i) i n) = 0 ∧
    ∀ j, (∑ i, partialD (A i j) i n) = 0 := by
  intro l g A
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by decide)
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by decide)
  have hg (i : Axis) : ContDiff ℝ 2 (g i) := partialD_smooth hf i
  have hA (i j : Axis) : ContDiff ℝ 1 (A i j) := partialD_smooth (hg i) j
  have hgh (i : Axis) (s : ℝ) (x : Space3) : g i (s • x) = s^(d+1)*g i x :=
    partialD_homogeneous (l := d+1) hf₁ hh i s x
  have hAh (i j : Axis) (s : ℝ) (x : Space3) : A i j (s • x) = s^d*A i j x :=
    partialD_homogeneous ((hg i).of_le (by decide)) (hgh i) j s x
  refine ⟨?_,fun j => ?_,fun i j => ?_,congrFun hz n,fun j => ?_⟩
  · simpa only [g,l,Nat.cast_add,Nat.cast_ofNat] using
      congrFun (euler_homogeneous (hf₁.differentiable one_ne_zero) hh) n
  · have he := congrFun (euler_homogeneous ((hg j).differentiable two_ne_zero) (hgh j)) n
    change (∑ i, n i * partialD (g j) i n) = ((↑(d+1) : ℝ) * g j n) at he
    rw [he]
    push_cast
    dsimp only [l]
    ring
  · have he := congrFun (euler_homogeneous ((hA i j).differentiable one_ne_zero) (hAh i j)) n
    change (∑ k, n k * partialD (A i j) k n) = (d : ℝ)*A i j n at he
    rw [he]
    dsimp only [l]
    ring
  · rw [show (∑ i, partialD (A i j) i n) = grad2 (g j) n from ?_,
      partialD_harmonic hf hz j,Pi.zero_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [show A i j = partialD (g j) i from partialD_comm hf₂ i j]

private def flatFaceHessPoly (f : Function3) (l : ℝ) (n : Space3) : Mat3 :=
  Matrix.of fun i j =>
    partialD (partialD f i) j n - (l-1) * (n i * partialD f j n + n j * partialD f i n) +
    l*(l-1)/2 * (f n * (kr i j + n i*n j))

private theorem flatFaceHessPoly_eq {f : Function3} {d : ℕ}
    (hf : ContDiff ℝ 3 f) (hh : ∀ (s : ℝ) x, f (s • x) = s^(d+2)*f x)
    (hz : grad2 f = 0) {n : Space3} (hn : ‖n‖ = 1) :
    flatFaceHessPoly f ((d : ℝ)+2) n = sphereHess f n := by
  let l : ℝ := (d : ℝ)+2
  let v : Axis → ℝ := fun i => n i
  let g : Axis → ℝ := fun i => partialD f i n
  let A := cartesianHessian f n
  let N := vecMulVec v v
  obtain ⟨hE,hR,_,_,_⟩ := flatFace_harmonic_jets hf hh hz n
  have hvA : A *ᵥ v = (l-1) • g := by
    funext j
    simpa only [A,cartesianHessian,Matrix.mulVec,Matrix.of_apply,dotProduct,v,Pi.smul_apply,
      smul_eq_mul,mul_comm] using hR j
  have hAv : v ᵥ* A = (l-1) • g := by
    rw [← Matrix.mulVec_transpose,cartesianHessian_symm (hf.of_le (by decide)),hvA]
  have hvg : v ⬝ᵥ g = l*f n := hE
  have hNAN : N*A*N = (l*(l-1)*f n) • N := by
    rw [show N*A = vecMulVec v (v ᵥ* A) from vecMulVec_mul _ _ _,hAv,vecMulVec_mul_vecMulVec]
    rw [smul_dotProduct,dotProduct_comm g v,hvg,vecMulVec_smul]
    congr 1
    ring
  have htrace : (Project n*A).trace = -(l*(l-1)*f n) := by
    rw [project_as_rank_one n hn,sub_mul,one_mul,trace_sub,cartesianHessian_trace hz,
      show N*A = vecMulVec v (v ᵥ* A) from vecMulVec_mul _ _ _,hAv,
      trace_vecMulVec,dotProduct_smul,hvg]
    ring
  change flatFaceHessPoly f l n = TTproject n A
  rw [TTproject,htrace,project_as_rank_one n hn]
  change _ = (1-N)*A*(1-N)-(-(l*(l-1)*f n)/2) • (1-N)
  have hExp : (1-N)*A*(1-N) = A-N*A-A*N+N*A*N := by
    simp only [sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [hExp,hNAN]
  simp only [smul_sub,
    show N*A = vecMulVec v ((l-1) • g) from (vecMulVec_mul _ _ _).trans (congrArg _ hAv),
    show A*N = vecMulVec ((l-1) • g) v from (mul_vecMulVec _ _ _).trans (congrArg (vecMulVec · v) hvA)]
  ext i j
  simp only [flatFaceHessPoly,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,Pi.smul_apply,Matrix.one_apply,N,v,g,A,cartesianHessian,kr]
  ring

private theorem flatFaceHessPoly_entries_smooth {f : Function3} (hf : ContDiff ℝ 3 f)
    (l : ℝ) (i j : Axis) : ContDiff ℝ 1 (fun n => flatFaceHessPoly f l n i j) := by
  have hG (i : Axis) : ContDiff ℝ 2 (partialD f i) := partialD_smooth hf i
  have hH : ContDiff ℝ 1 (partialD (partialD f i) j) := partialD_smooth (hG i) j
  have hB : ContDiff ℝ 1 (fun n : Space3 => n i * partialD f j n + n j * partialD f i n) :=
    ((coordinate_smooth i 1).mul ((hG j).of_le (by decide))).add
      ((coordinate_smooth j 1).mul ((hG i).of_le (by decide)))
  have hC : ContDiff ℝ 1 (fun n : Space3 => f n * (kr i j + n i*n j)) :=
    (hf.of_le (by decide)).mul (contDiff_const.add ((coordinate_smooth i 1).mul (coordinate_smooth j 1)))
  exact (hH.sub (contDiff_const.mul hB)).add (contDiff_const.mul hC)

private theorem flatFaceSpherePartial_kr_prod {f : Function3} {n : Space3} (i j : Axis) :
    flatFaceSpherePartial (fun x => f x * kr i j) i n = kr i j * flatFaceSpherePartial f i n := by
  rw [show (fun x => f x * kr i j) = (fun x => kr i j * f x) by funext x; ring,
    flatFaceSpherePartial_scale]

private theorem flatFaceHessPoly_partialSum {f : Function3} {d : ℕ}
    (hf : ContDiff ℝ 3 f) (hh : ∀ (s : ℝ) x, f (s • x) = s^(d+2)*f x)
    (hz : grad2 f = 0) {n : Space3} (hn : ‖n‖ = 1) (j : Axis) :
    let l : ℝ := (d : ℝ)+2
    (∑ i : Axis, flatFaceSpherePartial (fun x => flatFaceHessPoly f l x i j) i n) =
      -((l*(l+1)-2)/2) * flatFaceSpherePartial f j n := by
  intro l
  let X (i : Axis) (x : Space3) := x i
  let g (i : Axis) := partialD f i
  let A (i : Axis) := partialD (g i) j
  obtain ⟨hE,hR,hR₂,hTrace,hAdiv⟩ := flatFace_harmonic_jets hf hh hz n
  have hE' : (∑ i, n i * g i n) = l*f n := hE
  have hR' (j : Axis) : (∑ i, n i * partialD (g j) i n) = (l-1)*g j n := hR j
  have hTraceX : (∑ i, flatFaceSpherePartial (X i) i n) = 2 := flatFaceSpherePartial_coordTrace hn
  have hfD := (hf.differentiable (by decide) n)
  have hG (i : Axis) : ContDiff ℝ 2 (g i) := partialD_smooth hf i
  have hgD (i : Axis) := (hG i).differentiable two_ne_zero n
  have hxD (i : Axis) := (coordinate_smooth i 1).differentiable one_ne_zero n
  have hAD (i : Axis) := (partialD_smooth (m := 1) (hG i) j).differentiable one_ne_zero n
  have hFirst : (∑ i : Axis, flatFaceSpherePartial (A i) i n) = -(l-2)*(l-1)*g j n := by
    have he (i : Axis) : flatFaceSpherePartial (A i) i n = partialD (A i) i n - n i*((l-2)*A i n) :=
      flatFaceSpherePartial_radial (A i) i n (hR₂ i j)
    simp only [he,Finset.sum_sub_distrib,show (∑ i, partialD (A i) i n) = 0 from hAdiv j]
    simp_rw [show ∀ i : Axis, n i * ((l-2)*A i n) = (l-2)*(n i*A i n) from fun i => by ring,
      ← Finset.mul_sum]
    have hComm (i : Axis) : A i = partialD (g j) i := partialD_comm (hf.of_le (by decide)) i j
    simp_rw [hComm,hR' j]
    ring
  have hB₁ : (∑ i : Axis, flatFaceSpherePartial (fun x => X i x * g j x) i n) = 2 * g j n := by
    have he (i : Axis) := flatFaceSpherePartial_mul (f := X i) (g := g j) (hxD i) (hgD j) i
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [hTraceX]
    change (∑ i : Axis, n i * flatFaceSpherePartial (g j) i n) + g j n * 2 = _
    rw [flatFaceSpherePartial_normal (g j) hn]
    ring
  have hGradDiv : (∑ i : Axis, flatFaceSpherePartial (g i) i n) = -(l-1)*(l*f n) := by
    have he (i : Axis) : flatFaceSpherePartial (g i) i n =
        partialD (g i) i n - n i*((l-1)*g i n) := flatFaceSpherePartial_radial (g i) i n (hR' i)
    simp only [he,Finset.sum_sub_distrib,show (∑ i, partialD (g i) i n) = 0 from hTrace]
    simp_rw [show ∀ i : Axis, n i * ((l-1)*g i n) = (l-1)*(n i*g i n) from fun i => by ring,
      ← Finset.mul_sum,hE']
    ring
  have hB₂ : (∑ i : Axis, flatFaceSpherePartial (fun x => X j x * g i x) i n) =
      g j n - l^2 * f n * n j := by
    have he (i : Axis) := flatFaceSpherePartial_mul (f := X j) (g := g i) (hxD j) (hgD i) i
    simp only [he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hGradDiv]
    simp only [show ∀ i, flatFaceSpherePartial (X j) i n = kr j i - n i*n j from
      fun i => flatFaceSpherePartial_coordinate i j n,mul_sub,Finset.sum_sub_distrib]
    change n j * (-(l-1)*(l*f n)) +
      ((∑ i : Axis, g i n * kr j i) - ∑ i : Axis, g i n * (n i*n j)) = _
    simp only [kr,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp_rw [show ∀ i : Axis, g i n * (n i*n j) = n j * (n i*g i n) from fun i => by ring,
      ← Finset.mul_sum,hE']
    ring
  have hC₁ : (∑ i : Axis, flatFaceSpherePartial (fun x => f x * kr i j) i n) =
      flatFaceSpherePartial f j n := by
    simp_rw [flatFaceSpherePartial_kr_prod (f := f) (n := n)]
    simp [kr]
  have hC₂ : (∑ i : Axis, flatFaceSpherePartial (fun x => f x * (X i x * X j x)) i n) =
      2 * f n * n j := by
    have he (i : Axis) := flatFaceSpherePartial_mul (f := f) (g := fun x => X i x*X j x)
      hfD ((hxD i).mul (hxD j)) i
    have hx (i : Axis) := flatFaceSpherePartial_mul (f := X i) (g := X j) (hxD i) (hxD j) i
    simp only [he,hx,mul_add,Finset.sum_add_distrib]
    change (∑ i : Axis, f n * (n i * flatFaceSpherePartial (X j) i n)) +
      (∑ i : Axis, f n * (n j * flatFaceSpherePartial (X i) i n)) +
      (∑ i : Axis, n i*n j * flatFaceSpherePartial f i n) = _
    simp only [show ∀ i : Axis, n i*n j * flatFaceSpherePartial f i n =
        n j * (n i * flatFaceSpherePartial f i n) from fun i => by ring,
      ← Finset.mul_sum,flatFaceSpherePartial_normal (X j) hn,hTraceX,flatFaceSpherePartial_normal f hn]
    ring
  have hTerm (i : Axis) : flatFaceSpherePartial (fun x => flatFaceHessPoly f l x i j) i n =
      flatFaceSpherePartial (A i) i n + (-(l-1)) *
        (flatFaceSpherePartial (fun x => X i x*g j x) i n +
          flatFaceSpherePartial (fun x => X j x*g i x) i n) +
      l*(l-1)/2 * (flatFaceSpherePartial (fun x => f x*kr i j) i n +
        flatFaceSpherePartial (fun x => f x*(X i x*X j x)) i n) := by
    let B₁ (x : Space3) := X i x*g j x
    let B₂ (x : Space3) := X j x*g i x
    let C₁ (x : Space3) := f x*kr i j
    let C₂ (x : Space3) := f x*(X i x*X j x)
    let s := -(l-1)
    let t := l*(l-1)/2
    have hb₁ : DifferentiableAt ℝ B₁ n := (hxD i).mul (hgD j)
    have hb₂ : DifferentiableAt ℝ B₂ n := (hxD j).mul (hgD i)
    have hc₁ : DifferentiableAt ℝ C₁ n := hfD.mul_const _
    have hc₂ : DifferentiableAt ℝ C₂ n := hfD.mul ((hxD i).mul (hxD j))
    rw [show (fun x => flatFaceHessPoly f l x i j) =
      (fun x => A i x+s*(B₁ x+B₂ x)+t*(C₁ x+C₂ x)) by
        funext x
        simp only [flatFaceHessPoly,Matrix.of_apply,A,g,s,t,B₁,B₂,C₁,C₂,X]
        ring]
    have he₁ := flatFaceSpherePartial_add (f := fun x => A i x+s*(B₁ x+B₂ x))
      (g := fun x => t*(C₁ x+C₂ x)) ((hAD i).add ((hb₁.add hb₂).const_mul s))
      ((hc₁.add hc₂).const_mul t) i
    have he₂ := flatFaceSpherePartial_add (f := A i) (g := fun x => s*(B₁ x+B₂ x))
      (hAD i) ((hb₁.add hb₂).const_mul s) i
    rw [he₁,he₂,flatFaceSpherePartial_scale,flatFaceSpherePartial_scale,
      flatFaceSpherePartial_add (f := B₁) (g := B₂) hb₁ hb₂,
      flatFaceSpherePartial_add (f := C₁) (g := C₂) hc₁ hc₂]
  simp only [hTerm,mul_add,Finset.sum_add_distrib,← Finset.mul_sum,hFirst,hB₁,hB₂,hC₁,hC₂,
    flatFaceSpherePartial_radial f j n hE']
  ring

private theorem flatFaceHessPoly_div {f : Function3} {d : ℕ}
    (hf : ContDiff ℝ 3 f) (hh : ∀ (s : ℝ) x, f (s • x) = s^(d+2)*f x)
    (hz : grad2 f = 0) {n : Space3} (hn : ‖n‖ = 1) (j : Axis) :
    let l : ℝ := (d : ℝ)+2
    flatFaceSphereDiv (fun i x => flatFaceHessPoly f l x i j) n =
      -((l*(l+1)-2)/2) * sphereGradient f n j := by
  intro l
  have hPoly : flatFaceHessPoly f l n = sphereHess f n := flatFaceHessPoly_eq hf hh hz hn
  have hA : (cartesianHessian f n)ᵀ = cartesianHessian f n :=
    cartesianHessian_symm (hf.of_le (by decide)) n
  have hS : (sphereHess f n)ᵀ = sphereHess f n := ttproject_transpose n hn _ hA
  have hNormal : (∑ i, n i * flatFaceHessPoly f l n i j) = 0 := by
    have he := congrFun (ttproject_mul_normal n hn (cartesianHessian f n)) j
    change (∑ i, sphereHess f n j i * n i) = 0 at he
    rw [← he]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hPoly,show sphereHess f n i j = sphereHess f n j i from
        (congrArg (fun A : Mat3 => A i j) hS).symm, mul_comm]
  rw [flatFaceSphereDiv,hNormal,mul_zero,sub_zero,
    flatFaceHessPoly_partialSum hf hh hz hn j,flatFaceSpherePartial_eq_gradient _ j hn]

/-- The divergence of the canonical scalar harmonic gradient is minus
the harmonic eigenvalue. The ambient gradient is projected by the definition
of `flatFaceSphereDiv`. -/
theorem flatFaceSphereDiv_harmonicGradient {f : Function3} {d : ℕ}
    (hf : ContDiff ℝ 3 f) (hh : ∀ (s : ℝ) x, f (s • x) = s^(d+2)*f x)
    (hz : grad2 f = 0) (n : Space3) :
    let l : ℝ := (d : ℝ)+2
    flatFaceSphereDiv (partialD f) n = -(l*(l+1))*f n := by
  intro l
  obtain ⟨hE,hR,_,hTrace,_⟩ := flatFace_harmonic_jets hf hh hz n
  have he (i : Axis) := flatFaceSpherePartial_radial (partialD f i) i n (hR i)
  simp only [flatFaceSphereDiv,he,Finset.sum_sub_distrib,hTrace,hE]
  simp_rw [show ∀ i : Axis, n i * ((((d : ℝ)+2)-1)*partialD f i n) =
    (((d : ℝ)+2)-1)*(n i*partialD f i n) from fun i => by ring,← Finset.mul_sum,hE]
  dsimp only [l]
  ring

/-- The exact adjoint of one column of the canonical trace-free Hessian
against a scalar with a smooth extension around the unit sphere. -/
theorem flatFaceSphereHess_adjoint {U : Set Space3} (hU : IsOpen U)
    (hSphere : Metric.sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) (hm : 2 ≤ m.degree) (j : Axis)
    {g : Function3} (hg : ContDiffOn ℝ 1 g U) :
    (∫ n : Angle, ∑ i : Axis, sphereHess (H.atMode m) n.val i j *
      flatFaceSpherePartial g i n.val ∂solid) =
      (Null.angular m-2)/2 * ∫ n : Angle, sphereGradient (H.atMode m) n.val j * g n.val ∂solid := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
  have hd' : m.degree = d+2 := by omega
  let f := H.atMode m
  let l : ℝ := (d : ℝ)+2
  let v (i : Axis) (x : Space3) := flatFaceHessPoly f l x i j
  have ha : Null.angular m = l*(l+1) := by simp only [Null.angular,hd',l,Nat.cast_add,Nat.cast_ofNat]
  have hf : ContDiff ℝ 3 f := H.smooth m.degree m.component 3
  have hh (s : ℝ) (x : Space3) : f (s • x) = s^(d+2)*f x := by
    have he := H.homogeneous m.degree m.component s x
    change f (s • x) = s^m.degree*f x at he
    rw [hd'] at he
    exact he
  have hz : grad2 f = 0 := H.harmonic m.degree m.component
  have h := flatFaceSphereDiv_adjoint (v := v) hU hSphere
    (fun i => (flatFaceHessPoly_entries_smooth hf l i j).contDiffOn) hg
  have hL (n : Angle) : flatFaceSphereDiv v n.val * g n.val =
      -((Null.angular m-2)/2) * (sphereGradient f n.val j * g n.val) := by
    rw [ha,flatFaceHessPoly_div (n := n.val) hf hh hz (mem_sphere_zero_iff_norm.mp n.property) j]
    ring
  have hR (n : Angle) : (∑ i : Axis, v i n.val * flatFaceSpherePartial g i n.val) =
      ∑ i : Axis, sphereHess f n.val i j * flatFaceSpherePartial g i n.val := by
    exact Finset.sum_congr rfl fun i _ => by
      change flatFaceHessPoly f l n.val i j * _ = _
      rw [flatFaceHessPoly_eq hf hh hz (mem_sphere_zero_iff_norm.mp n.property)]
  rw [integral_congr_ae (.of_forall hL),integral_const_mul,neg_mul,
    integral_congr_ae (.of_forall hR),neg_inj] at h
  exact h.symm

end QG.Scalar.Laboratory
