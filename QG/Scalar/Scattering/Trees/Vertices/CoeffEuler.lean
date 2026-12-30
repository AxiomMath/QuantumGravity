import QG.Scalar.Scattering.Trees.Vertices.CoeffGrad
import QG.Scalar.Scattering.Trees.Vertices.CoeffMatrix

/-! Square-free coefficient formulas for the Euler gradients and the Lagrangian. -/

noncomputable section
open Filter
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem smooth_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℝ) → Four → E}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (0, 0)) :
    ContDiffAt ℝ ∞ (fun t => f t 0) 0 :=
  hf.comp (f := fun t : ι → ℝ => (t, (0 : Four))) 0 (contDiffAt_id.prodMk contDiffAt_const)

omit [Fintype ι] [DecidableEq ι] in
private theorem action_metric_det (c : Constants) {v : (ι → ℝ) → PlaneField}
    (hz : v 0 0 = 0) : (tensorMetric c (v 0) 0).det = -1 := by
  simpa [tensorMetric, hz] using det_eta

private theorem coefficient_subtract (A : Finset ι)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : (ι → ℝ) → E}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient A (fun t => f t - g t) = coefficient A f - coefficient A g := by
  apply eq_sub_of_add_eq
  rw [← coefficient_add A (hf.sub hg) hg]
  simp

private theorem coefficient_const_complex_smul (A : Finset ι)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (z : ℂ) {f : (ι → ℝ) → E}
    (hf : ContDiffAt ℝ ∞ f 0) :
    coefficient A (fun t => z • f t) = z • coefficient A f :=
  coefficient_clm (z • ContinuousLinearMap.id ℝ E) A hf

private theorem coefficient_div_two (A : Finset ι) {f : (ι → ℝ) → ℂ}
    (hf : ContDiffAt ℝ ∞ f 0) : coefficient A (fun t => f t / 2) = coefficient A f / 2 := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using coefficient_const_complex_smul A (2 : ℂ)⁻¹ hf

/-- A scalar times a tensor gives a subset convolution with scalar multiplication. -/
theorem coefficient_complex_smul_matrix (A : Finset ι) {f : (ι → ℝ) → ℂ}
    {g : (ι → ℝ) → CTensor} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient A (fun t => f t • g t) =
      ∑ B ∈ A.powerset, coefficient B f • coefficient (A \ B) g := by
  refine Matrix.ext fun i j => ?_
  let L : CTensor →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  calc
    _ = coefficient A (fun t => f t * g t i j) := (coefficient_clm L A (hf.smul hg)).symm
    _ = _ := by
      rw [coefficient_mul A hf (smooth_matrix_entry hg i j), Matrix.sum_apply]
      refine Finset.sum_congr rfl fun B _ => ?_
      exact congrArg (fun z => coefficient B f * z) (coefficient_clm L (A \ B) hg)

private theorem coefficient_trace_adjusted (A : Finset ι) {g h f : (ι → ℝ) → CTensor}
    (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0) (hf : ContDiffAt ℝ ∞ f 0) :
    coefficient A (fun t => f t - (traceWith (h t) (f t) / 2) • g t) =
      coefficient A f - ∑ B ∈ A.powerset,
        ((∑ i : Index, ∑ j : Index, ∑ C ∈ B.powerset,
          coefficient C h i j * coefficient (B \ C) f i j) / 2) • coefficient (A \ B) g := by
  have ht := smooth_traceWith_family hh hf
  calc
    _ = coefficient A f - coefficient A (fun t => (traceWith (h t) (f t) / 2) • g t) :=
      coefficient_subtract A hf ((ht.div_const 2).smul hg)
    _ = coefficient A f - ∑ B ∈ A.powerset,
        coefficient B (fun t => traceWith (h t) (f t) / 2) • coefficient (A \ B) g :=
      congrArg (fun z => coefficient A f - z) (coefficient_complex_smul_matrix A (ht.div_const 2) hg)
    _ = _ := by
      refine congrArg (fun z => coefficient A f - z) (Finset.sum_congr rfl fun B _ => ?_)
      rw [coefficient_div_two B ht, coefficient_traceWith B hh hf]

private theorem coefficient_gradProduct_matrix (A : Finset ι) {v : (ι → ℝ) → PlaneField}
    (hv : ContDiffAt ℝ ∞ (Function.uncurry v) (0, 0)) :
    coefficient A (fun t => gradProduct (v t) 0) = Matrix.of (fun i j =>
      ∑ B ∈ A.powerset,
        complexD (fun Y => coefficient B (fun t => (v t Y).2)) i 0 *
          complexD (fun Y => coefficient (A \ B) (fun t => (v t Y).2)) j 0) :=
  Matrix.ext fun i j => coefficient_gradProduct A hv i j

/-- The covariant trace adjustment and the two inverse-metric multiplications
give successive subset convolutions for the tensor Euler coefficient. -/
theorem coefficient_euler_tensor (A : Finset ι) (c : Constants) (v : (ι → ℝ) → PlaneField)
    (hv : ContDiffAt ℝ ∞ (Function.uncurry v) (0, 0)) (hz : v 0 0 = 0) :
    let G (B : Finset ι) := coefficient B (fun t => tensorMetric c (v t) 0)
    let H (B : Finset ι) := coefficient B (fun t => (tensorMetric c (v t) 0)⁻¹)
    let R (B : Finset ι) := coefficient B (fun t => ric (tensorMetric c (v t)) 0)
    let V (B : Finset ι) := coefficient B (fun t => (-(tensorMetric c (v t) 0).det) ^ (1 / 2 : ℂ))
    let T (B : Finset ι) : CTensor := Matrix.of (fun i j =>
      ∑ C ∈ B.powerset,
        complexD (fun Y => coefficient C (fun t => (v t Y).2)) i 0 *
          complexD (fun Y => coefficient (B \ C) (fun t => (v t Y).2)) j 0)
    let adjust (F : Finset ι → CTensor) (B : Finset ι) := F B - ∑ C ∈ B.powerset,
      ((∑ i : Index, ∑ j : Index, ∑ D ∈ C.powerset,
        H D i j * F (C \ D) i j) / 2) • G (B \ C)
    let J (B : Finset ι) := (-2 / (c.vertex : ℂ) ^ 2) • adjust R B + (1 / 2 : ℂ) • adjust T B
    (coefficient A (fun t => euler c (v t))).1 =
      ∑ B ∈ A.powerset, V B • (c.vertex • ∑ C ∈ (A \ B).powerset,
        (∑ D ∈ C.powerset, H D * J (C \ D)) * H ((A \ B) \ C)) := by
  let g (t : ι → ℝ) := tensorMetric c (v t)
  let h (t : ι → ℝ) := (g t 0)⁻¹
  let R (t : ι → ℝ) := ric (g t) 0
  let T (t : ι → ℝ) := gradProduct (v t) 0
  let V (t : ι → ℝ) := (-(g t 0).det) ^ (1 / 2 : ℂ)
  let adjust (F : (ι → ℝ) → CTensor) (t : ι → ℝ) := F t - (traceWith (h t) (F t) / 2) • g t 0
  let J (t : ι → ℝ) := (-2 / (c.vertex : ℂ) ^ 2) • adjust R t + (1 / 2 : ℂ) • adjust T t
  have hg : ContDiffAt ℝ ∞ (Function.uncurry g) (0, 0) := smooth_tensorMetric c hv
  have hdet : (g 0 0).det = -1 := action_metric_det c hz
  have hH : ContDiffAt ℝ ∞ (Function.uncurry fun t Y => (g t Y)⁻¹) (0, 0) :=
    smooth_matrix_inv hg (by rw [hdet]; norm_num)
  have hg₀ := smooth_slice hg
  have hh : ContDiffAt ℝ ∞ h 0 := smooth_slice hH
  have hR : ContDiffAt ℝ ∞ R 0 := smooth_ric (smooth_christoffel hg hH)
  have hT : ContDiffAt ℝ ∞ T 0 := smooth_gradProduct hv
  have hV : ContDiffAt ℝ ∞ V 0 := smooth_volume_factor hg₀ hdet
  have hadj {F : (ι → ℝ) → CTensor} (hf : ContDiffAt ℝ ∞ F 0) :
      ContDiffAt ℝ ∞ (adjust F) 0 :=
    hf.sub (((smooth_traceWith_family hh hf).div_const 2).smul hg₀)
  have hJ : ContDiffAt ℝ ∞ J 0 :=
    ((hadj hR).const_smul _).add ((hadj hT).const_smul _)
  have hraise : ContDiffAt ℝ ∞ (fun t => c.vertex • (h t * J t * h t)) 0 :=
    (((hh.mul hJ).mul hh).const_smul c.vertex)
  dsimp only
  calc
    _ = coefficient A (fun t => V t • (c.vertex • (h t * J t * h t))) :=
      (coefficient_clm (ContinuousLinearMap.fst ℝ CTensor ℂ) A (smooth_euler c v 0 hv hz)).symm
    _ = _ := by
      rw [coefficient_complex_smul_matrix A hV hraise]
      refine Finset.sum_congr rfl fun B _ => ?_
      apply congrArg (fun z : CTensor => coefficient B V • z)
      let L : CTensor →L[ℝ] CTensor := c.vertex • ContinuousLinearMap.id ℝ CTensor
      change coefficient (A \ B) (fun t => L (h t * J t * h t)) = _
      calc
        _ = c.vertex • coefficient (A \ B) (fun t => h t * J t * h t) :=
          coefficient_clm L (A \ B) ((hh.mul hJ).mul hh)
        _ = _ := by
          apply congrArg (fun z : CTensor => c.vertex • z)
          rw [coefficient_matrix_mul (A \ B) (hh.mul hJ) hh]
          refine Finset.sum_congr rfl fun C _ => ?_
          apply congrArg (fun z : CTensor => z * coefficient ((A \ B) \ C) h)
          rw [coefficient_matrix_mul C hh hJ]
          refine Finset.sum_congr rfl fun D _ => ?_
          apply congrArg (fun z : CTensor => coefficient D h * z)
          dsimp only [J]
          rw [coefficient_add (C \ D) ((hadj hR).const_smul _) ((hadj hT).const_smul _),
            coefficient_const_complex_smul (C \ D) _ (hadj hR),
            coefficient_const_complex_smul (C \ D) _ (hadj hT)]
          change (-2 / (c.vertex : ℂ) ^ 2) • coefficient (C \ D) (adjust R) +
            (1 / 2 : ℂ) • coefficient (C \ D) (adjust T) = _
          rw [coefficient_trace_adjusted (C \ D) hg₀ hh hR,
            coefficient_trace_adjusted (C \ D) hg₀ hh hT]
          simp only [T, coefficient_gradProduct_matrix _ hv]
          rfl

private theorem coefficient_complexD_twice (A : Finset ι) {φ : (ι → ℝ) → Four → ℂ}
    (hφ : ContDiffAt ℝ ∞ (Function.uncurry φ) (0, 0)) (i j : Index) :
    coefficient A (fun t => complexD (complexD (φ t) j) i 0) =
      complexD (complexD (fun Y => coefficient A (fun t => φ t Y)) j) i 0 := by
  rw [coefficient_complexD A (fun t => complexD (φ t) j) i (smooth_complexD hφ j)]
  have hs : Tendsto (fun Y : Four => ((0 : ι → ℝ), Y)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hnear : ∀ᶠ p in 𝓝 ((0 : ι → ℝ), (0 : Four)),
      ContDiffAt ℝ ((A.toList.length : ℕ∞ω) + 1) (Function.uncurry φ) p :=
    (hφ.of_le (by simp)).eventually (by simp)
  have he : (fun Y => coefficient A (fun t => complexD (φ t) j Y)) =ᶠ[𝓝 0]
      fun Y => complexD (fun Z => coefficient A (fun t => φ t Z)) j Y :=
    (hs.eventually hnear).mono fun _ hp => coefficient_complexD_finite A φ j hp
  exact congrArg (fun d : Four →L[ℝ] ℂ => d (unit4 i)) he.fderiv_eq

/-- The scalar Euler coefficient convolves the inverse metric with the spatial
Hessian and the Christoffel correction, then with the volume factor. -/
theorem coefficient_euler_scalar (A : Finset ι) (c : Constants) (v : (ι → ℝ) → PlaneField)
    (hv : ContDiffAt ℝ ∞ (Function.uncurry v) (0, 0)) (hz : v 0 0 = 0) :
    let H (B : Finset ι) := coefficient B (fun t => (tensorMetric c (v t) 0)⁻¹)
    let V (B : Finset ι) := coefficient B (fun t => (-(tensorMetric c (v t) 0).det) ^ (1 / 2 : ℂ))
    let Φ (B : Finset ι) (Y : Four) := coefficient B (fun t => (v t Y).2)
    let Γ (B : Finset ι) (a i j : Index) :=
      coefficient B (fun t => christoffel (tensorMetric c (v t)) 0 a i j)
    let Hess (B : Finset ι) (i j : Index) := complexD (complexD (Φ B) j) i 0 -
      ∑ a : Index, ∑ C ∈ B.powerset, Γ C a i j * complexD (Φ (B \ C)) a 0
    (coefficient A (fun t => euler c (v t))).2 =
      ∑ B ∈ A.powerset, V B * ∑ i : Index, ∑ j : Index, ∑ C ∈ (A \ B).powerset,
        H C i j * Hess ((A \ B) \ C) i j := by
  let g (t : ι → ℝ) := tensorMetric c (v t)
  let h (t : ι → ℝ) := (g t 0)⁻¹
  let V (t : ι → ℝ) := (-(g t 0).det) ^ (1 / 2 : ℂ)
  let φ (t : ι → ℝ) (Y : Four) := (v t Y).2
  let D (a : Index) (t : ι → ℝ) := complexD (φ t) a 0
  let D₂ (i j : Index) (t : ι → ℝ) := complexD (complexD (φ t) j) i 0
  let Γ (a i j : Index) (t : ι → ℝ) := christoffel (g t) 0 a i j
  let hess (i j : Index) (t : ι → ℝ) := D₂ i j t - ∑ a, Γ a i j t * D a t
  let s (t : ι → ℝ) : ℂ := ∑ i, ∑ j, h t i j * hess i j t
  have hg : ContDiffAt ℝ ∞ (Function.uncurry g) (0, 0) := smooth_tensorMetric c hv
  have hdet : (g 0 0).det = -1 := action_metric_det c hz
  have hH : ContDiffAt ℝ ∞ (Function.uncurry fun t Y => (g t Y)⁻¹) (0, 0) :=
    smooth_matrix_inv hg (by rw [hdet]; norm_num)
  have hh : ContDiffAt ℝ ∞ h 0 := smooth_slice hH
  have hV : ContDiffAt ℝ ∞ V 0 := smooth_volume_factor (smooth_slice hg) hdet
  have hφ : ContDiffAt ℝ ∞ (Function.uncurry φ) (0, 0) := hv.snd
  have hD (a : Index) : ContDiffAt ℝ ∞ (D a) 0 := smooth_slice (smooth_complexD hφ a)
  have hD₂ (i j : Index) : ContDiffAt ℝ ∞ (D₂ i j) 0 :=
    smooth_slice (smooth_complexD (smooth_complexD hφ j) i)
  have hΓ (a i j : Index) : ContDiffAt ℝ ∞ (Γ a i j) 0 := smooth_slice (smooth_christoffel hg hH a i j)
  have hcor (a i j : Index) : ContDiffAt ℝ ∞ (fun t => Γ a i j t * D a t) 0 := (hΓ a i j).mul (hD a)
  have hhess (i j : Index) : ContDiffAt ℝ ∞ (hess i j) 0 :=
    (hD₂ i j).sub (ContDiffAt.sum fun a _ => hcor a i j)
  have hterm (i j : Index) : ContDiffAt ℝ ∞ (fun t => h t i j * hess i j t) 0 :=
    (smooth_matrix_entry hh i j).mul (hhess i j)
  have hs : ContDiffAt ℝ ∞ s 0 := ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => hterm i j
  dsimp only
  calc
    _ = coefficient A (fun t => V t * s t) :=
      (coefficient_clm (ContinuousLinearMap.snd ℝ CTensor ℂ) A (smooth_euler c v 0 hv hz)).symm
    _ = _ := by
      rw [coefficient_mul A hV hs]
      refine Finset.sum_congr rfl fun B _ => ?_
      apply congrArg (fun z => coefficient B V * z)
      dsimp only [s]
      rw [coefficient_sum (A \ B) Finset.univ _ (fun i _ => ContDiffAt.sum fun j _ => hterm i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coefficient_sum (A \ B) Finset.univ _ (fun j _ => hterm i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coefficient_mul (A \ B) (smooth_matrix_entry hh i j) (hhess i j)]
      refine Finset.sum_congr rfl fun C _ => ?_
      let L : CTensor →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
      change (coefficient C (fun t => L (h t))) * coefficient ((A \ B) \ C) (hess i j) = _
      refine congrArg₂ (· * ·) (coefficient_clm L C hh) ?_
      let S := (A \ B) \ C
      change coefficient S (hess i j) = _
      dsimp only [hess]
      rw [coefficient_subtract S (hD₂ i j) (ContDiffAt.sum fun a _ => hcor a i j),
        coefficient_sum S Finset.univ _ (fun a _ => hcor a i j)]
      refine congrArg₂ (· - ·) (coefficient_complexD_twice S hφ i j) ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coefficient_mul S (hΓ a i j) (hD a)]
      refine Finset.sum_congr rfl fun C _ => ?_
      exact congrArg (fun z => coefficient C (Γ a i j) * z)
        (coefficient_complexD (S \ C) φ a hφ)

/-- The Lagrangian coefficient convolves volume with the inverse-metric
contraction of the curvature and scalar gradient product. -/
theorem coefficient_lagrangian (A : Finset ι) (c : Constants) (v : (ι → ℝ) → PlaneField)
    (hv : ContDiffAt ℝ ∞ (Function.uncurry v) (0, 0)) (hz : v 0 0 = 0) :
    let H (B : Finset ι) := coefficient B (fun t => (tensorMetric c (v t) 0)⁻¹)
    let R (B : Finset ι) := coefficient B (fun t => ric (tensorMetric c (v t)) 0)
    let V (B : Finset ι) := coefficient B (fun t => (-(tensorMetric c (v t) 0).det) ^ (1 / 2 : ℂ))
    let T (B : Finset ι) : CTensor := Matrix.of fun i j =>
      ∑ C ∈ B.powerset,
        complexD (fun Y => coefficient C (fun t => (v t Y).2)) i 0 *
          complexD (fun Y => coefficient (B \ C) (fun t => (v t Y).2)) j 0
    (coefficient A (fun t => lagrangian c (v t))) =
      ∑ B ∈ A.powerset, V B * ∑ i : Index, ∑ j : Index, ∑ C ∈ (A \ B).powerset,
        H C i j * (((2 / (c.vertex : ℂ) ^ 2) • R ((A \ B) \ C) -
          (1 / 2 : ℂ) • T ((A \ B) \ C)) i j) := by
  let g (t : ι → ℝ) := tensorMetric c (v t)
  let h (t : ι → ℝ) := (g t 0)⁻¹
  let V (t : ι → ℝ) := (-(g t 0).det) ^ (1 / 2 : ℂ)
  let R (t : ι → ℝ) := ric (g t) 0
  let T (t : ι → ℝ) := gradProduct (v t) 0
  let F (t : ι → ℝ) := (2 / (c.vertex : ℂ) ^ 2) • R t - (1 / 2 : ℂ) • T t
  have hg : ContDiffAt ℝ ∞ (Function.uncurry g) (0, 0) := smooth_tensorMetric c hv
  have hdet : (g 0 0).det = -1 := action_metric_det c hz
  have hH : ContDiffAt ℝ ∞ (Function.uncurry fun t Y => (g t Y)⁻¹) (0, 0) :=
    smooth_matrix_inv hg (by rw [hdet]; norm_num)
  have hh : ContDiffAt ℝ ∞ h 0 := smooth_slice hH
  have hV : ContDiffAt ℝ ∞ V 0 := smooth_volume_factor (smooth_slice hg) hdet
  have hR : ContDiffAt ℝ ∞ R 0 := smooth_ric (smooth_christoffel hg hH)
  have hT : ContDiffAt ℝ ∞ T 0 := smooth_gradProduct hv
  have hF : ContDiffAt ℝ ∞ F 0 := (hR.const_smul _).sub (hT.const_smul _)
  dsimp only
  change coefficient A (fun t => V t * traceWith (h t) (F t)) = _
  rw [coefficient_mul A hV (smooth_traceWith_family hh hF)]
  refine Finset.sum_congr rfl fun B _ => ?_
  apply congrArg (fun z => coefficient B V * z)
  rw [coefficient_traceWith (A \ B) hh hF]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun C _ => ?_
  apply congrArg (fun z : CTensor => coefficient C h i j * z i j)
  dsimp only [F]
  rw [coefficient_subtract ((A \ B) \ C) (hR.const_smul _) (hT.const_smul _),
    coefficient_const_complex_smul ((A \ B) \ C) _ hR,
    coefficient_const_complex_smul ((A \ B) \ C) _ hT]
  simp only [T, coefficient_gradProduct_matrix _ hv]
  rfl


end QG.Scalar.Scattering
