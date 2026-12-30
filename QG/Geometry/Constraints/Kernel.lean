import QG.Geometry.Constraints.VanishingFlux

/-! Trivial kernels of both flat elliptic operators. The flux terms
have weight 10/4, and the quadratic gradients weight 14/4. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

structure EndField (f : Function3) : Prop where
  smooth : ContDiff ℝ 2 f
  field : Falls 3 f
  gradient (i : Axis) : Falls 7 (partialD f i)

variable {f : Function3} {Y : Vector3}

theorem Profile.endField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Function3} (hg : Profile 2 3 g) {m : ℕ} (v : Fin m → E) :
    EndField (variation g v) := by
  refine ⟨by simpa using hg.smooth_variation v, hg.bound.falls v, fun i => ?_⟩
  rw [(hg.spatial_variation v).2 i]
  exact (hg.diff i).bound.falls v

theorem EndField.deriv (hf : EndField f) (i : Axis) : ContDiff ℝ 1 (partialD f i) :=
  partialD_smooth (m := 1) hf.smooth i

def dirichletFlux (f : Function3) (i : Axis) : Function3 :=
  fun x => f x * partialD f i x

def gradientSquare (f : Function3) (x : Space3) := ∑ i, partialD f i x ^ 2

theorem EndField.dirichlet_smooth (hf : EndField f) (i : Axis) :
    ContDiff ℝ 1 (dirichletFlux f i) :=
  (hf.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul (hf.deriv i)

theorem EndField.dirichlet (hf : EndField f) (x : Space3) :
    divergence (dirichletFlux f) x = gradientSquare f x + f x * grad2 f x := by
  rw [divergence, gradientSquare, grad2, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold dirichletFlux
  rw [partialD_mul (hf.smooth.differentiable (by simp) x)
    ((hf.deriv i).differentiable one_ne_zero x)]
  ring

theorem EndField.gradient_decay (hf : EndField f) : Falls 14 (gradientSquare f) := by
  have h (i : Axis) := (hf.gradient i).mul (hf.gradient i)
  have hs := Falls.sum Finset.univ (fun i _ => h i)
  unfold gradientSquare
  simp only [pow_two]
  exact hs

theorem EndField.zero_of_gradient (hf : EndField f) (he : ∀ x, gradientSquare f x = 0) :
    f = 0 := by
  apply flat_const_zero (hf.smooth.differentiable (by simp)) hf.field
  intro i x
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => sq_nonneg (partialD f a x))).mp (he x) i (Finset.mem_univ i))

set_option maxHeartbeats 600000 in
theorem EndField.harmonic (hf : EndField f) (he : ∀ x, grad2 f x = 0) : f = 0 := by
  have hd : divergence (dirichletFlux f) = gradientSquare f := by
    funext x
    rw [hf.dirichlet, he x, mul_zero, add_zero]
  have hi := hf.gradient_decay.integrable (by decide)
  have hb (i : Axis) := hf.field.mul (hf.gradient i)
  have hp : 0 ≤ gradientSquare f := fun x => Finset.sum_nonneg fun i _ => sq_nonneg (partialD f i x)
  rw [← hd] at hi hp
  have hz := divergence_nonneg_zero (v := dirichletFlux f) hf.dirichlet_smooth hb hi hp
  exact hf.zero_of_gradient fun x => congrFun (hd.symm.trans hz) x

/-- Euclidean trace-free longitudinal tensor and the operator div ℒ. -/
def longitudinal (Y : Vector3) (i j : Axis) : Function3 := fun x =>
  partialD (Y j) i x + partialD (Y i) j x - 2/3 * kr i j * divergence Y x

def vectorLap (Y : Vector3) (i : Axis) : Function3 := fun x =>
  grad2 (Y i) x + 1/3 * partialD (divergence Y) i x

theorem divergence_smooth (h : ∀ i, ContDiff ℝ 2 (Y i)) :
    ContDiff ℝ 1 (divergence Y) :=
  ContDiff.sum fun i _ => partialD_smooth (m := 1) (h i) i

theorem longitudinal_div (h : ∀ i, ContDiff ℝ 2 (Y i)) (i : Axis) (x : Space3) :
    divergence (longitudinal Y i) x = vectorLap Y i x := by
  have hd (j k : Axis) : DifferentiableAt ℝ (partialD (Y j) k) x :=
    (partialD_smooth (m := 1) (h j) k).differentiable one_ne_zero x
  have hdiv := (divergence_smooth h).differentiable one_ne_zero x
  have he (k : Axis) : partialD (longitudinal Y i k) k x =
      partialD (partialD (Y k) k) i x + partialD (partialD (Y i) k) k x -
        2/3 * kr i k * partialD (divergence Y) k x := by
    rw [partialD_comm (h k) k i]
    unfold longitudinal
    rw [partialD, fderiv_fun_sub ((hd k i).fun_add (hd i k)) (hdiv.const_mul _),
      fderiv_fun_add (hd k i) (hd i k), fderiv_const_mul hdiv, sub_apply, add_apply, smul_apply,
      smul_eq_mul]
    rfl
  have hv : partialD (divergence Y) i x = ∑ k, partialD (partialD (Y k) k) i x :=
    partialD_sum _ (f := fun k => partialD (Y k) k) (fun k _ => hd k k) i
  rw [divergence, vectorLap]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hv]
  simp [kr, grad2]
  ring

def longitudinalFlux (Y : Vector3) (i : Axis) : Function3 := fun x =>
  (∑ j, dirichletFlux (Y j) i x) + 1/3 * (Y i x * divergence Y x)

def longitudinalSquare (Y : Vector3) (x : Space3) :=
  (∑ j, gradientSquare (Y j) x) + 1/3 * (divergence Y x) ^ 2

theorem longitudinal_energy (h : ∀ i, EndField (Y i)) (x : Space3) :
    divergence (longitudinalFlux Y) x =
      longitudinalSquare Y x + ∑ j, Y j x * vectorLap Y j x := by
  have hd := (divergence_smooth (fun i => (h i).smooth)).differentiable one_ne_zero x
  have hy (j : Axis) := (h j).smooth.differentiable (by simp) x
  have hs (j i : Axis) := ((h j).dirichlet_smooth i).differentiable one_ne_zero x
  have he (i : Axis) : partialD (longitudinalFlux Y i) i x =
      (∑ j, partialD (dirichletFlux (Y j) i) i x) +
        1/3 * (divergence Y x * partialD (Y i) i x + Y i x * partialD (divergence Y) i x) := by
    have hi := DifferentiableAt.fun_sum (A := fun j => dirichletFlux (Y j) i)
      (u := Finset.univ) (fun j _ => hs j i)
    have hp := ((hy i).fun_mul hd).const_mul (1/3)
    unfold longitudinalFlux
    rw [partialD, fderiv_fun_add hi hp, add_apply]
    change partialD (fun y => ∑ j, dirichletFlux (Y j) i y) i x +
      partialD (fun y => 1 / 3 * (Y i y * divergence Y y)) i x = _
    rw [partialD_sum _ (f := fun j => dirichletFlux (Y j) i) (fun j _ => hs j i),
      partialD_scale]
    dsimp only
    rw [partialD_mul (hy i) hd, add_comm (Y i x * _)]
  rw [divergence]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hdir (j : Axis) :
      (∑ i, partialD (dirichletFlux (Y j) i) i x) =
        gradientSquare (Y j) x + Y j x * grad2 (Y j) x := (h j).dirichlet x
  simp only [hdir, longitudinalSquare, vectorLap, mul_add, Finset.sum_add_distrib,
    mul_left_comm (Y _ x) (1/3), ← Finset.mul_sum, divergence]
  ring

theorem longitudinal_kernel (h : ∀ i, EndField (Y i))
    (he : ∀ i x, vectorLap Y i x = 0) : Y = 0 := by
  have hdiv := divergence_smooth fun i => (h i).smooth
  have hd : Falls 7 (divergence Y) := Falls.sum _ fun i _ => (h i).gradient i
  have hs (i : Axis) : ContDiff ℝ 1 (longitudinalFlux Y i) :=
    (ContDiff.sum (fun j _ => (h j).dirichlet_smooth i)).add
      (contDiff_const.mul (((h i).smooth.of_le (by norm_num)).mul hdiv))
  have hb (i : Axis) : Falls 10 (longitudinalFlux Y i) :=
    (Falls.sum _ (fun j _ => (h j).field.mul ((h j).gradient i))).add
      (((h i).field.mul hd).scale _)
  have hv : divergence (longitudinalFlux Y) = longitudinalSquare Y := by
    funext x
    simp [longitudinal_energy h, he]
  have hi : Falls 14 (longitudinalSquare Y) := by
    unfold longitudinalSquare
    simp only [pow_two]
    exact (Falls.sum _ (fun j _ => (h j).gradient_decay)).add ((hd.mul hd).scale _)
  have hp (x : Space3) (j : Axis) : 0 ≤ gradientSquare (Y j) x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : divergence (longitudinalFlux Y) = 0 := by
    apply divergence_nonneg_zero hs hb
    · rw [hv]
      exact hi.integrable (by decide)
    · rw [hv]
      exact fun x => add_nonneg (Finset.sum_nonneg fun j _ => hp x j) (by positivity)
  funext i
  apply (h i).zero_of_gradient
  intro x
  have hzero := congrFun (hv.symm.trans hz) x
  have ht : (∑ j, gradientSquare (Y j) x) = 0 := by
    change _ + 1/3 * (divergence Y x)^2 = 0 at hzero
    exact le_antisymm (by nlinarith [sq_nonneg (divergence Y x)])
      (Finset.sum_nonneg fun j _ => hp x j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp x j).mp ht i (Finset.mem_univ _)

end QG.Geometry
