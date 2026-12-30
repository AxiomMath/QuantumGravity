import QG.Scalar.Fields.Peierls.WaitGaugeGeneratorJets

/-! Divergence and integrable remainder estimates for the infrared momentum. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry

private theorem partialD_sub_fun {f g : Function3} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (k : Axis) (x : Space3) :
    partialD (fun y => f y - g y) k x = partialD f k x - partialD g k x := by
  simp only [partialD, fderiv_fun_sub (hf x) (hg x), sub_apply]

/-- An (L^2) differentiable current and an integrable remainder on spatial
Lebesgue space. The current has its first spatial derivatives in (L^2). -/
def MomentumFlux (f : Function3) : Prop :=
  ∃ F : Vector3, (∀ k, SpatialLpJets 2 1 (F k)) ∧
    ∃ R : Function3, Integrable R ∧ f = fun x => (∑ k, partialD (F k) k x) + R x

namespace MomentumFlux

theorem of_integrable {f : Function3} (h : Integrable f) : MomentumFlux f := by
  refine ⟨0, fun _ => SpatialLpJets.zero 2 1, f, h, ?_⟩
  funext x
  simp [partialD]

theorem partialD {f : Function3} (hf : SpatialLpJets 2 1 f) (i : Axis) :
    MomentumFlux (ScalarModel.partialD f i) := by
  let F : Vector3 := fun k => if k = i then f else (fun _ => 0)
  have hF (k : Axis) : SpatialLpJets 2 1 (F k) := by
    by_cases hk : k = i
    · simpa only [F,hk,ite_true] using hf
    · simpa only [F,hk,ite_false] using SpatialLpJets.zero 2 1
  refine ⟨F,hF,0,integrable_zero _ _ _,?_⟩
  funext x
  have he (k : Axis) : ScalarModel.partialD (F k) k x = if k = i then ScalarModel.partialD f i x else 0 := by
    by_cases hk : k = i
    · subst k
      simp [F]
    · simp [F,hk,ScalarModel.partialD]
  simp_rw [he]
  simp

theorem sub {f g : Function3} (hf : MomentumFlux f) (hg : MomentumFlux g) :
    MomentumFlux (fun x => f x - g x) := by
  obtain ⟨F,hF,R,hR,rfl⟩ := hf
  obtain ⟨G,hG,S,hS,rfl⟩ := hg
  refine ⟨fun k x => F k x - G k x,fun k => (hF k).sub (hG k),R-S,hR.sub hS,?_⟩
  funext x
  simp_rw [partialD_sub_fun ((hF _).smooth 1 |>.differentiable one_ne_zero)
    ((hG _).smooth 1 |>.differentiable one_ne_zero), Finset.sum_sub_distrib]
  change _ - _ = _ + (R x - S x)
  ring

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Function3}
    (hf : ∀ i ∈ s, MomentumFlux (f i)) :
    MomentumFlux (fun x => ∑ i ∈ s, f i x) := by
  classical
  have h (i : s) := hf i i.property
  choose F hF R hR he using h
  let G (k : Axis) (x : Space3) := ∑ i : s, F i k x
  refine ⟨G, fun k => SpatialLpJets.sum _ fun i _ => hF i k, fun x => ∑ i : s, R i x,
    integrable_finsetSum _ fun i _ => hR i, ?_⟩
  funext x
  rw [← Finset.sum_attach]
  change (∑ i : s, f i x) = _
  simp_rw [he, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact (QG.Geometry.partialD_sum _ (fun i _ => ((hF i k).smooth 1).differentiable one_ne_zero x) k).symm

theorem add {f g : Function3} (hf : MomentumFlux f) (hg : MomentumFlux g) :
    MomentumFlux (fun x => f x + g x) := by
  let u (k : Fin 2) := if k = 0 then f else g
  have h (k : Fin 2) : MomentumFlux (u k) := by fin_cases k <;> simpa [u]
  simpa [Fin.sum_univ_two,u] using sum Finset.univ (fun k _ => h k)

theorem mul {f a : Function3} (hf : MomentumFlux f) (ha : SpatialLpJets ∞ 1 a)
    (ha' : ∀ k, MemLp (ScalarModel.partialD a k) 2 volume) :
    MomentumFlux (fun x => a x * f x) := by
  obtain ⟨F,hF,R,hR,rfl⟩ := hf
  let S (x : Space3) := a x * R x - ∑ k, F k x * ScalarModel.partialD a k x
  have hS : Integrable S := by
    apply Integrable.sub
    · exact memLp_one_iff_integrable.mp
        (ha.value.fun_mul (memLp_one_iff_integrable.mpr hR))
    · exact integrable_finsetSum _ fun k _ => (hF k).value.integrable_mul (ha' k)
  refine ⟨fun k x => a x * F k x,fun k => ha.mulLeft (hF k),S,hS,?_⟩
  funext x
  have hMul (k : Axis) : ScalarModel.partialD (fun y => a y * F k y) k x =
      a x * ScalarModel.partialD (F k) k x + F k x * ScalarModel.partialD a k x :=
    QG.Geometry.partialD_mul ((ha.smooth 1).differentiable one_ne_zero x)
      (((hF k).smooth 1).differentiable one_ne_zero x) k
  simp_rw [hMul, Finset.sum_add_distrib]
  simp only [S]
  rw [mul_add,Finset.mul_sum]
  ring

theorem scale {f : Function3} (hf : MomentumFlux f) (r : ℝ) :
    MomentumFlux (fun x => r * f x) := by
  apply hf.mul (SpatialLpJets.constant 1 r)
  intro k
  have he : ScalarModel.partialD (fun _ : Space3 => r) k = 0 := by
    funext x
    simp [ScalarModel.partialD]
  rw [he]
  exact MemLp.zero

end MomentumFlux
end QG.Scalar.Fields
