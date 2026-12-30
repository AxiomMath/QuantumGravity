import QG.Geometry.Constraints.Spatial

/-! From weighted finite-plane bounds on the four potentials to the
metric, its inverse, the second fundamental form and Ricci curvature. -/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Constants} {C : Chart c} {L : E →ₗ[ℝ] Label} {n d : ℕ}

theorem profile_det {h : E → Metric3}
    (hh : ∀ i j, Profile n 0 (fun y x => h y x i j)) :
    Profile n 0 (fun y x => (h y x).det) := by
  simp only [Matrix.det_apply']
  apply Profile.sum
  intro σ _
  apply (Profile.const n _).mul_left
  exact Profile.prod _ (fun i _ => hh (σ i) i)

theorem profile_inverse {h : E → Metric3}
    (hh : ∀ i j, Profile n 0 (fun y x => h y x i j)) (h0 : ∀ x, h 0 x = 1)
    (i j : Axis) : Profile n 0 (fun y x => (h y x)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((profile_det hh).inv (fun x => by rw [h0, Matrix.det_one])).mul_left
  apply profile_det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact Profile.const _ _
  · simp only [Matrix.updateRow_ne ha]
    exact hh a b

/-- For each component and ordered derivative the parameterized field
multiplied by ⟨x⟩^(3/4 + order) is analytic at zero in the supremum norm.
In particular no radius uniform over derivative orders is required. -/
structure PlaneBounds (C : Chart c) (L : E →ₗ[ℝ] Label) : Prop where
  scalar (a : List Axis) :
    Decay (3 + 4*a.length) (fun y => spatialDerivative (C.solve (L y)).u a)
  vector (j : Axis) (a : List Axis) :
    Decay (3 + 4*a.length) (fun y => spatialDerivative ((C.solve (L y)).Y j) a)

variable [FiniteDimensional ℝ E]

theorem profile_q (L : E →ₗ[ℝ] Label) (i j : Axis) (n d : ℕ) :
    Profile n d (fun y => ⇑((L y).1.1.val i j)) :=
  test_profile (E := E) ⟨⟨fun y => (L y).1.1.val i j,
    fun a b => by simp⟩, fun r a => by simp⟩ n d

theorem profile_p (L : E →ₗ[ℝ] Label) (i j : Axis) (n d : ℕ) :
    Profile n d (fun y => ⇑((L y).2.1.val i j)) :=
  test_profile (E := E) ⟨⟨fun y => (L y).2.1.val i j,
    fun a b => by simp⟩, fun r a => by simp⟩ n d

theorem profile_phi (L : E →ₗ[ℝ] Label) (n d : ℕ) :
    Profile n d (fun y => ⇑((L y).1.2)) :=
  test_profile (E := E) ⟨⟨fun y => (L y).1.2,
    fun a b => by simp⟩, fun r a => by simp⟩ n d

theorem profile_pi (L : E →ₗ[ℝ] Label) (n d : ℕ) :
    Profile n d (fun y => ⇑((L y).2.2)) :=
  test_profile (E := E) ⟨⟨fun y => (L y).2.2,
    fun a b => by simp⟩, fun r a => by simp⟩ n d

@[simp] theorem flat_metric (C : Chart c) (x : Space3) :
    metric c 0 (C.solve 0) x = 1 := by
  ext i j
  simp [metric, C.origin.1, kr, Matrix.one_apply]

@[simp] theorem flat_piTensor (C : Chart c) (x : Space3) :
    piTensor c 0 (C.solve 0) x = 0 := by
  ext i j
  simp [piTensor, C.origin.2]

namespace PlaneBounds

variable (H : PlaneBounds C L)
include H

theorem u (n : ℕ) : Profile n 3 (fun y => (C.solve (L y)).u) := by
  apply Profile.of_derivatives _ (fun a _ => H.scalar a)
  filter_upwards [smallData_plane L C.radii.1] with y hy
  exact contDiff_infty.mpr (C.branch _ hy).1.1

theorem Y (n : ℕ) (i : Axis) : Profile n 3 (fun y => (C.solve (L y)).Y i) := by
  apply Profile.of_derivatives _ (fun a _ => H.vector i a)
  filter_upwards [smallData_plane L C.radii.1] with y hy
  exact contDiff_infty.mpr ((C.branch _ hy).1.2.1 i)

theorem perturbation (n : ℕ) (i j : Axis) :
    Profile n 3 (fun y x => metric c (L y) (C.solve (L y)) x i j - kr i j) := by
  apply (((H.u n).mul_right (Profile.const _ (kr i j))).add
    ((Profile.const _ c.kappa).mul_left (profile_q L i j n 3))).congr
  exact .of_forall fun y => funext fun x => by simp only [metric, Matrix.of_apply]; ring

theorem metric_entry (n : ℕ) (i j : Axis) :
    Profile n 0 (fun y x => metric c (L y) (C.solve (L y)) x i j) := by
  apply (((H.perturbation n i j).weaken (Nat.zero_le _)).add (Profile.const _ (kr i j))).congr
  exact .of_forall fun _ => funext fun _ => sub_add_cancel _ _

theorem metric_deriv (n : ℕ) (a i j : Axis) :
    Profile n 7 (fun y => entryD (metric c (L y) (C.solve (L y))) a i j) := by
  apply ((H.perturbation (n+1) i j).diff a).congr
  exact .of_forall fun y => funext fun x => by simp [diff, partialD, entryD, fderiv_sub_const]

theorem inverse (n : ℕ) (i j : Axis) :
    Profile n 0 (fun y x => (metric c (L y) (C.solve (L y)) x)⁻¹ i j) :=
  profile_inverse (h := fun y => metric c (L y) (C.solve (L y))) (H.metric_entry n)
    (fun x => by simp) i j

theorem volume_form (n : ℕ) :
    Profile n 0 (fun y x => Real.sqrt (metric c (L y) (C.solve (L y)) x).det) :=
  (profile_det (h := fun y => metric c (L y) (C.solve (L y))) (H.metric_entry n)).sqrt
    (fun x => by simp)

theorem inv_volume (n : ℕ) :
    Profile n 0 (fun y x => (Real.sqrt (metric c (L y) (C.solve (L y)) x).det)⁻¹) :=
  (H.volume_form n).inv (fun x => by simp)

theorem momentum (n : ℕ) (i j : Axis) :
    Profile n 7 (fun y x => piTensor c (L y) (C.solve (L y)) x i j) := by
  have hY (k l : Axis) := (H.Y (n+1) k).diff l
  simp only [piTensor, Matrix.of_apply]
  apply ((((profile_p L i j n 7).div_const c.kappa).add (hY j i)).add (hY i j)).sub
  apply (Profile.const _ _).mul_left
  exact Profile.sum _ (fun k _ => hY k k)

theorem gamma (n : ℕ) (a i j : Axis) :
    Profile n 7 (fun y x => gamma3 (metric c (L y) (C.solve (L y))) x a i j) := by
  unfold gamma3
  apply Profile.div_const
  apply Profile.sum
  intro b _
  exact (H.inverse n a b).mul_left (((H.metric_deriv n i b j).add
    (H.metric_deriv n j b i)).sub (H.metric_deriv n b i j))

theorem ricci (n : ℕ) (i j : Axis) :
    Profile n 11 (fun y x => ricci3 (metric c (L y) (C.solve (L y))) x i j) := by
  unfold ricci3
  apply Profile.sum
  intro k _
  apply (((H.gamma (n+1) k i j).diff k).sub ((H.gamma (n+1) k i k).diff j)).add
  apply Profile.sum
  intro l _
  exact (((H.gamma n k k l).mul (H.gamma n l i j)).sub
    ((H.gamma n k j l).mul (H.gamma n l i k))).weaken (by decide)

end PlaneBounds
end QG.Geometry
