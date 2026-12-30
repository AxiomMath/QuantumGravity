import QG.Scalar.Fields.Operators.PlaneVacuum
import QG.Approximation.GramKernels.KetCoordinates
import QG.Approximation.GramKernels.ReferenceResolution
import QG.Recognition.Total

/-! Simultaneous Schrödinger copies in an arbitrary regular Weyl action.
The multiplicity space is taken from the given action. -/

noncomputable section
open Filter MeasureTheory Set Finsupp
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Fields.PlaneAction
open ScalarModel Approximation Oscillator Recognition

variable {H K : Hilbert} {g s : ℕ} (A : PlaneAction H (g+s))
  (B : Resolution g s) (U : K.E ≃ₗᵢ[ℂ] Osc (g+s))

/-- The sign is fixed by the translation convention of weylCoord. -/
def point (z : Label) : PhaseSpace (g+s) :=
  WithLp.toLp 2 (B.project z.2, -B.project z.1)

theorem point_add (z w : Label) : point B (z+w) = point B z + point B w := by
  simp only [point, Prod.fst_add, Prod.snd_add, project_add, neg_add]
  rfl

theorem point_neg (z : Label) : point B (-z) = -point B z := by
  simp only [point, Prod.fst_neg, Prod.snd_neg, project_neg]
  rfl

theorem point_skew (z w : Label) : ⟪quarter (point B z), point B w⟫_ℝ = B.skew z w := by
  rw [WithLp.prod_inner_apply]
  change ⟪- -B.project z.1, B.project w.2⟫_ℝ + ⟪B.project z.2, -B.project w.1⟫_ℝ = _
  rw [neg_neg, inner_neg_right, ← sub_eq_add_neg]
  rfl

theorem point_onto : Function.Surjective (point B) := by
  intro a
  refine ⟨(writeSlice B (-a.snd), writeSlice B a.fst), ?_⟩
  simp only [point, project_written, neg_neg]
  rfl

theorem point_weight (z : Label) :
    (weightG 1 (point B z) : ℂ) = Complex.exp (siteForm 1 B z z) := by
  have he : ‖point B z‖ ^ 2 = ‖B.project z.1‖ ^ 2 + ‖B.project z.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    change ‖B.project z.2‖ ^ 2 + ‖-B.project z.1‖ ^ 2 = _
    rw [norm_neg, add_comm]
  rw [weightG, Complex.ofReal_exp, he, siteForm, qForm_diag, Complex.ofReal_mul, Complex.ofReal_neg]
  rfl

def orbit (v : A.spectator.E) (z : Label) := A.W (point B z) (A.includeGround v)

theorem orbit_mul (v : A.spectator.E) (z w : Label) :
    A.W (point B z) (A.orbit B v w) = phase 1 (B.skew z w) • A.orbit B v (z+w) := by
  rw [orbit, A.mul, point_skew, orbit, point_add]

theorem orbit_gram (v u : A.spectator.E) (z w : Label) :
    ⟪A.orbit B v z, A.orbit B u w⟫_ℂ =
      ⟪ket one_pos B U z, ket one_pos B U w⟫_ℂ * ⟪v,u⟫_ℂ := by
  have he := projection_zero one_pos B U (-z+w)
  rw [projectionCoeff, HilbertBasis.repr_apply_apply, ket] at he
  have hi (x y : K.E) : ⟪disp one_pos B U z x, y⟫_ℂ = ⟪x,disp one_pos B U (-z) y⟫_ℂ := by
    rw [← (disp one_pos B U z).inner_map_map x, disp_cancel]
  rw [orbit, orbit, A.undo, ← point_neg, A.mul, point_skew, ← point_add, inner_smul_right,
    A.vacuum, point_weight, ket, ket, hi, disp_weyl, inner_smul_right, he, mul_assoc]

theorem orbit_total_labels :
    Dense (Submodule.span ℂ (Set.range (fun p : Label × A.spectator.E =>
      A.orbit B p.2 p.1)) : Set H.E) := by
  refine A.orbit_total.mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨a,v⟩,rfl⟩
  obtain ⟨z,rfl⟩ := point_onto B a
  exact ⟨(z,v),rfl⟩

private theorem combination_gram (v u : A.spectator.E) (a b : Label →₀ ℂ) :
    ⟪linearCombination ℂ (A.orbit B v) a, linearCombination ℂ (A.orbit B u) b⟫_ℂ =
    ⟪linearCombination ℂ (ket one_pos B U) a, linearCombination ℂ (ket one_pos B U) b⟫_ℂ *
      ⟪v,u⟫_ℂ := by
  simp only [linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, A.orbit_gram B U, Finset.sum_mul, mul_assoc]

def copy (v : A.spectator.E) : K.E →L[ℂ] H.E :=
  (linearCombination ℂ (A.orbit B v)).extendOfNorm (linearCombination ℂ (ket one_pos B U))

variable (ht : Total (ket one_pos B U))
include ht

theorem copy_combination (v : A.spectator.E) (a : Label →₀ ℂ) :
    A.copy B U v (linearCombination ℂ (ket one_pos B U) a) = linearCombination ℂ (A.orbit B v) a := by
  refine LinearMap.extendOfNorm_eq ht ⟨‖v‖, fun f => ?_⟩ _
  have he := A.combination_gram B U v v f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hreal := congrArg Complex.re he
  norm_cast at hreal
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_comm]
  exact hreal.le

theorem copy_ket (v : A.spectator.E) (z : Label) :
    A.copy B U v (ket one_pos B U z) = A.orbit B v z := by
  simpa only [linearCombination_single, one_smul] using
    A.copy_combination B U ht v (Finsupp.single z 1)

theorem copy_inner (v u : A.spectator.E) (x y : K.E) :
    ⟪A.copy B U v x, A.copy B U u y⟫_ℂ = ⟪x,y⟫_ℂ * ⟪v,u⟫_ℂ := by
  let R := fun z : K.E × K.E => ⟪A.copy B U v z.1, A.copy B U u z.2⟫_ℂ =
    ⟪z.1,z.2⟫_ℂ * ⟪v,u⟫_ℂ
  have hd := ht.prodMap ht
  refine (isClosed_eq (f := fun z : K.E × K.E => ⟪A.copy B U v z.1, A.copy B U u z.2⟫_ℂ)
    (g := fun z => ⟪z.1,z.2⟫_ℂ * ⟪v,u⟫_ℂ) (by fun_prop) (by fun_prop)).closure_subset_iff.mpr
      ?_ (hd (x,y))
  rintro _ ⟨⟨a,b⟩,rfl⟩
  change R (_, _)
  unfold R
  rw [A.copy_combination B U ht, A.copy_combination B U ht, A.combination_gram B U]

theorem intertwine (v : A.spectator.E) (z : Label) (x : K.E) :
    A.copy B U v (disp one_pos B U z x) = A.W (point B z) (A.copy B U v x) := by
  let F := (A.copy B U v).comp (disp one_pos B U z).toLinearIsometry.toContinuousLinearMap
  let G := (A.W (point B z)).toLinearIsometry.toContinuousLinearMap.comp (A.copy B U v)
  have he : F = G := by
    apply onTotal ht
    intro y
    change A.copy B U v (disp one_pos B U z (ket one_pos B U y)) =
      A.W (point B z) (A.copy B U v (ket one_pos B U y))
    rw [A.copy_ket B U ht, A.orbit_mul, ← A.copy_ket B U ht, ket, disp_weyl, map_smul]
    rfl
  exact DFunLike.congr_fun he x

end QG.Scalar.Fields.PlaneAction
