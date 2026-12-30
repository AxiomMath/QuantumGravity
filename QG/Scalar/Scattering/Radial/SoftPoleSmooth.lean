import QG.Scalar.Scattering.Trees.Vertices.FivePropagatorPolynomial
import QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth

/-! Smoothness of the finite jet expressions used at the soft pole. -/

noncomputable section

open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering

open ScalarModel
open private contDiffAt_matrix_iff contDiffAt_minkowski from QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def softPoleSmooth_ring (y : X) : Subring (X → ℂ) where
  carrier := {f | ContDiffAt ℝ ∞ f y}
  zero_mem' := by
    change ContDiffAt ℝ ∞ (fun _ : X => (0 : ℂ)) y
    exact contDiffAt_const
  one_mem' := by
    change ContDiffAt ℝ ∞ (fun _ : X => (1 : ℂ)) y
    exact contDiffAt_const
  add_mem' := by
    intro f g hf hg
    change ContDiffAt ℝ ∞ f y at hf
    change ContDiffAt ℝ ∞ g y at hg
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiffAt ℝ ∞ f y at hf
    change ContDiffAt ℝ ∞ g y at hg
    exact hf.mul hg
  neg_mem' := by
    intro f hf
    change ContDiffAt ℝ ∞ f y at hf
    exact hf.neg

private def softPoleSmooth_const (y : X) (v : ℂ) : softPoleSmooth_ring y :=
  ⟨fun _ => v, by
    change ContDiffAt ℝ ∞ (fun _ : X => v) y
    exact contDiffAt_const⟩

private def softPoleSmooth_eval (y z : X) : softPoleSmooth_ring y →+* ℂ where
  toFun f := f.val z
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem softPoleSmooth_eval_const (y z : X) (v : ℂ) :
    softPoleSmooth_eval y z (softPoleSmooth_const y v) = v := rfl

private theorem softPoleSmooth_of_mode {y : X} {f : X → Mode}
    (M : JetMode (softPoleSmooth_ring y))
    (hM : ∀ z, jetModeMap (softPoleSmooth_eval y z) M = f z) :
    ContDiffAt ℝ ∞ f y := by
  have hm : ContDiffAt ℝ ∞ (fun z => (f z).1) y := by
    apply contDiffAt_matrix_iff.mpr
    intro i j
    have he : (fun z => (f z).1 i j) = (M.1 i j).val :=
      funext fun z => (congrArg (fun m : Mode => m.1 i j) (hM z)).symm
    rw [he]
    exact (M.1 i j).property
  have hs : ContDiffAt ℝ ∞ (fun z => (f z).2) y := by
    have he : (fun z => (f z).2) = M.2.val :=
      funext fun z => (congrArg Prod.snd (hM z)).symm
    rw [he]
    exact M.2.property
  exact hm.prodMk hs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev SoftPoleInput (ι : Type) := (ι → Four) × (ι → Mode)

private def softPoleSmooth_derivative (y : SoftPoleInput ι) (A : Finset ι) (i : Index) :
    softPoleSmooth_ring y := by
  refine ⟨fun z => derivativeMultiplier z.1 A i, ?_⟩
  have hsum : ContDiffAt ℝ ∞ (fun z : SoftPoleInput ι => ∑ a ∈ A, z.1 a) y :=
    ContDiffAt.sum fun a _ => contDiffAt_pi.mp contDiffAt_fst a
  unfold derivativeMultiplier
  exact contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_minkowski hsum contDiffAt_const))

omit [DecidableEq ι] in
private def softPoleSmooth_input (y : SoftPoleInput ι) (a : ι) : JetMode (softPoleSmooth_ring y) := by
  have hu : ContDiffAt ℝ ∞ (fun z : SoftPoleInput ι => z.2 a) y :=
    contDiffAt_pi.mp contDiffAt_snd a
  exact (Matrix.of fun i j => ⟨fun z => (z.2 a).1 i j, contDiffAt_matrix_iff.mp hu.fst i j⟩,
    ⟨fun z => (z.2 a).2, hu.snd⟩)

omit [DecidableEq ι] in
private theorem softPoleSmooth_eval_input (y z : SoftPoleInput ι) (a : ι) :
    jetModeMap (softPoleSmooth_eval y z) (softPoleSmooth_input y a) = z.2 a := rfl

omit [DecidableEq ι] in
private theorem softPoleSmooth_eval_derivative (y z : SoftPoleInput ι) (A : Finset ι) (i : Index) :
    softPoleSmooth_eval y z (softPoleSmooth_derivative y A i) = derivativeMultiplier z.1 A i := rfl

private theorem softPoleSmooth_eval_seed (y z : SoftPoleInput ι) (A : Finset ι) :
    jetModeMap (softPoleSmooth_eval y z) (jetSeed (softPoleSmooth_input y) A) =
      jetSeed z.2 A := by
  simp only [jetSeed, map_sum, apply_ite (jetModeMap (softPoleSmooth_eval y z)), map_zero,
    softPoleSmooth_eval_input]

/-- The seed numerator is smooth on the full momentum and mode space. -/
theorem softPoleSmooth_seed (c : Constants) (B : Finset ι) (y : (ι → Four) × (ι → Mode)) :
    ContDiffAt ℝ ∞ (fun z : (ι → Four) × (ι → Mode) => pairSeedNumerator c z.1 z.2 B) y := by
  let v := softPoleSmooth_const y c.vertex
  let α := softPoleSmooth_const y (2 / (c.vertex : ℂ) ^ 2)
  let t := softPoleSmooth_const y (2 : ℂ)⁻¹
  by_cases hB : B.card = 2
  · refine softPoleSmooth_of_mode
      (jetDeDonder t 1
        (jetEulerAt v α t 1 (softPoleSmooth_derivative y) (jetSeed (softPoleSmooth_input y)) B)) ?_
    intro z
    rw [pairSeedNumerator, ite_eq_left hB, map_jetDeDonder, map_jetEulerAt]
    change jetDeDonder (2 : ℂ)⁻¹ 1
      (wardEuler c z.1 (fun A => jetModeMap (softPoleSmooth_eval y z)
        (jetSeed (softPoleSmooth_input y) A)) B) = _
    simp only [softPoleSmooth_eval_seed]
  · refine softPoleSmooth_of_mode (jetSeed (softPoleSmooth_input y) B) fun z => ?_
    rw [pairSeedNumerator, ite_eq_right hB]
    exact softPoleSmooth_eval_seed y z B

/-- After one recursive step, smoothness of the current only requires
nonvanishing square mass on the pairs used by that step. -/
theorem softPoleSmooth_current (c : Constants) (B : Finset ι) (y : (ι → Four) × (ι → Mode))
    (h : ∀ A : Finset ι, A.card = 2 → squareMass y.1 A ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : (ι → Four) × (ι → Mode) =>
      wardEuler c z.1 (wardPartial c z.1 z.2 1) B) y := by
  let v := softPoleSmooth_const y c.vertex
  let α := softPoleSmooth_const y (2 / (c.vertex : ℂ) ^ 2)
  let t := softPoleSmooth_const y (2 : ℂ)⁻¹
  let w (A : Finset ι) : softPoleSmooth_ring y :=
    if hA : A.card = 2 then
      ⟨fun z => ((squareMass z.1 A)⁻¹ : ℝ),
        Complex.ofRealCLM.contDiff.contDiffAt.comp y
          (((smooth_squareMass A).contDiffAt.comp y contDiffAt_fst).inv (h A hA))⟩
    else 0
  let U := jetPartialTree v α t 1 (softPoleSmooth_derivative y) w (softPoleSmooth_input y) 1
  have hU (z : SoftPoleInput ι) (A : Finset ι) :
      jetModeMap (softPoleSmooth_eval y z) (U A) = wardPartial c z.1 z.2 1 A := by
    change jetModeMap (softPoleSmooth_eval y z)
      (jetPartialTree v α t 1 (softPoleSmooth_derivative y) w (softPoleSmooth_input y) 1 A) = _
    simp only [map_jetPartialTree, v, α, t, softPoleSmooth_eval_const, map_one,
      softPoleSmooth_eval_derivative, softPoleSmooth_eval_input]
    by_cases hA : A.card = 2
    · have hw : softPoleSmooth_eval y z (w A) = ((squareMass z.1 A)⁻¹ : ℝ) := by
        simp only [w, dite_eq_left hA]
        rfl
      simp only [wardPartial, jetPartialTree, Nat.zero_add, ite_eq_left hA, hw]
    · simp only [wardPartial, jetPartialTree, Nat.zero_add, ite_eq_right hA, add_zero]
  refine softPoleSmooth_of_mode (jetEulerAt v α t 1 (softPoleSmooth_derivative y) U B) fun z => ?_
  simp only [map_jetEulerAt, v, α, t, softPoleSmooth_eval_const, map_one,
    softPoleSmooth_eval_derivative, hU, wardEuler]

end QG.Scalar.Scattering
