import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Global measurability of the tree through independently prescribed propagator weights. -/

noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

local instance : SecondCountableTopology Mode := by
  change SecondCountableTopology ((Index → Index → ℂ) × ℂ)
  infer_instance

local instance : BorelSpace Mode := by
  change BorelSpace ((Index → Index → ℂ) × ℂ)
  infer_instance

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The tree recursion with a prescribed inverse propagator weight on each subset. -/
def weightedPartialTree (c : Constants) (k : ι → Four) (u : ι → Mode)
    (w : Finset ι → ℝ) : ℕ → (ι → ℝ) → PlaneField
  | 0 => fun t X => ∑ i, insertWave k {i} (u i) t X
  | n + 1 => fun t X =>
    let v := weightedPartialTree c k u w n
    v t X + ∑ A ∈ Finset.univ.powersetCard (n + 2),
      insertWave k A (w A • deDonder 1 (coefficient A (euler c ∘ v))) t X

/-- The amplitude obtained with independently prescribed propagator weights. -/
def weightedTree (c : Constants) (k : ι → Four) (u : ι → Mode) (w : Finset ι → ℝ) : ℂ :=
  coefficient Finset.univ (lagrangian c ∘ weightedPartialTree c k u w (Fintype.card ι - 3))

private theorem weightedPartialTree_inverse_squareMass
    (c : Constants) (k : ι → Four) (u : ι → Mode) (n : ℕ) :
    weightedPartialTree c k u (fun A => (squareMass k A)⁻¹) n = partialTree c k u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weightedPartialTree, partialTree, ih, deDonder, inv_one, one_smul]

/-- The original tree uses the totalized inverses of the square masses. -/
theorem weightedTree_inverse_squareMass (c : Constants) (k : ι → Four) (u : ι → Mode) :
    weightedTree c k u (fun A => (squareMass k A)⁻¹) = tree c k u := by
  simp only [weightedTree, tree, weightedPartialTree_inverse_squareMass]

private theorem weightedPartialTree_zero (c : Constants) (k : ι → Four) (u : ι → Mode)
    (w : Finset ι → ℝ) (n : ℕ) (z : Four) : weightedPartialTree c k u w n 0 z = 0 := by
  induction n with
  | zero => simp [weightedPartialTree, insertWave]
  | succ n ih =>
    simp only [weightedPartialTree, ih, zero_add]
    apply Finset.sum_eq_zero
    intro A hA
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by
      rw [(Finset.mem_powersetCard.mp hA).2]
      omega)
    simp only [insertWave, Finset.prod_eq_zero hi (show (0 : ι → ℝ) i = 0 from rfl), zero_smul]

section Smoothness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem smooth_weightedPartialTree (c : Constants)
    (k : X → ι → Four) (u : X → ι → Mode) (w : X → Finset ι → ℝ)
    (x : X) (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x)
    (hw : ContDiffAt ℝ ∞ w x) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun z : (X × (ι → ℝ)) × Four =>
      weightedPartialTree c (k z.1.1) (u z.1.1) (w z.1.1) n z.1.2 z.2) ((x, 0), 0) := by
  let b : (X × (ι → ℝ)) × Four := ((x, 0), 0)
  have hbase : ContDiffAt ℝ ∞ (fun z : (X × (ι → ℝ)) × Four => z.1.1) b := contDiffAt_fst.fst
  induction n with
  | zero =>
    simp only [weightedPartialTree]
    exact ContDiffAt.sum fun i _ => smooth_insertWave _ (hk.fun_comp b hbase)
      ((contDiffAt_pi.mp hu i).fun_comp b hbase) contDiffAt_fst.snd contDiffAt_snd
  | succ n ih =>
    let v := fun y => weightedPartialTree c (k y) (u y) (w y) n
    have he : ContDiffAt ℝ ∞ (Function.uncurry fun y => euler c ∘ v y) (x, 0) :=
      smooth_euler c (fun z : X × (ι → ℝ) => v z.1 z.2) (x, 0) ih
        (weightedPartialTree_zero c (k x) (u x) (w x) n 0)
    simp only [weightedPartialTree]
    refine ih.add (ContDiffAt.sum fun A _ => ?_)
    have hm := smooth_coefficient A (fun y => euler c ∘ v y) x he
    have hprop := (contDiffAt_pi.mp hw A).fun_smul
      (smooth_deDonder (p := fun _ => (1 : ℝ)) contDiffAt_const hm one_ne_zero)
    exact smooth_insertWave A (hk.fun_comp b hbase) (hprop.fun_comp b hbase)
      contDiffAt_fst.snd contDiffAt_snd

/-- The weighted amplitude preserves joint smoothness of its parameters. -/
theorem smooth_weightedTree_at (c : Constants)
    (k : X → ι → Four) (u : X → ι → Mode) (w : X → Finset ι → ℝ)
    (x : X) (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x)
    (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => weightedTree c (k y) (u y) (w y)) x := by
  let n := Fintype.card ι - 3
  let v := fun y => weightedPartialTree c (k y) (u y) (w y) n
  have hv := smooth_weightedPartialTree c k u w x hk hu hw n
  exact smooth_coefficient Finset.univ (fun y => lagrangian c ∘ v y) x
    (smooth_lagrangian c (fun z : X × (ι → ℝ) => v z.1 z.2) (x, 0) hv
      (weightedPartialTree_zero c (k x) (u x) (w x) n 0))

end Smoothness

/-- The weighted amplitude is globally smooth in momenta, modes and weights. -/
theorem smooth_weightedTree (c : Constants) :
    ContDiff ℝ ∞ (fun d : (ι → Four) × (ι → Mode) × (Finset ι → ℝ) =>
      weightedTree c d.1 d.2.1 d.2.2) :=
  contDiff_iff_contDiffAt.mpr fun d =>
    smooth_weightedTree_at c _ _ _ d contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

/-- The original amplitude preserves measurability of momenta and modes. -/
theorem measurable_tree {X : Type} [MeasurableSpace X] (c : Constants)
    {k : X → ι → Four} {u : X → ι → Mode} (hk : Measurable k) (hu : Measurable u) :
    Measurable (fun y => tree c (k y) (u y)) := by
  have hw : Measurable (fun y A => (squareMass (k y) A)⁻¹) :=
    measurable_pi_iff.mpr fun A => ((smooth_squareMass A).continuous.measurable.comp hk).inv
  have hc : Continuous (fun d : (ι → Four) × (ι → Mode) × (Finset ι → ℝ) =>
      weightedTree c d.1 d.2.1 d.2.2) := (smooth_weightedTree c).continuous
  have h := hc.measurable.comp (hk.prodMk (hu.prodMk hw))
  change Measurable (fun y => weightedTree c (k y) (u y) (fun A => (squareMass (k y) A)⁻¹)) at h
  simpa only [weightedTree_inverse_squareMass] using h

/-- The spin basis is measurable on all momenta, including zero. -/
theorem measurable_basisMode (a : Component) : Measurable (fun k : Space3 => basisMode k a) := by
  have hc : ContinuousOn (fun k : Space3 => basisMode k a) {(0 : Space3)}ᶜ := fun _ hk =>
    (smooth_basisMode (show _ ≠ 0 from hk) a).continuousAt.continuousWithinAt
  exact measurable_of_continuousOn_compl_singleton 0 hc

/-- The spin entry is measurable on the full product of shells. -/
theorem measurable_treeEntry (c : Constants) {r s : ℕ} (i : Spins r) (j : Spins s) :
    Measurable (fun z : Shell r × Shell s => treeEntry c z.1 z.2 i j) := by
  apply measurable_tree
  · apply measurable_pi_iff.mpr
    rintro (a | b)
    · have h : Measurable (fun z : Shell r × Shell s => z.1 a) :=
        (measurable_pi_apply a).comp measurable_fst
      exact h.norm.prodMk h
    · have h : Measurable (fun z : Shell r × Shell s => z.2 b) :=
        (measurable_pi_apply b).comp measurable_snd
      exact (h.norm.prodMk h).neg
  · apply measurable_pi_iff.mpr
    rintro (a | b)
    · exact (measurable_basisMode (i a)).comp ((measurable_pi_apply a).comp measurable_fst)
    · exact (measurable_basisMode (j b)).comp ((measurable_pi_apply b).comp measurable_snd)

end QG.Scalar.Scattering
