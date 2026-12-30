import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth
import QG.Scalar.Scattering.PhaseSpace.Rest

noncomputable section
open Set Metric
open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

private theorem compact_finite_family_bound {I X V : Type} [Finite I] [TopologicalSpace X]
    [NormedAddCommGroup V] {K : Set X} (hK : IsCompact K) (f : I → X → V)
    (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ K → ‖f i x‖ ≤ C := by
  classical
  choose D hD using fun i => hK.exists_bound_of_continuousOn (hf i)
  obtain ⟨C, hC⟩ := (finite_range D).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun i x hx => ?_⟩
  exact (hD i x hx).trans ((hC ⟨i, rfl⟩).trans (le_max_right _ _))

private theorem norm_opposite_slot (m : ℝ) (hm : 0 < m) (u : Angle) (a : Fin 2) :
    ‖opposite m u.val a‖ = m / 2 := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  fin_cases a <;>
    simp [opposite, norm_smul, Real.norm_eq_abs, hu, abs_of_nonneg hm.le]

/-- Uniform bounds on the signed null legs and every polarization at a fixed
positive rest mass. -/
theorem opposite_modes_bound (m : ℝ) (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u v : Angle) (i j : Spins 2),
      let p := opposite m u.val
      let q := opposite m v.val
      ‖signedLegs p q‖ ≤ B ∧
        ‖(Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b)) :
          PairIndex 2 2 → Mode)‖ ≤ B := by
  have hcts (a : Component) :
      ContinuousOn (fun p : Space3 => basisMode p a) (sphere 0 (m / 2)) := by
    intro p hp
    have hn := mem_sphere_zero_iff_norm.mp hp
    have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (half_pos hm).ne')
    exact (smooth_basisMode hp₀ a).continuousAt.continuousWithinAt
  obtain ⟨C, _, hC⟩ := compact_finite_family_bound (isCompact_sphere (0 : Space3) (m / 2))
    (fun (a : Component) p => basisMode p a) hcts
  let B := max (m / 2) C
  have hB : 0 ≤ B := (half_pos hm).le.trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro u v i j p q
  have hn (w : Space3) : ‖nullVec w‖ = ‖w‖ := by
    simp [nullVec, Prod.norm_def]
  constructor
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    rintro (a | b)
    · simpa only [signedLegs, Sum.elim_inl, Function.comp_apply, hn, p, norm_opposite_slot m hm]
        using (le_max_left (m / 2) C)
    · simpa only [signedLegs, Sum.elim_inr, norm_neg, hn, q, norm_opposite_slot m hm]
        using (le_max_left (m / 2) C)
  · apply (pi_norm_le_iff_of_nonneg hB).mpr
    rintro (a | b)
    · exact (hC (i a) (p a) (mem_sphere_zero_iff_norm.mpr (norm_opposite_slot m hm u a))).trans
        (le_max_right _ _)
    · exact (hC (j b) (q b) (mem_sphere_zero_iff_norm.mpr (norm_opposite_slot m hm v b))).trans
        (le_max_right _ _)

/-- The unpropagated Euler source has a uniform bound on bounded leg and
mode lists. The compactness argument does not require a virtuality gap. -/
theorem pair_source_bound (c : Constants) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : PairIndex 2 2 → Four) (u : PairIndex 2 2 → Mode),
      ‖k‖ ≤ B → ‖u‖ ≤ B → ∀ A : Finset (PairIndex 2 2),
      ‖deDonder 1 (coefficient A (euler c ∘ partialTree c k u 0))‖ ≤ C := by
  let : ProperSpace CTensor := FiniteDimensional.proper ℂ CTensor
  let K := (PairIndex 2 2 → Four) × (PairIndex 2 2 → Mode)
  let : ProperSpace K := by dsimp [K]; infer_instance
  let f (A : Finset (PairIndex 2 2)) (x : K) :=
    deDonder 1 (coefficient A (euler c ∘ partialTree c x.1 x.2 0))
  have hc (A : Finset (PairIndex 2 2)) (x : K) : ContDiffAt ℝ ∞ (f A) x := by
    have ht := smooth_partialTree c (fun y : K => y.1) (fun y : K => y.2) x
      contDiffAt_fst contDiffAt_snd 0 (fun _ hA hA' => False.elim (by omega))
    have he := smooth_euler c
      (fun y : K × (PairIndex 2 2 → ℝ) => partialTree c y.1.1 y.1.2 0 y.2) (x, 0) ht
      (partialTree_zero c x.1 x.2 0 0)
    have hcoeff := smooth_coefficient A (fun y : K => euler c ∘ partialTree c y.1 y.2 0) x he
    exact smooth_deDonder (p := fun _ => (1 : ℝ)) contDiffAt_const hcoeff one_ne_zero
  obtain ⟨C, hC₀, hC⟩ := compact_finite_family_bound
    (isCompact_closedBall (0 : K) B) f (fun A x _ => (hc A x).continuousAt.continuousWithinAt)
  refine ⟨C, hC₀, fun k u hk hu A => hC A (k, u) (mem_closedBall_zero_iff.mpr ?_)⟩
  exact max_le hk hu

end QG.Scalar.Scattering
