import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedStrongStage
import QG.Scalar.Geometry.MassVariation.MassRayEntrancePhysicalGerm
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

/-! Joint evaluation of the original selected solve on scalar planes. -/

noncomputable section
open Set Metric
open scoped BoundedContinuousFunction ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow (Phase coordinates)

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The unweighted Dirichlet evaluation is jointly differentiable on a
finite-dimensional parameter plane and physical space, at every order
available from the stored spatial derivatives. -/
theorem dirichletValue_contDiffOn_plane_space [FiniteDimensional ℝ X]
    (n : ℕ) {I : Set X} (hI : IsOpen I) {s : ℕ} (hs : n ≤ s)
    {f : X → ScalarCompletion (s+2)} (hf : ContDiffOn ℝ n f I) :
    ContDiffOn ℝ n (fun p : X × Space3 => dirichletValue s (f p.1) p.2)
      (I ×ˢ (univ : Set Space3)) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (((dirichletValue s).continuous.comp_continuousOn hf.continuousOn).comp
      continuous_fst.continuousOn (fun _ hp => hp.1)).eval continuous_snd.continuousOn
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      let b := Module.finBasis ℝ X
      let c := Module.finBasis ℝ Space3
      let B := b.prod c
      have hCast : ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 := Nat.cast_succ n
      have hs' : n ≤ s := Nat.le_of_succ_le_succ hs
      have hf' := hf.of_le (show (n : ℕ∞ω) ≤ (n+1 : ℕ) from by exact_mod_cast Nat.le_succ n)
      have hDf : ContDiffOn ℝ n (fderiv ℝ f) I :=
        hf.fderiv_of_isOpen hI (by rw [hCast])
      refine contDiffOn_of_basis_directions B (hI.prod isOpen_univ) ?_
      intro i
      rcases i with i | j
      · let w := b i
        let df (x : X) := fderiv ℝ f x w
        have hdf : ContDiffOn ℝ n df I := hDf.clm_apply contDiffOn_const
        have hB : B (Sum.inl i) = (w, 0) :=
          Prod.ext (b.prod_apply_inl_fst c i) (b.prod_apply_inl_snd c i)
        refine ⟨_, ih (hs'.trans (Nat.le_succ s)) hdf, ?_⟩
        rintro ⟨x, r⟩ hx
        let ev := BoundedContinuousFunction.evalCLM ℝ r ∘L dirichletValue (s+1)
        have hfx := ((hf.contDiffAt (hI.mem_nhds hx.1)).differentiableAt
          (by exact_mod_cast Nat.succ_ne_zero n)).hasFDerivAt
        have hLine := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
        have h := ev.hasFDerivAt.comp_hasDerivAt 0 (hfx.comp_hasDerivAt_of_eq 0 hLine (by simp))
        simpa only [hB, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, one_smul,
          Function.comp_def, ev, df, ContinuousLinearMap.comp_apply,
          BoundedContinuousFunction.evalCLM_apply] using h
      · let w := c j
        let g (p : X × Space3) :=
          ∑ i : Axis, dirichletValue s (dirichletDeriv (s+2) i (f p.1)) p.2 * w i
        have hB : B (Sum.inr j) = (0, w) :=
          Prod.ext (b.prod_apply_inr_fst c j) (b.prod_apply_inr_snd c j)
        refine ⟨g, ContDiffOn.sum (fun i _ => ?_), ?_⟩
        · exact (ih hs' ((dirichletDeriv (s+2) i).contDiff.comp_contDiffOn hf')).mul contDiffOn_const
        · rintro ⟨x, r⟩ _
          have hF : DifferentiableAt ℝ (⇑(dirichletValue (s+1) (f x))) r :=
            (scalarDerivativeBCF_contDiff (dirichletForget (by omega) (f x))).differentiable
              one_ne_zero r
          have hLine := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add r
          have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
          have he : fderiv ℝ (⇑(dirichletValue (s+1) (f x))) r w = g (x,r) := by
            rw [fderiv_partialD]
            simp only [g, sum_apply, smul_apply, dirichletValue_partialD, smul_eq_mul]
            rfl
          simpa only [hB, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, one_smul,
            Function.comp_def, he] using h

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A smooth parameter plane in the order-six coordinates gives absolute
Dirichlet representatives for the actual selected auxiliary fields. The
radius is independent of the plane, once the entrance and order are fixed. -/
theorem continuation_selected_scalar_plane_dirichlet
    (A : Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ)
    {d : ℝ} (hd : 0 < d) {C : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d C (A.solve t)) :
    ∃ r > (0 : ℝ), r ≤ d ∧
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        {I : Set X} (Y : X → Amp),
      (∀ u ∈ I, SmoothEnergy (Y u) ∧ ScalarOnly (Y u) ∧ xNorm 6 (Y u - A.y t) < r) →
      ContDiffOn ℝ n (fun u => coordinates 6 (Y u)) I →
      ∃ W : X → AuxiliarySlot → ScalarCompletion 6,
        ContDiffOn ℝ n W I ∧ ∀ u ∈ I, ∀ q x,
          auxiliarySlot (A.solve t (Y u)) q x = dirichletValue 4 (W u q) x := by
  obtain ⟨r, hr, _, Z, _, hZ, _, hRep⟩ :=
    continuation_selected_scalar_strong_ball A t n hd chart
  obtain ⟨W₀, hW₀⟩ := continuation_centre_auxiliary_dirichletValue A t
  refine ⟨min r d, lt_min hr hd, min_le_right _ _, ?_⟩
  intro X _ _ _ I Y hY hCoord
  let p (u : X) := coordinates 6 (Y u) - coordinates 6 (A.y t)
  have hp : MapsTo p I (ball 0 r) := by
    intro u hu
    obtain ⟨hSmooth, _, hNear⟩ := hY u hu
    rw [mem_ball, dist_zero_right]
    change ‖coordinates 6 (Y u) - coordinates 6 (A.y t)‖ < r
    rw [← coordinates_sub (hSmooth 6) ((A.lift t).2.1 6)]
    exact (coordinates_norm_le_xNorm (x_sub (hSmooth 6) ((A.lift t).2.1 6))).trans_lt
      (hNear.trans_le (min_le_left _ _))
  refine ⟨fun u => W₀ + Z (p u), contDiffOn_const.add (hZ.comp (hCoord.sub contDiffOn_const) hp),
    fun u hu q x => ?_⟩
  obtain ⟨hSmooth, hScalar, hNear⟩ := hY u hu
  have he := hRep (Y u) hSmooth hScalar (hNear.trans_le (min_le_left _ _))
  change phaseSixAuxiliary (A.a t) (p u, Z (p u)) = A.solve t (Y u) at he
  rw [← he, phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
  change auxiliarySlot (A.a t) q x + dirichletValue 4 (Z (p u) q) x =
    dirichletValue 4 (W₀ q + Z (p u) q) x
  rw [map_add, BoundedContinuousFunction.add_apply, hW₀]

end QG.Scalar.Geometry.Dirichlet
