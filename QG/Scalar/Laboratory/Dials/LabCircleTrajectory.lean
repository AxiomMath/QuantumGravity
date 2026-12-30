import QG.Scalar.Laboratory.Dials.LabCircle
import QG.Canonical.Passage
import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! The bounded physical comparison along each shifted clock pulse. -/

noncomputable section
open Filter
open scoped NNReal Topology
namespace QG.Scalar.Laboratory
open ScalarModel Boson
open ScalarModel.Lab (Ordinary Means Step)

/-- All offsets have one common strongly continuous unitary trajectory
and solve the frozen physical comparison equation through both ends of
the active interval. -/
theorem exists_labCircleTrajectory {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
    {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (C : Canonical.Timing.Circle D S ε y g t) (hS : 0 < S) :
    Nonempty (Canonical.Timing.Trajectory C) := by
  let K (t : ℝ) := (-Complex.I) • C.B t
  have hk (t : ℝ) : (K t).adjoint = - K t := by
    change star ((-Complex.I) • C.B t) = -((-Complex.I) • C.B t)
    simp [star_smul, Complex.conj_I, (C.regular.2 t).star_eq]
  have hc : Continuous K := by
    change Continuous (fun t => (-Complex.I) • C.B t)
    exact (continuous_const (y := (-Complex.I : ℂ))).smul (C.regular.1 0).continuous
  have hv (v : x.H.E) : Continuous (fun t => K t v) :=
    ((ContinuousLinearMap.apply ℂ x.H.E v).continuous.comp hc)
  have hb (a b : ℝ) : ∃ M : ℝ≥0, ∀ t ∈ Set.Icc a b, ‖K t‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hc.continuousOn
    exact ⟨⟨max M 0, le_max_right _ _⟩, fun s hs => (hM s hs).trans (le_max_left _ _)⟩
  obtain ⟨U, _, hU⟩ := Fields.exists_strongUnitaryEvolution K hk hv hb 0
  let F (θ a : ℝ) := (U (-1+θ)).symm.trans (U (a/S+θ))
  refine ⟨⟨F, ?_, ?_, ?_⟩⟩
  · intro θ _ v
    change U ((-S)/S+θ) ((U (-1+θ)).symm v) = v
    rw [neg_div, div_self hS.ne', LinearIsometryEquiv.apply_symm_apply]
  · intro v
    rw [continuous_iff_continuousAt]
    intro z
    have hTraj (u : x.H.E) : Continuous (fun s => U s u) :=
      continuous_iff_continuousAt.mpr (fun s => (hU s u).continuousAt)
    have hInv : Continuous (fun s => (U s).symm v) :=
      continuous_iff_continuousAt.mpr fun s =>
        (Fields.inverse_unitary_column_deriv
          (fun u => (hTraj u).continuousAt) (hU s ((U s).symm v))
          (hasDerivAt_const s v)).continuousAt
    have hθ : Continuous (fun z : ℝ × ℝ => -1 + z.1) := by fun_prop
    have ha : Continuous (fun z : ℝ × ℝ => z.2/S + z.1) := by fun_prop
    change Tendsto (fun w => U (w.2/S+w.1) ((U (-1+w.1)).symm v)) (𝓝 z)
      (𝓝 (U (z.2/S+z.1) ((U (-1+z.1)).symm v)))
    exact unitary_tendsto_apply (fun u => ((hTraj u).comp ha).continuousAt)
      ((hInv.comp hθ).continuousAt)
  · intro θ _ a _ v
    have hArg : HasDerivAt (fun b : ℝ => b/S+θ) S⁻¹ a := by
      simpa only [id_eq, one_div] using ((hasDerivAt_id a).div_const S).add_const θ
    have hd := (hU (a/S+θ) ((U (-1+θ)).symm v)).scomp a hArg
    change HasDerivAt (fun b => U (b/S+θ) ((U (-1+θ)).symm v))
      ((-Complex.I / (S : ℂ)) • C.B (a/S+θ) (U (a/S+θ) ((U (-1+θ)).symm v))) a
    simp only [Function.comp_def, K, smul_apply, ← Complex.coe_smul, smul_smul,
      Complex.ofReal_inv, mul_comm _ (-Complex.I), div_eq_mul_inv] at hd ⊢
    exact hd

end QG.Scalar.Laboratory
