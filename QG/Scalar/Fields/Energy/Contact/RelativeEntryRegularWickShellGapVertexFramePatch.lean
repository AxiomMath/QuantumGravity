import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexFrame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth patch factors and the uniform frame price on rescaled cubes. -/

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel

open private wickVertexAffineChart_bound from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCosine

set_option maxHeartbeats 1000000

/-- A fixed cutoff on a normalized ring, supported inside the pole chart.
A physical ring uses a dilation of this same template. -/
structure WickVertexFramePatch where
  center : Space3
  pole : Space3
  bump : ContDiffBump center
  transverse : ∀ k ∈ closedBall center bump.rOut, k ≠ 0 ∧ wickVertexFramePole pole k ≠ 0

/-- A scalar slot uses the patch alone. A tensor slot uses its real Cartesian
polarization entry, multiplied by the patch. -/
def WickVertexFramePatch.entry (P : WickVertexFramePatch)
    (b : Option (Bool × (Axis × Axis))) (k : Space3) : ℝ :=
  P.bump k * (match b with
    | none => 1
    | some (spin, ij) => wickVertexFrameEntry P.pole spin ij k)

theorem WickVertexFramePatch.entry_smooth (P : WickVertexFramePatch)
    (b : Option (Bool × (Axis × Axis))) : ContDiff ℝ ∞ (P.entry b) := by
  cases b with
  | none =>
      change ContDiff ℝ ∞ (fun k => P.bump k * (1 : ℝ))
      exact P.bump.contDiff.mul contDiff_const
  | some b =>
      apply contDiff_iff_contDiffAt.mpr
      intro k
      by_cases h : k ∈ tsupport (P.bump : Space3 → ℝ)
      · rw [P.bump.tsupport_eq] at h
        obtain ⟨hk, hp⟩ := P.transverse k h
        exact P.bump.contDiff.contDiffAt.mul (wickVertexFrameEntry_smooth P.pole b.1 b.2 hk hp)
      · have hnb : (tsupport (P.bump : Space3 → ℝ))ᶜ ∈ 𝓝 k :=
          (show IsClosed (tsupport (P.bump : Space3 → ℝ)) from isClosed_closure).isOpen_compl.mem_nhds h
        have heq : P.entry (some b) =ᶠ[𝓝 k] fun _ => 0 := by
          filter_upwards [hnb] with y hy
          simp [WickVertexFramePatch.entry, image_eq_zero_of_notMem_tsupport hy]
        exact contDiffAt_const.congr_of_eventuallyEq heq

/-- On the patch core the component is the uncut frame entry at the physical
momentum. The stretch from the normalized ring to a dyadic ring only changes
the cutoff's argument. -/
theorem WickVertexFramePatch.entry_eq_on_core (P : WickVertexFramePatch)
    (b : Option (Bool × (Axis × Axis))) {k : Space3} (hk : k ∈ closedBall P.center P.bump.rIn)
    {s : ℝ} (hs : 0 < s) :
    P.entry b k = (match b with
      | none => 1
      | some (spin, ij) => wickVertexFrameEntry P.pole spin ij (s • k)) := by
  cases b with
  | none => simp [WickVertexFramePatch.entry, P.bump.one_of_mem_closedBall hk]
  | some b =>
      simp [WickVertexFramePatch.entry, P.bump.one_of_mem_closedBall hk,
        wickVertexFrameEntry_scale P.pole k b.1 b.2 hs]

/-- The real frame and annular patch multiplier for the three independent
momenta in normalized template coordinates. -/
def wickVertexFrameMultiplier (P : Fin 3 → WickVertexFramePatch)
    (b : Fin 3 → Option (Bool × (Axis × Axis))) (q : WickVertexMomenta) : ℝ :=
  ∏ j, (P j).entry (b j) (wickVertexMomenta q j)

private theorem wickVertexFrameMultiplier_smooth (P : Fin 3 → WickVertexFramePatch)
    (b : Fin 3 → Option (Bool × (Axis × Axis))) :
    ContDiff ℝ ∞ (wickVertexFrameMultiplier P b) := by
  have h (j : Fin 3) : ContDiff ℝ ∞ (fun q => (P j).entry (b j) (wickVertexMomenta q j)) := by
    apply ((P j).entry_smooth (b j)).comp
    fin_cases j <;> first | exact contDiff_fst | exact contDiff_fst.comp contDiff_snd |
      exact contDiff_snd.comp contDiff_snd
  unfold wickVertexFrameMultiplier
  simp only [Fin.prod_univ_three]
  exact ((h 0).mul (h 1)).mul (h 2)

/-- The normalized cube has derivative cost independent of the dyadic leg
scales. The two norm bounds are for the chart after each leg is rescaled to
its template ring. The fixed patch triple and derivative order determine the
constant, uniformly over bounded affine charts. -/
theorem wickVertexFrameMultiplier_cubeJets (P : Fin 3 → WickVertexFramePatch)
    (b : Fin 3 → Option (Bool × (Axis × Axis))) {D : ℝ} (hD : 1 ≤ D) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (q₀ : WickVertexMomenta) (L : (Fin 9 → ℝ) →L[ℝ] WickVertexMomenta),
        ‖q₀‖ ≤ D → ‖L‖ ≤ D →
        let g := fun x => wickVertexFrameMultiplier P b (q₀ + L x)
        ContDiff ℝ ∞ g ∧
          ∀ i ≤ N, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) → ‖iteratedFDeriv ℝ i g x‖ ≤ A := by
  have hF := wickVertexFrameMultiplier_smooth P b
  obtain ⟨J, hJ, hJF⟩ := relativeEntry_wickShell_compactJet_bound
    (isCompact_closedBall (0 : WickVertexMomenta) (2 * D))
    (fun _ _ => hF.contDiffAt) N
  refine ⟨(Nat.factorial N : ℝ) * J * D^N, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) hJ)
      (one_le_pow₀ hD)
  intro q₀ L hq hL g
  let χ := fun x : Fin 9 → ℝ => q₀ + L x
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.add L.contDiff
  refine ⟨hF.comp hχ, ?_⟩
  intro i hi x hx
  have hxnorm : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx j).1]
    exact (hx j).2
  have hχx : χ x ∈ closedBall (0 : WickVertexMomenta) (2 * D) := by
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖χ x‖ ≤ ‖q₀‖ + ‖L x‖ := norm_add_le _ _
      _ ≤ D + D * 1 := add_le_add hq ((L.le_opNorm x).trans
        (mul_le_mul hL hxnorm (norm_nonneg _) ((zero_le_one : 0 ≤ (1 : ℝ)).trans hD)))
      _ = 2 * D := by ring
  have hDeriv := relativeEntry_wickShell_comp_bound (hχ.of_le (by simp)).contDiffAt
    (hF.of_le (by simp)).contDiffAt (m := i) (fun j hj => hJF j (hj.trans hi) (χ x) hχx)
    (fun j hj _ => wickVertexAffineChart_bound q₀ L hD hL hj x)
  exact hDeriv.trans (by gcongr)

end QG.Scalar.Fields
