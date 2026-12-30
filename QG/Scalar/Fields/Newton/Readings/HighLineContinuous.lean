import QG.Scalar.Fields.SplitStress.LabSplitGram
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

/-! Recover continuity of the ordinary line from the joint-core coefficient. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

local notation "Joint[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1

/-- The ordinary vacuum Gram identity transfers continuity of the
joint-core coefficient to its amplitude on the entire time set. -/
theorem high_line_continuous {c : Constants} {I : Set ℝ}
    {B : ℝ → Module.End ℂ (movingEnergyCore Joint[c])} {D : ℝ → Amp}
    (hB : BroadRegular Joint[c] I 1 B)
    (hD : ∀ s ∈ I, Amplitude (D s) ∧
      ∀ X : Spectrum completedHilbert,
        Stone X (fun r => completedSectors.displacement (r • D s)) →
        ∀ v : movingEnergyCore Joint[c], Graph X.operator v.val (B s v).val) :
    ContinuousOn (fun s => ampLp (D s)) I := by
  let vac : movingEnergyCore Joint[c] := ⟨completedSectors.vac,
    (Submodule.mem_iInf _).mpr fun m => (relativeEntry_vacuum_joint_graph completedSectors c.hbar m).1⟩
  have hPair (s : ℝ) (hs : s ∈ I) (u : ℝ) (hu : u ∈ I) :
      ⟪ampLp (D s), ampLp (D u)⟫_ℂ = ⟪(B s vac).val, (B u vac).val⟫_ℂ := by
    obtain ⟨hf, hF⟩ := hD s hs
    obtain ⟨hg, hG⟩ := hD u hu
    obtain ⟨X, hX⟩ := ordinaryStone_exists completedSectors hf
    obtain ⟨Y, hY⟩ := ordinaryStone_exists completedSectors hg
    exact (ampLp_inner hf hg).trans
      (labSplitGram_vacuum completedSectors hf hg hX hY (hF X hX vac) (hG Y hY vac)).symm
  have hDistance (s : ℝ) (hs : s ∈ I) (u : ℝ) (hu : u ∈ I) :
      dist (ampLp (D s)) (ampLp (D u)) = dist (B s vac).val (B u vac).val := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hGram :
        ⟪ampLp (D s) - ampLp (D u), ampLp (D s) - ampLp (D u)⟫_ℂ =
          ⟪(B s vac).val - (B u vac).val, (B s vac).val - (B u vac).val⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right, hPair s hs s hs, hPair s hs u hu,
        hPair u hu s hs, hPair u hu u hu]
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hGram
  intro u hu
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine (tendsto_iff_dist_tendsto_zero.mp (hB.1 vac u hu).tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hDistance s hs u hu).symm

end QG.Scalar.Fields
