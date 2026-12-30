import QG.Scalar.Scattering.LateTime.Waves.LateGapEntry
import QG.Scalar.Scattering.LateTime.Waves.LateGapPlane
import QG.Scalar.Scattering.LateTime.Waves.LateTreeProfile
import QG.Scalar.Scattering.LateTime.Waves.LateShearJet
import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet

/-! The inverse frequency gap and the parent screen of the uncut
chronological row. Both costs are uniform over the component labels. -/

noncomputable section
open Set ContinuousLinearMap

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests Fields

open private lateGapShell_gap_lip from QG.Scalar.Scattering.LateTime.Waves.LateGapShell
open private lateShear_const lateShear_screen from QG.Scalar.Scattering.LateTime.Waves.LateShearJet
open private lateOrdinary_ofReal_fderiv_norm lateOrdinary_comp_norm
  from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet

private theorem lateGap_inverse {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (p : Space3 × Space3)
    (h : δ ≤ rareSplitGap p) (hp : ∀ i, ‖planeTriple p i‖ ∈ Icc δ 2) :
    LateLabJet (fun q => (rareSplitGap q : ℂ)⁻¹) p (4/δ^2) := by
  have hne : rareSplitGap p ≠ 0 := (hδ.1.trans_le h).ne'
  have hp₁ : p.1 ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hp 0).1)
  have hp₂ : p.2 ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hp 1).1)
  have hp₃ : p.1 + p.2 ≠ 0 := by
    apply norm_pos_iff.mp
    rw [← norm_neg, neg_add]
    exact hδ.1.trans_le (hp 2).1
  have hs : ContDiffAt ℝ 1 rareSplitGap p := by
    unfold rareSplitGap
    exact ((contDiffAt_fst.norm ℝ hp₁).add (contDiffAt_snd.norm ℝ hp₂)).sub
      ((contDiffAt_fst.add contDiffAt_snd).norm ℝ hp₃)
  have hl : LipschitzWith 4 rareSplitGap := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    rw [Real.dist_eq,dist_eq_norm]
    simpa using lateGapShell_gap_lip q r
  have hd : ‖fderiv ℝ rareSplitGap p‖ ≤ 4 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := p) hl
  have hi : ‖fderiv ℝ (fun t : ℝ => t⁻¹) (rareSplitGap p)‖ ≤ 1/δ^2 := by
    rw [fderiv_inv, ContinuousLinearMap.norm_toSpanSingleton, norm_neg, Real.norm_eq_abs,
      abs_inv, abs_pow,abs_of_nonneg (hδ.1.le.trans h), one_div]
    exact inv_anti₀ (pow_pos hδ.1 _) (pow_le_pow_left₀ hδ.1.le h _)
  simp_rw [← Complex.ofReal_inv]
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.fun_comp p (hs.inv hne),?_,?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (hδ.1.le.trans h)]
    refine (inv_anti₀ hδ.1 h).trans ?_
    rw [inv_eq_one_div]
    exact div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ.1 _)
      (pow_le_of_le_one hδ.1.le hδ.2 (by decide : 2 ≠ 0))
  rw [lateOrdinary_ofReal_fderiv_norm (f := fun q => (rareSplitGap q)⁻¹)
    (z := p) ((hs.inv hne).differentiableAt one_ne_zero)]
  exact (lateOrdinary_comp_norm (hasFDerivAt_inv hne).differentiableAt
    (hs.differentiableAt one_ne_zero) hi hd).trans_eq (by ring)

/-- Pass from the physical numerator to the divided, screened plane
entry. We use the same lower bound for the momentum legs and gap. -/
theorem late_gap_jet (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p : Space3 × Space3,
      (∀ i, ‖planeTriple p i‖ ∈ Icc δ 2) → δ ≤ rareSplitGap p → ∀ x y d,
      LateLabJet (fastTreeGap c x y d) p (C / δ^7) := by
  obtain ⟨A,hA,hV⟩ := late_gap_plane c
  obtain ⟨B,hB,hS⟩ := lateShear_screen
  refine ⟨32 * ‖(c.hbar : ℂ)⁻¹‖ * Fintype.card Component * A * B, by positivity, ?_⟩
  intro δ hδ p hp h x y d
  let L := fst ℝ Space3 Space3 + snd ℝ Space3 Space3
  have hL : ‖L‖ ≤ 2 := by
    apply opNorm_le_bound _ (by norm_num)
    intro q
    change ‖q.1 + q.2‖ ≤ _
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (norm_fst_le q) (norm_snd_le q))
  have hP : δ ≤ ‖L p‖ := by
    change δ ≤ ‖p.1 + p.2‖
    rw [← norm_neg,neg_add]
    exact (hp 2).1
  let F (t : Component) (q : Space3 × Space3) :=
    (relativeEntry_wickShell_physicalVertex c x y t (wickVertexPlane q) /
      (rareSplitGap q : ℂ)) * screenCoordinate d (q.1+q.2) t
  have hF (t : Component) : LateLabJet (F t) p (2*(2*(A/δ^4)*(4/δ^2))*(B/δ)) := by
    unfold F
    simp only [div_eq_mul_inv (G := ℂ)]
    exact ((hV δ hδ p hp x y t).mul (lateGap_inverse hδ p h hp)).mul (hS δ hδ p L hL hP d t)
  exact ((lateShear_const p (c.hbar : ℂ)⁻¹ le_rfl).mul (LateLabJet.sum hF)).mono
    (le_of_eq (by ring))

/-- One price controls all finite prefixes and both colours on the
registered schedule. -/
theorem late_gap_row {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} (hs : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ I j,
      LateTreeRow ((FastTreeVertex.gap I).kernel c (lateShear c).cut
        (datedGapCut c W j₀ w.d) j) δ (C / δ ^ 18) := by
  obtain ⟨C,hC,h⟩ := late_gap_entry_of_jet hs (late_gap_jet c)
  exact ⟨C,hC,fun δ hδ I j =>
    ⟨fun x y d => (h δ hδ I j x y d).1,
      fun x y d => (h δ hδ I j x y d).2.1,fun x y d => (h δ hδ I j x y d).2.2⟩⟩

end QG.Scalar.Scattering
