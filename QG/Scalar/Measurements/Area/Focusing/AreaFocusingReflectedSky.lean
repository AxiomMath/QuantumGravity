import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRayReflection
import QG.Canonical.Faces

/-! The matched physical sky supplies the regular right affine chart. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

/-- The physical MatchedSky has one reflected C⁵ extension over the
same signed amplitude interval and all nonzero ambient directions. -/
theorem matchedSky_reflected_rays {g : ℝ → Metric4} {tip : Four} {U : ℝ → Rays}
    (hSky : QG.Canonical.AreaSource.MatchedSky g tip U) {b : ℝ} (hb : 0 < b) :
    ∃ β > (0 : ℝ), ∀ δ > (0 : ℝ), δ ≤ β → ∀ (N : Set Space3),
      IsOpen N → N ⊆ {n | 0 < ‖n‖} →
      ContDiffOn ℝ 5
        (focusingRayReflection fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
        ((Ioo (-δ) δ ×ˢ N) ×ˢ Ioo (-b / 6) b) := by
  obtain ⟨E, _, S, h⟩ := hSky
  obtain ⟨β,hβ,hreg,_⟩ := h b hb
  refine ⟨β,hβ,fun δ _ hδ N hN hSubset => ?_⟩
  have hReassoc : ContDiff ℝ 5 (fun p : (ℝ × Space3) × ℝ => (p.1.1,p.1.2,p.2)) :=
    (contDiff_fst.fst).prodMk ((contDiff_fst.snd).prodMk contDiff_snd)
  apply focusingRayReflection_contDiffOn (isOpen_Ioo.prod hN) hb (n := 5) (by decide)
  exact (hreg 5).2.1.comp hReassoc.contDiffOn fun p hp =>
    ⟨⟨(neg_le_neg hδ).trans_lt hp.1.1.1,hp.1.1.2.trans_le hδ⟩,hSubset hp.1.2,hp.2⟩

end QG.Scalar.Laboratory
