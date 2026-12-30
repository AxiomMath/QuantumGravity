import QG.Scalar.Fields.Newton.Cubic.NewtonTrialOpening
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Fields.Returns.Closing.RareReturnWord

/-! Transport of the radial Newton fit to the physical waited column. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord

/-- The assigned energy map identifies the radial comparison norm with the
waited comparison norm in the frame ending at the particle map. -/
theorem newton_exit_radial_norm_eq {c : Constants} {x : Realized c} {F : Factors x}
    (hF : Assigned x F) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {z : Label} {t L : ℝ} (hL : 0 < L) {Y : Amp} {v : x.H.E} {q : ℂ} :
    ‖x.F.free (L*t) (F.radial (newtonParticleEntry F A S B L z S.vac)) -
      q • F.radial (newtonRegularFrame F A S hL (toAmp c Y) v)‖ =
    ‖x.wait (L*t) (newtonUnplaced F A S B L z S.vac) -
      q • F.particle (newtonRegularFrame F A S hL (toAmp c Y) v)‖ := by
  have hMap (u : x.H.E) : x.energyMap (F.particle u) = F.radial u := by
    rw [hF.1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hEntry : newtonUnplaced F A S B L z S.vac =
      F.particle (newtonParticleEntry F A S B L z S.vac) := rfl
  symm
  exact (x.energyMap.norm_map _).symm.trans (by
    simp only [map_sub, map_smul, energyMap_wait, hEntry, hMap])

/-- The launched fit and radial fit control the physical waited column,
with the remaining discrepancy given by the final placement. -/
theorem newton_exit_transport {c : Constants} {x : Realized c} {F : Factors x}
    (hF : Assigned x F) (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {z : Label} {t L δ : ℝ} (hL : 0 < L) (hδ : δ ≤ 1) {Y : Amp} {v : x.H.E} {q : ℂ}
    (hq : ‖q‖ = 1) (hLaunch : ‖launch w z L - newtonUnplaced F A S B L z S.vac‖ ≤ δ)
    (hRad : ‖x.F.free (L*t) (F.radial (newtonParticleEntry F A S B L z S.vac)) -
      q • F.radial (newtonRegularFrame F A S hL (toAmp c Y) v)‖ ≤ δ) :
    let u := S.scaling L (S.displacement (L • responseLargeKickCenterLabel A hL (toAmp c Y)) v)
    ‖v‖ ≤ 2 ∧ ‖x.wait (L*t) (launch w z L) - q • x.J u‖ ≤ 2*δ + ‖newtonPlacement F u - u‖ := by
  intro u
  let U := x.wait (L*t)
  let a := newtonUnplaced F A S B L z S.vac
  let r := F.particle (newtonRegularFrame F A S hL (toAmp c Y) v)
  have hFit : ‖U a - q • r‖ ≤ δ := (newton_exit_radial_norm_eq hF A S B hL).symm.trans_le hRad
  have ha : ‖U a‖ = 1 := by
    simpa only [U, a, LinearIsometryEquiv.norm_map] using S.vac_norm
  have hr : ‖q • r‖ = ‖v‖ := by
    simp only [r, norm_smul, hq, one_mul, LinearIsometryEquiv.norm_map]
  have hv : ‖v‖ ≤ 2 := by
    have hNorm := norm_le_insert' (q • r) (U a)
    rw [hr, norm_sub_rev, ha] at hNorm
    linarith only [hNorm, hFit, hδ]
  have hPlace : ‖q • r - q • x.J u‖ = ‖newtonPlacement F u - u‖ := by
    rw [← smul_sub, norm_smul, hq, one_mul, norm_sub_rev]
    exact newton_placement_difference hF u
  refine ⟨hv, ?_⟩
  change ‖U (launch w z L) - q • x.J u‖ ≤ _
  calc
    _ ≤ ‖U (launch w z L) - U a‖ + (‖U a - q • r‖ + ‖q • r - q • x.J u‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ _ := by
      rw [← map_sub, U.norm_map, hPlace]
      change ‖launch w z L - a‖ ≤ δ at hLaunch
      linarith only [hLaunch, hFit]

end QG.Scalar.Laboratory
