import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedPlacement
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardPhase
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickCentre
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadRun
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.Shifts.PlacedHistory

/-! Broad comparison of a signed physical wait in the two fitted cut frames. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open private broadComparison_phase from QG.Scalar.Dynamics.Einstein.Response.ResponseBroadRun
open private placedExit_wait from QG.Scalar.Dynamics.Radiation.Shifts.PlacedHistory

set_option autoImplicit false

/-- Combine the regular and radial transfers in the fitted frames, including
the placement at each end and the relative scalar phase of the two cuts. -/
theorem response_broad_wait {c : Constants} {x : Realized c} (w : Field x)
    {f : Factors x} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (ha : Assigned x f) (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → pulsePrefix f v = v)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (T : ℝ) {y z a g p q : ℕ → Amp} :
    let Y := fun n => (scaleKickForm A (L n) (toAmp c (y n))).action S B (-1/c.hbar)
    let Z := fun n => (scaleKickForm A (L n) (toAmp c (z n))).action S B (-1/c.hbar)
    (∀ᶠ n in atTop, Amplitude (toAmp c (y n))) →
    (∀ᶠ n in atTop, Amplitude (toAmp c (z n))) →
    (∀ᶠ n in atTop, pulseLabFrame x S (L n) (L n • scaleKickCentre A (L n) (toAmp c (y n))) =
      pulseLabFrame x S (L n) (a n)) →
    (∀ᶠ n in atTop, pulseLabFrame x S (L n) (L n • scaleKickCentre A (L n) (toAmp c (z n))) =
      pulseLabFrame x S (L n) (g n)) →
    BroadCentre c L a → BroadCentre c L g →
    BroadComparison x L Y Y →
    BroadComparison x L (fun n => (Z n).symm) (fun n => (Z n).symm) →
    BroadTransfer x S L a p (fun _ => f.regular) →
    BroadTransfer x S L p q (fun n => pulseRadialWait f (L n*T)) →
    BroadTransfer x S L q g (fun _ => f.regular.symm) →
    ∃ V, BroadComparison x L (fun n => cutWait w (L n) T (y n) (z n)) V := by
  intro Y Z hy hz hFrameA hFrameG hA hG hY hZ hRegular hRadial hReturn
  classical
  let P := (pulsePrefix f).trans f.regular
  let entry (n : ℕ) := ((Y n).trans (pulseLabFrame x S (L n) (a n))).trans P
  let exit (n : ℕ) := ((Z n).trans (pulseLabFrame x S (L n) (g n))).trans P
  let K (n : ℕ) := ((entry n).trans (pulseRadialWait f (L n*T))).trans (exit n).symm
  have hFixInv (v : x.H.E) (hv : QG.Scalar.Integration.SquareCap x r v) : (pulsePrefix f).symm v = v :=
    (pulsePrefix f).symm_apply_eq.mpr (hFix v hv).symm
  obtain ⟨hPrefix, hPrefixInv⟩ := pulsePrefix_graph hBounds
  have hBefore := BroadTransfer.square S hF hPrefix hr hFix hL hA
  have hAfter := BroadTransfer.square S hF hPrefixInv hr hFixInv hL hG
  obtain ⟨V, hV⟩ :=
    ((hBefore.trans hL hRegular).trans hL hRadial).trans hL (hReturn.trans hL hAfter)
  have hCore := BroadComparison.trans hL (BroadComparison.trans hL hY hV) hZ
  have hK : BroadComparison x L K (fun n => ((Y n).trans (V n)).trans (Z n).symm) := by
    refine hCore.congr (Eventually.of_forall fun n v => ?_) (Eventually.of_forall fun _ _ => rfl)
    simp only [K, entry, exit, P, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans]
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hFrame {l : ℝ} (hl : 0 < l) {u : Amp} (hu : Amplitude (toAmp c u)) :
      ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ v : x.H.E, cutFrame w l u v = ω • f.particle
        (P (pulseLabFrame x S l (l • scaleKickCentre A l (toAmp c u))
          ((scaleKickForm A l (toAmp c u)).action S B (-1/c.hbar) v))) := by
    obtain ⟨_, ω, hω, hCut⟩ := cutFrame_displacement w hx hF hl hu
    refine ⟨ω, hω, fun v => ?_⟩
    calc
      cutFrame w l u v = x.J (x.J.symm (cutFrame w l u v)) := (x.J.apply_symm_apply _).symm
      _ = _ := by
        rw [hCut v, map_smul, ha.2.1]
        simp only [Factors.finalMap, P, pulsePrefix, pulseLabFrame, hScale, scaleKickCentre,
          scaleKickForm, dite_eq_left hl, LinearIsometryEquiv.trans_apply]
  have hPhase : ∀ᶠ n in atTop, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ v : x.H.E,
      cutWait w (L n) T (y n) (z n) v = ω • K n v := by
    filter_upwards [hL.eventually_gt_atTop 0, hy, hz, hFrameA, hFrameG]
      with n hl hy' hz' hFrameA' hFrameG'
    obtain ⟨ω, hω, hYPhase⟩ := hFrame hl hy'
    obtain ⟨η, hη, hZPhase⟩ := hFrame hl hz'
    have hEntry (v : x.H.E) : cutFrame w (L n) (y n) v = ω • f.particle (entry n v) := by
      simpa only [hFrameA', entry, LinearIsometryEquiv.trans_apply] using hYPhase v
    have hExit (v : x.H.E) : cutFrame w (L n) (z n) v = η • f.particle (exit n v) := by
      simpa only [hFrameG', exit, LinearIsometryEquiv.trans_apply] using hZPhase v
    have hη₀ : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
    refine ⟨ω / η, by rw [norm_div, hω, hη, div_one], fun v => ?_⟩
    apply (cutFrame w (L n) (z n)).injective
    calc
      _ = ω • f.particle (pulseRadialWait f (L n*T) (entry n v)) := by
        simp only [cutWait, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
          hEntry, map_smul, placedExit_wait ha]
      _ = _ := by
        rw [map_smul, hExit, smul_smul, div_mul_cancel₀ _ hη₀]
        simp only [K, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  let phase (n : ℕ) : {ω : ℂ // ‖ω‖ = 1} :=
    if hn : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ v : x.H.E,
        cutWait w (L n) T (y n) (z n) v = ω • K n v
    then ⟨hn.choose, hn.choose_spec.1⟩ else ⟨1, norm_one⟩
  let Φ (n : ℕ) := phasedCut (LinearIsometryEquiv.refl ℂ x.H.E) (phase n).1 (phase n).2
  have hΦ : BroadComparison x L Φ Φ :=
    broadComparison_phase hL (Eventually.of_forall fun n => ⟨_, (phase n).2, fun _ => rfl⟩)
  refine ⟨_, (BroadComparison.trans hL hK hΦ).congr ?_ (Eventually.of_forall fun _ _ => rfl)⟩
  filter_upwards [hPhase] with n hn v
  simpa only [LinearIsometryEquiv.trans_apply, Φ, phasedCut_apply, LinearIsometryEquiv.coe_refl,
    id_eq, phase, dite_eq_left hn] using (hn.choose_spec.2 v).symm

end QG.Scalar.Fields
