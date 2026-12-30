import QG.Scalar.Dynamics.Einstein.Response.ResponseEntry
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadWait
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadLabel
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadKick
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo

/-! A signed response step from the broad transfers in its laboratory frames. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

set_option autoImplicit false

/-- Add the physical impulse to the incoming cut label, then carry out the
signed wait and undo the fitted shear at the prescribed exit. -/
theorem response_entry_wait {c : Constants} {x : Realized c} (w : Field x)
    {f : Factors x} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (ha : Assigned x f) (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → pulsePrefix f v = v)
    {L b : ℕ → ℝ} (hs : SmallSignal L b) (z : Label) (T : ℝ)
    {u p q g : ℕ → Amp} (hu : BroadEntry c L b u) (hg : BroadEntry c L b g) :
    let a (n : ℕ) := scaleKickCentre A (L n) (u n + b n • amplitude c.hbar z)
    BroadTransfer x S L (broadFrameLabel c L a) (broadFrameLabel c L p) (fun _ => f.regular) →
    BroadTransfer x S L (broadFrameLabel c L p) (broadFrameLabel c L q)
      (fun n => pulseRadialWait f (L n*T)) →
    BroadTransfer x S L (broadFrameLabel c L q) (broadFrameLabel c L g) (fun _ => f.regular.symm) →
    ResponseStep w L b u z T (fun n => responseUndo A (L n) (g n)) := by
  intro a hRegular hRadial hReturn
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  have hbAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hb.abs
  let uKick (n : ℕ) := u n + b n • amplitude c.hbar z
  let v (n : ℕ) := responseUndo A (L n) (g n)
  let y (n : ℕ) := toEnergy c (u n) + energyData c (b n • z)
  have hImpulse : BroadEntry c L b (fun n => b n • amplitude c.hbar z) :=
    ⟨broad_input_label c b z, broad_label_intervals c hs.1 hb z⟩
  have hKick : BroadEntry c L b uKick := hu.add hImpulse
  have hA : BroadEntry c L b a := response_shear_entry A hs.1 hb hKick
  have hv : BroadEntry c L b v := (response_undo_entry A hs.1 hb hg).1
  have hy : ∀ᶠ n in atTop, toAmp c (y n) =ᵐ[volume] uKick n := by
    refine Eventually.of_forall fun n => ?_
    dsimp only [y, uKick]
    rw [toAmp_add, kick_toAmp, amplitude_smul_label]
    exact (toAmp_toEnergy c (u n)).add EventuallyEq.rfl
  have hImage : ∀ᶠ n in atTop, scaleKickCentre A (L n) (v n) =ᵐ[volume] g n :=
    (hs.1.eventually_gt_atTop 0).mono fun n hn =>
      EventuallyEq.of_eq (scale_kick_undo A hn (hg.input.valid n))
  obtain ⟨hY, hFrameY⟩ :=
    response_broad_label A S hs hKick hy hA (Eventually.of_forall fun _ => EventuallyEq.rfl)
  obtain ⟨hV, hFrameV⟩ := response_broad_label A S hs hv
    (Eventually.of_forall fun n => toAmp_toEnergy c (v n)) hg hImage
  have hCentreA : BroadCentre c L (broadFrameLabel c L a) :=
    (hA.input.labels (c := c) hs.1 hbAbs).1.centre
  have hCentreG : BroadCentre c L (broadFrameLabel c L g) :=
    (hg.input.labels (c := c) hs.1 hbAbs).1.centre
  exact response_broad_wait w hx hF ha hBounds hr hFix hs.1 T
    (hY.valid.mono fun _ hn => hn.1) (hV.valid.mono fun _ hn => hn.1)
    hFrameY hFrameV hCentreA hCentreG (hY.broad_kick A S B hF hs.1 (-1/c.hbar)).1
    (hV.broad_kick A S B hF hs.1 (-1/c.hbar)).2 hRegular hRadial hReturn

end QG.Scalar.Fields
