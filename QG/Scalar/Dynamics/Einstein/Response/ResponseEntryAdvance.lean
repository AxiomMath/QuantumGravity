import QG.Scalar.Dynamics.Einstein.Response.ResponseAdvance
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryLinear
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryPass
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryShear
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! The signed lower-clock step on the same centers as the physical wait. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private toEnergy_zero from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw

set_option autoImplicit false

/-- Compose the positive regular transfer, signed wait and negative regular
transfer with the two shear maps on the weighted entry jet. -/
theorem response_entry_advance {c : Constants} {X : Realized c} (field : Field X)
    {f : Factors X} {S : Sectors X.H} {B : WhiteBasis}
    (hx : X.θ.boundary = (lateShear c).boundary S B) (hF : X.F = S.fock c.hbar)
    (hAssigned : Assigned X f) (hBounds : Canonical.FactorBounds f)
    {R : ℝ} (hr : 0 < R) (hFix : ∀ v, QG.Scalar.Integration.SquareCap X R v → pulsePrefix f v = v)
    {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    {L b : ℕ → ℝ} (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    {j : ℕ → ℕ}
    (hMeet : ∀ᶠ n in atTop, L n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ))
    (hReg : ∀ {p q : ℕ → Amp} {s : Bool}, BroadEntry c L b p →
      BroadProfilePass C w δ a j s L p q →
      BroadTransfer X S L (broadFrameLabel c L p) (broadFrameLabel c L q)
        (fun _ => if s then f.regular else f.regular.symm))
    (hWait : ∀ {p : ℕ → Amp}, BroadEntry c L b p → ∀ T : ℝ,
      BroadTransfer X S L (broadFrameLabel c L p)
        (broadFrameLabel c L (fun n => freeFlight T (p n))) (fun n => pulseRadialWait f (L n*T)))
    {x v : ℕ → Amp} {u : Amp} (h : ResponseEntryJet c W L b x u v) (z : Label) (T : ℝ) :
    ResponseAdvance C w field L b (ResponseEntryJet c W L b) x u v z T := by
  unfold ResponseAdvance
  intro p
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  have hScale : ∀ᶠ n in atTop, L n ≤ 1 * L n :=
    Eventually.of_forall fun n => by rw [one_mul]
  have hShear := (h.kick hs z).shear (lateShear c) hs hsmall
  obtain ⟨y₁, hForward⟩ :=
    broad_profile_pass C hw hδ ha true hs.1 hb one_pos hScale hMeet hShear.entry
  have hPositive := hShear.pass hForward hw hδ ha hs.1 hsmall hm
  have hFlight := hPositive.flight T
  obtain ⟨y₂, hBackward⟩ :=
    broad_profile_pass C hw hδ ha false hs.1 hb one_pos hScale hMeet hFlight.entry
  have hNegative := hFlight.pass hBackward hw hδ ha hs.1 hsmall hm
  have hExit := hNegative.undo (lateShear c) hs hsmall
  let y (n : ℕ) := responseUndo (lateShear c) (L n) (y₂ n)
  let q (n : ℕ) := freeFlight T (v n) + responseIncrement C w (L n) T p
  have hJet : ResponseEntryJet c W L b y (freeFlight T p) q := by
    convert hExit using 1
    funext n
    simp only [q, p, responseIncrement, broadFreePrimitive, ite_true, Bool.false_eq_true, ite_false,
      freeFlight_add_amp]
    abel
  have hForwardTransfer := hReg hShear.entry hForward
  have hBackwardTransfer := hReg hFlight.entry hBackward
  have hStep : ResponseStep field L b x z T y :=
    response_entry_wait field hx hF hAssigned hBounds hr hFix hs z T h.entry hNegative.entry
      (by simpa only [ite_true] using hForwardTransfer)
      (hWait hPositive.entry T)
      (by simpa only [Bool.false_eq_true, ite_false] using hBackwardTransfer)
  refine ⟨y, q, hJet, hStep, ?_⟩
  simpa only [q, sub_self, toEnergy_zero, xNorm, xWeight_zero, normAmp_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end QG.Scalar.Fields
