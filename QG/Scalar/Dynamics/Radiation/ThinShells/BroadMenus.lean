import QG.Scalar.Dynamics.Radiation.Shares.BroadReach
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadLabSteps
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuBase
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuIter
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuSelect
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuFlight
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadMenuArc
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCompactDrift

/-! Preselection for the signed word on the full range of scales. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Einstein
variable {c : Constants} {N : ℕ} {δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {L b : ℕ → ℝ} {x : ℕ → Amp}
    {A : ℕ → Set RealFrameAmbient} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

/-- One family of totally bounded position tests suffices for all
finite histories. The depth at which a label is reached can increase
at each letter, without changing the position chosen for any dyad. -/
theorem broad_reach (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (F : ℕ → Set RealFrameAmbient → Set RealFrameAmbient)
    (hF : ∀ n H, TotallyBounded H → TotallyBounded (F n H)) :
    ∃ (A : ℕ → Set RealFrameAmbient) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
      (∀ j, TotallyBounded (A j)) ∧ BroadReach C w δ a A P ∧
      ∀ {L x y}, P L x → BroadLabImage F L x y → P L y := by
  obtain ⟨B,hB,h₀,hLabel⟩ := broad_menu_base c
  obtain ⟨U,hU,hArc⟩ := broad_menu_arc C w hδ ha
  obtain ⟨V,hV,hFlight⟩ := broad_menu_flight
  let J (H : Set RealFrameAmbient) := {z | ∃ x ∈ H, ∃ y ∈ H, z = x + y ∨ z = x - y}
  let dr (u : Amp) := ampLp (weightAmp (labelWeight 2)
    (responseLargeKickCenterLabel (lateShear c) (show (0:ℝ) < 1 from zero_lt_one) u - u))
  let D (n : ℕ) (H : Set RealFrameAmbient) := {v | ∃ f : Amp, Amplitude f ∧
    (∀ m, Amplitude (weightAmp (labelWeight m) f)) ∧
    ampLp (weightAmp (labelWeight 2) f) ∈ H ∧
    normAmp (weightAmp (labelWeight 6) f) ≤ (n:ℝ)^2 ∧ dr f = v}
  let G (n : ℕ) (H : Set RealFrameAmbient) := J H ∪ D n H ∪ V n H ∪ U n H ∪ F n H
  have hG (n : ℕ) (H : Set RealFrameAmbient) (hH : TotallyBounded H) : TotallyBounded (G n H) :=
    ((((broad_menu_add hH).union (broad_compact_drift (lateShear c) hH ((n:ℝ)^2))).union
      (hV n H hH)).union (hU n H hH)).union (hF n H hH)
  obtain ⟨M,Q,hM,baseStep,hCover,hComp,hStep⟩ := broad_menu_iter B hB G hG
  obtain ⟨A,hA,hSelect⟩ := broad_menu_select c M hM
  let P (L : ℕ → ℝ) (x : ℕ → Amp) := Q L (fun i => broadLabRead (L i) (x i))
  have step {L : ℕ → ℝ} {x y : ℕ → Amp} (hx : P L x)
      (hy : BroadLabImage G L x y) : P L y :=
    hStep hx hx (hy.mono fun _ hn H h _ => hn H h)
  refine ⟨A,P,hA,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro L hL
    apply baseStep hL
    have hz (l : ℝ) : broadLabRead l 0 = 0 := by
      have h : weightAmp (labelWeight 2) (dilate l (l • (0:Amp))) = 0 := by
        funext k i
        simp [dilate, weightAmp]
      rw [broadLabRead,h,ampLp_zero]
    exact Eventually.of_forall fun n => by rw [Pi.zero_apply,hz]; exact h₀ _
  · intro L x φ hx hφ
    exact hComp hx hφ
  · intro L b x hx hEntry hL
    filter_upwards [hCover hx,hL.eventually_ge_atTop 1] with n hn hl j hj _
    exact hSelect hl hj (hEntry.input.valid n) (hEntry.input.weighted n 2) hn
  · intro L b x hs hx hEntry
    have hAdd : ∀ {x y z}, Q L x → Q L y →
        (∀ᶠ n in atTop, z n = x n + y n ∨ z n = x n - y n) → Q L z := by
      intro x y z hx hy hz
      refine hStep hx hy ?_
      filter_upwards [hz] with n hn H hx' hy'
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x n,hx',y n,hy',hn⟩)))
    refine broad_lab_steps (lateShear c) hs (Q L) hAdd
      (fun z => baseStep hs.1 (hLabel hs z)) ?_ hEntry hx
    intro y hy hY
    refine hStep hY hY ?_
    filter_upwards [broad_lab_bound (broad_abs_signal hs) hy 6] with n hn H hm _
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_,hn.1,hn.2.1,hm,hn.2.2,rfl⟩)))
  · intro L b x hL hx hEntry T
    apply step hx
    filter_upwards [hFlight hL hEntry.input T] with n hn H h
    exact Or.inl (Or.inl (Or.inr (hn H h)))
  · intro j i L x f hx hf hj t ht
    apply step hx
    filter_upwards [hArc hf hj] with n hn H h
    exact Or.inl (Or.inr (hn H h _ (ht n)))
  · intro L x y hx hy
    exact step hx (hy.mono fun _ hn H h => Or.inr (hn H h))

end QG.Scalar.Dynamics.Radiation
