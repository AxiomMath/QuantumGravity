import QG.Scalar.Dynamics.Radiation.Shares.BroadTurnExtract
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadPassGuard
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadPairTriangle
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSharePass

/-! Reduce signed history turns to two forward comparisons on one incoming label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

open Recognition Witness
open QG.Scalar.Integration.RegisteredNearby (PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (outerWord)

variable {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)


/-- Compare the two forward maps at the same dyad. The incoming label may
itself be the endpoint of a negative signed turn. -/
def BroadForwardPrices (j : ℕ → ℕ) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  BroadColumnPrice c L (broadFrameLabel c L x) (fun _ u => ‖Z.inner.map u - Q.U₀.map u‖) ∧
  BroadColumnPrice c L (broadFrameLabel c L x)
    (fun n u =>
      let G : Unitary completedHilbert completedHilbert := Q.Ug.map
      ‖G u - openingRaw Y (j n) u‖)

/-- After the first two colours have passed, the same choice of dyad
still has a factor two of slack in the meeting tests. -/
theorem broad_active_of_forward {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows) (hs : SmallSignal L b)
    (hReach : BroadReachPass C Z.window δ S.blocks.a L b P)
    (hForward : ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v →
      BroadFrequencyLarge S.design.windows (L ∘ φ) x →
      ∀ {j : ℕ → ℕ}, (∀ᶠ n in atTop, let d := L (φ n) * xNorm 0 (toEnergy c (x n))^2
        d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        BroadForwardPrices Q (j ∘ ψ) (L ∘ φ ∘ ψ) (x ∘ ψ)) :
    BroadActivePairs Q L b P := by
  intro φ x u v hφ hP hx hLarge hScale j hMeet sign y hPass
  let l := L ∘ φ
  let d (n : ℕ) := l n * xNorm 0 (toEnergy c (x n))^2
  have hs' : SmallSignal l (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  have hRange : ∀ᶠ n in atTop, l n^(99/100:ℝ)/8 ≤ c.mass*r (j n) ∧
      c.mass*r (j n) ≤ 8*l n := by
    filter_upwards [hScale,hMeet,hs'.1.eventually_ge_atTop 0] with n hn hm hl
    have hd : 0 ≤ d n := mul_nonneg hl (sq_nonneg _)
    have hlo : l n^(99/100:ℝ) ≤ d n := hn.2.1
    have hhi : d n ≤ l n := hn.2.2
    have hnear : d n/2 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 2*d n := hm
    constructor <;> linarith only [hlo,hhi,hd,hnear.1,hnear.2]
  have hClose : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n := by
    filter_upwards [hMeet,hs'.1.eventually_ge_atTop 0] with n hm hl
    have hd : 0 ≤ d n := mul_nonneg hl (sq_nonneg _)
    have hnear : d n/2 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 2*d n := hm
    constructor <;> linarith only [hd,hnear.1,hnear.2]
  obtain ⟨hA,hj⟩ := broad_meeting_upper (c := c) (hRange.mono fun _ h => h.2)
  have ha := S.fit.region.a_pos
  suffices h : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      BroadForwardPrices Q (j ∘ ψ) (l ∘ ψ) ((if sign then x else y) ∘ ψ) by
    obtain ⟨ψ,hψ,hl,hg⟩ := h
    exact ⟨ψ,hψ,broad_pair_of_turns Q (hs'.1.comp hψ.tendsto_atTop) hl hg⟩
  cases sign
  · have hd := broad_turn_floored hs'.1 (hLarge.floor hs' hW hx.entry)
    have hu : ∀ᶠ n in atTop, d n ≤ 1*l n := hScale.mono fun n hn => by
      rw [one_mul]
      exact hn.2.2
    have hRad := (broad_meeting_radii hs'.1 hd zero_lt_one hu hClose).2
    have hy := hx.pass hPass Z.scheduled hW hδ ha hs' hA hj (hRad.mono fun _ h => h.1)
    obtain ⟨hyLarge,hDrift⟩ := hPass.guard Z.scheduled hδ ha hs'.1 hA hj hLarge
    apply hForward hφ (hReach hφ hP hx.entry hRange hPass) hy hyLarge
    filter_upwards [hMeet,hDrift (1/2) (by norm_num),hs'.1.eventually_ge_atTop 0]
      with n hm he hl
    obtain ⟨h₀,h₁⟩ := abs_le.mp he
    dsimp only [l,Function.comp_apply] at hl ⊢
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₀ hl,
      mul_le_mul_of_nonneg_left h₁ hl,hm.1,hm.2]
  · apply hForward hφ hP hx hLarge
    filter_upwards [hMeet,hs'.1.eventually_ge_atTop 0] with n hm hl
    have hd : 0 ≤ L (φ n) * xNorm 0 (toEnergy c (x n))^2 := mul_nonneg hl (sq_nonneg _)
    constructor <;> linarith only [hd,hm.1,hm.2]

end QG.Scalar.Dynamics.Radiation
