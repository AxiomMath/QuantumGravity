import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInstalledPass
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlatMotion
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquarePass
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSteps

/-! The two outer Newton comparisons on the inputs actually reached by
the signed passes. The meeting dyad and the small scale can be local. -/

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
    {j : ℕ → ℕ} {sign : Bool}

set_option maxHeartbeats 2500000


/-- In the small-square regime only the difference of the two outer
maps has to be estimated. A lower-clock entry needs no pair estimate. -/
def BroadPairAt (j : ℕ → ℕ) (sign : Bool) (L : ℕ → ℝ) (x y : ℕ → Amp) : Prop :=
  BroadPairAgreement Q j L (if sign then x else y) ∨
    ∃ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) ∧ BroadEntry c L β x ∧
      (Tendsto (fun n => (β n)^2 * (1+(S.design.windows.stage (L n^5):ℝ))) atTop (𝓝 0) ∨
       (Tendsto (fun n => (β n)^2 * Real.sqrt (1+(S.design.windows.stage (L n^5):ℝ))) atTop (𝓝 0) ∧
        let U : Unitary completedHilbert completedHilbert := Q.U₀.map.symm.trans Q.Ug.map
        BroadColumnPrice c L (broadFrameLabel c L (if sign then y else x)) (fun _ v => ‖U v-v‖)))

/-- Select the meeting window on the input side of each pass. For
negative time the forward comparison concerns the resulting centre. -/
def BroadPairTurns (L b : ℕ → ℝ) (P : (ℕ → Amp) → Prop) : Prop :=
  ∀ {x}, P x → BroadEntry c L b x → ∀ sign : Bool,
    ∃ (d : ℕ → ℝ) (j : ℕ → ℕ) (A : ℝ), Tendsto d atTop atTop ∧ 0 < A ∧
      (∀ᶠ n in atTop, d n ≤ A*L n) ∧
      (∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n) ∧
      ∀ {y}, BroadProfilePass C Z.window δ S.blocks.a j sign L x y →
        P y ∧ BroadPairAt Q j sign L x y

theorem BroadPairAt.installed (h : BroadPairAt Q j sign L x y)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    (hs : SmallSignal L b) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    {A : ℝ} (hA : 0 < A) (hu : ∀ᶠ n in atTop, d n ≤ A*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hx : BroadEntry c L b x) (hPass : BroadProfilePass C Z.window δ S.blocks.a j sign L x y) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun _ => if sign then U else U.symm) := by
  obtain ⟨hj,hRad⟩ := broad_meeting_radii hs.1 hd hA hu hm
  have hTop := hRad.mono fun _ hn => hn.1
  rcases h with hPair | ⟨β,hβ,hEntry,hSmall | ⟨hSmall,hFix⟩⟩
  · exact hPass.installed Q hF hPay hδ hs.1 (hs.2.mono_right nhdsWithin_le_nhds)
      hd hA hu hm hx hPair
  · exact hPass.flatInstalled Q hF power hs.1 hβ hSmall hEntry
      (fun hArc hp ht => hArc.flatArc Y hF hPay hδ S.fit.region.a_pos hs.1 hβ hj hTop hSmall hp ht)
  · exact hPass.squareInstalled Q hF hs.1 hβ hFix hEntry
      (fun hArc hp ht => hArc.squareArc Y hF hPay hδ S.fit.region.a_pos hs.1 hβ hj hTop hSmall hp ht)

theorem BroadPairTurns.turns {P : (ℕ → Amp) → Prop} (h : BroadPairTurns Q L b P)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ)
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    (hs : SmallSignal L b) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    ∀ {X : Realized c} {f : Factors X} {T : Sectors X.H},
    (∀ {x y : ℕ → Amp} {sign : Bool},
      BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
        (fun _ => if sign then U else U.symm) →
      BroadMotion X T L (broadFrameLabel c L x) (broadFrameLabel c L y)
        (fun _ => if sign then f.regular else f.regular.symm)) →
    BroadShareTurns C Z.window δ S.blocks.a f T L b P := by
  intro U X f T hMap x hP hx sign
  obtain ⟨d,j,A,hd,hA,hu,hm,hPair⟩ := h hP hx sign
  obtain ⟨y,hPass⟩ := broad_profile_pass C Z.scheduled hδ S.fit.region.a_pos sign hs.1
    (hs.2.mono_right nhdsWithin_le_nhds) hA hu hm hx
  obtain ⟨hy,hInstall⟩ := hPair hPass
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  refine ⟨y,j,8*A/c.mass,by positivity,?_,(broad_meeting_radii hs.1 hd hA hu hm).2.mono
    (fun _ hn => hn.1),hPass,hy,hMap (hInstall.installed Q hF hPay hδ power hs hd hA hu hm hx hPass)⟩
  filter_upwards [hu,hm] with n hn hm
  rw [div_mul_eq_mul_div,le_div_iff₀ hMass,mul_comm (r (j n)),mul_assoc]
  exact hm.2.trans (mul_le_mul_of_nonneg_left hn (by norm_num))

end QG.Scalar.Dynamics.Radiation
