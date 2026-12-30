import QG.Scalar.Dynamics.Einstein.Rotations.RotationPair
import QG.Scalar.Dynamics.Einstein.Rotations.RotationFrequency
import QG.Scalar.Dynamics.Einstein.Rotations.RotationEntry

/-! `sp:II:dy:fit-theorem`. A vanishing weighted entry uses a physical comparison only at
large frequency. In that branch both forward prices are requested at the same, already
reached, frame. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}

/-- The dyad selected at the start of the pass has slack at the
entrance to the forward orientation. -/
def RotationForward (L : ℕ → ℝ) (x : ℕ → Amp) (sign : Bool) : Prop :=
  BroadFrequencyLarge S.design.windows L x →
    ∀ {j : ℕ → ℕ} {y : ℕ → Amp},
      (∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (x n))^2
        d/2 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 2*d) →
      BroadProfilePass C Z.window δ S.blocks.a j sign L x y →
      let p := if sign then x else y
      BroadFrequencyLarge S.design.windows L p →
      (∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (p n))^2
        d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ RotationPrices Q (j ∘ φ) (L ∘ φ) (p ∘ φ)

theorem rotation_small
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hForward : RotationForward Q L x sign) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y : ℕ → Amp) (j : ℕ → ℕ),
      BroadProfilePass C Z.window δ S.blocks.a j sign (L ∘ φ) (x ∘ φ) y ∧
      BroadEntry c (L ∘ φ) (b ∘ φ) y ∧
      RotationCut c (L ∘ φ) (broadFrameLabel c (L ∘ φ) (x ∘ φ)) (broadFrameLabel c (L ∘ φ) y)
        (fun _ => if sign then U else U.symm) := by
  intro U
  have hL := hs.1
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  have ha := S.fit.region.a_pos
  rcases broad_frequency_split S.design.windows L x with hLarge | ⟨φ,hφ,hBound⟩
  · let d (n : ℕ) := L n * xNorm 0 (toEnergy c (x n))^2
    have hd : Tendsto d atTop atTop := broad_turn_floored hL (hLarge.floor hs hW hx)
    have he := ((hx.fitted hL hb).2.1 0).pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    have hu : ∀ᶠ n in atTop, d n ≤ 1*L n := by
      filter_upwards [he.eventually_le_const zero_lt_one,hL.eventually_ge_atTop 0] with n hn hl
      rw [one_mul]
      exact mul_le_of_le_one_right hl hn
    obtain ⟨j,hNear⟩ := broad_near_meeting c hd
    have hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n := by
      filter_upwards [hNear,hd.eventually_ge_atTop 0] with n hn hp
      constructor <;> linarith only [hn.1,hn.2,hp]
    have hUpper : ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n := by
      filter_upwards [hu,hm] with n hu hm
      rw [one_mul] at hu
      exact hm.2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
    obtain ⟨y,hPass⟩ := broad_profile_pass C Z.scheduled hδ ha sign hL hb zero_lt_one hu hm hx
    obtain ⟨_,hSide,hMeet⟩ := rotation_pair_side (S := S) (Z := Z) hδ hL hx hLarge hNear hUpper hPass
    obtain ⟨φ,hφ,hPrice⟩ := hForward hLarge hNear hPass hSide hMeet
    have hTop := hφ.tendsto_atTop
    have hPrice' : RotationPrices Q (j ∘ φ) (L ∘ φ) (if sign then x ∘ φ else y ∘ φ) := by
      cases sign <;> exact hPrice
    obtain ⟨hj,hRad⟩ := broad_meeting_radii hL hd zero_lt_one hu hm
    refine ⟨φ,hφ,y ∘ φ,j ∘ φ,hPass.subseq hTop,(hPass.entry Z.scheduled hL hx).subseq hTop,?_⟩
    exact rotation_pass Q hPay hδ (hL.comp hTop) (hb.comp hTop) (hj.comp hTop)
      (hTop.eventually (hRad.mono fun _ hn => hn.1)) (hx.subseq hTop) (hPass.subseq hTop)
      (hPrice'.pair Q (hL.comp hTop))
  · have hl := hL.comp hφ.tendsto_atTop
    have hb' := hb.comp hφ.tendsto_atTop
    have hEntry := hx.subseq hφ.tendsto_atTop
    obtain ⟨j,hm⟩ := broad_meeting_exists c hl
    obtain ⟨y,hPass⟩ := broad_profile_pass C Z.scheduled hδ ha sign hl hb' zero_lt_one
      (.of_forall fun _ => by rw [one_mul]) hm hEntry
    exact ⟨φ,hφ,y,j,hPass,hPass.entry Z.scheduled hl hEntry,
      rotation_frequency_turn Q hF hPay hδ hW hSpace hFirst hl hb' hEntry hBound hm hPass⟩

end QG.Scalar.Dynamics.Einstein
