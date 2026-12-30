import QG.Scalar.Dynamics.Einstein.Transport.OrbitPassFlat
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPassGuard
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPassFit
import QG.Scalar.Dynamics.Einstein.Rotations.RotationSmall

/-! `sp:II:dy:fit` and `sp:II:dy:profiles`. Pass to a common subsequence for the two
forward prices only when the frequency square exceeds every fixed multiple of the moving
cap. Both signs retain the physical meeting dyad and the fitted classical endpoint. -/

noncomputable section

open Filter Set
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
    {j : ℕ → ℕ} {sign : Bool} {L : ℕ → ℝ} {x y : ℕ → Amp}


/-- The two residual forward comparisons are on the same inputs,
including when these are the endpoints of an inverse colour pass. -/
def OrbitForward (L : ℕ → ℝ) (x : ℕ → Amp) (sign : Bool) : Prop :=
  BroadFrequencyLarge S.design.windows L x →
    ∀ {j : ℕ → ℕ} {y : ℕ → Amp},
      (∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (x n))^2
        d/2 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 2*d) →
      OrbitPass C Z.window δ S.blocks.a j sign L x y →
      let p := if sign then x else y
      BroadEntry c L (fun _ => 1) p →
      BroadFrequencyLarge S.design.windows L p →
      (∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (p n))^2
        d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ RotationPrices Q (j ∘ φ) (L ∘ φ) (p ∘ φ)

theorem orbit_rotation
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) (hForward : OrbitForward Q L x sign) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y : ℕ → Amp) (j : ℕ → ℕ),
      OrbitPass C Z.window δ S.blocks.a j sign (L ∘ φ) (x ∘ φ) y ∧
      RotationCut c (L ∘ φ) (broadFrameLabel c (L ∘ φ) (x ∘ φ)) (broadFrameLabel c (L ∘ φ) y)
        (fun _ => if sign then U else U.symm) := by
  intro U
  have ha := S.fit.region.a_pos
  rcases broad_frequency_split S.design.windows L x with hLarge | ⟨φ,hφ,hBound⟩
  · let d (n : ℕ) := L n * xNorm 0 (toEnergy c (x n))^2
    have hd : Tendsto d atTop atTop := broad_turn_floored hL (orbit_frequency_floor hLarge hL hW hx)
    obtain ⟨M,_,hM⟩ := (orbit_entry_labels S.design.windows hL hx).2.1.bounded
    let B := (M 0)^2 + 1
    have hB : 0 < B := by unfold B; positivity
    have hu : ∀ᶠ n in atTop, d n ≤ B*L n := by
      filter_upwards [hM,hL.eventually_ge_atTop 0] with n hn hl
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (hn 0) 2).trans
        (le_add_of_nonneg_right zero_le_one)) hl
    obtain ⟨j,hNear⟩ := broad_near_meeting c hd
    have hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n := by
      filter_upwards [hNear,hd.eventually_ge_atTop 0] with n hn hp
      constructor <;> linarith only [hn.1,hn.2,hp]
    have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    have hUpper : ∀ᶠ n in atTop, r (j n) ≤ (8*B/c.mass)*L n := by
      filter_upwards [hu,hm] with n hu hm
      rw [div_mul_eq_mul_div,le_div_iff₀ hMass,mul_comm (r _),mul_assoc]
      exact hm.2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
    have hA : 0 < 8*B/c.mass := by positivity
    obtain ⟨y,hPass⟩ := orbit_pass C Z.scheduled hδ ha sign hL hA hUpper hx
    obtain ⟨hSide,hMeet⟩ := hPass.side Z.scheduled hδ ha hL hA hUpper hLarge hNear
    have hEntry : BroadEntry c L (fun _ => 1) (if sign then x else y) := by
      split
      · exact hx
      · exact hPass.entry Z.scheduled hL hx
    obtain ⟨φ,hφ,hPrice⟩ := hForward hLarge hNear hPass hEntry hSide hMeet
    have hTop := hφ.tendsto_atTop
    have hPrice' : RotationPrices Q (j ∘ φ) (L ∘ φ) (if sign then x ∘ φ else y ∘ φ) := by
      cases sign <;> exact hPrice
    obtain ⟨hj,hRad⟩ := broad_meeting_radii hL hd hB hu hm
    have hPass' := hPass.subseq hTop
    exact ⟨φ,hφ,y ∘ φ,j ∘ φ,hPass',hPass'.masked Q hPay hδ (hL.comp hTop)
      (hj.comp hTop) (hTop.eventually (hRad.mono fun _ hn => hn.1)) (hx.subseq hTop) hPrice'⟩
  · have hl := hL.comp hφ.tendsto_atTop
    have hEntry := hx.subseq hφ.tendsto_atTop
    obtain ⟨j,hm⟩ := broad_meeting_exists c hl
    obtain ⟨hA,hUpper⟩ := broad_meeting_upper (c := c) (hm.mono fun _ h => h.2)
    obtain ⟨y,hPass⟩ := orbit_pass C Z.scheduled hδ ha sign hl hA hUpper hEntry
    exact ⟨φ,hφ,y,j,hPass,hPass.flat Q hF hPay hδ hW hSpace hFirst hl hEntry hBound hm⟩

end QG.Scalar.Dynamics.Einstein
