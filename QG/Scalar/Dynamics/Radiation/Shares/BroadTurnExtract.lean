import QG.Scalar.Dynamics.Radiation.Shares.BroadFrequencyTurn
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyFloor
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInstalledPass
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSteps
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadPassSubsequence

/-! Strict extraction at one signed turn of a closing history. -/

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

set_option maxHeartbeats 2800000

theorem broad_frequency_split (W : Windows) (L : ℕ → ℝ) (x : ℕ → Amp) :
    BroadFrequencyLarge W L x ∨
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadFrequencyBound W (L ∘ ψ) (x ∘ ψ) := by
  by_cases h : ∃ H > (0:ℝ), ∃ᶠ n in atTop, normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
      H*(W.stage ((L n)^5):ℝ)^(-(23/32):ℝ)
  · obtain ⟨H,hH,hFreq⟩ := h
    obtain ⟨ψ,hψ,hBound⟩ := extraction_of_frequently_atTop hFreq
    exact Or.inr ⟨ψ,hψ,H,hH,.of_forall hBound⟩
  · left
    intro K hK
    exact (not_frequently.mp fun hFreq => h ⟨K,hK,hFreq⟩).mono fun _ hn => lt_of_not_ge hn

/-- Allow a margin in the choice of scale so the same dyad works on both
sides of a signed pass. -/
theorem broad_near_meeting (c : Constants) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    ∃ j : ℕ → ℕ, ∀ᶠ n in atTop, d n/2 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 2*d n := by
  classical
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hChoice {a : ℝ} (ha : c.mass ≤ a) :
      ∃ k : ℕ, a/2 ≤ c.mass*r k ∧ c.mass*r k ≤ 2*a := by
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hMass).mpr ha)
      (by norm_num : (1:ℝ) < 2)
    rw [pow_succ] at hk'
    have h₁ := (le_div_iff₀ hMass).mp hk
    have h₂ := (div_lt_iff₀ hMass).mp hk'
    exact ⟨k, by unfold r; linarith only [h₂], by unfold r; linarith only [h₁,hMass,ha]⟩
  let j (n : ℕ) := if hn : c.mass ≤ d n then (hChoice hn).choose else 0
  refine ⟨j,(hd.eventually_ge_atTop c.mass).mono fun n hn => ?_⟩
  simpa only [j,dite_eq_left hn] using (hChoice hn).choose_spec

/-- A state predicate may record the complete finite word, with all
intermediate scales, along the retained subsequence. -/
def BroadReachPass (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (L b : ℕ → ℝ) (P : (ℕ → ℕ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {φ x} {j : ℕ → ℕ} {sign y}, StrictMono φ → P φ x → BroadEntry c (L ∘ φ) (b ∘ φ) x →
    (∀ᶠ n in atTop, (L (φ n))^(99/100:ℝ)/8 ≤ c.mass*r (j n) ∧
      c.mass*r (j n) ≤ 8*L (φ n)) →
    BroadProfilePass C w δ a j sign (L ∘ φ) x y → P φ y

/-- On the remaining branch the physical frequency square exceeds every
constant multiple of the stage cutoff. The comparison is only on the
forward side, even at a negative turn. -/
def BroadActivePairs (L b : ℕ → ℝ) (P : (ℕ → ℕ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {φ x u v}, StrictMono φ → P φ x →
    BroadShareExpansion c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v →
    BroadFrequencyLarge S.design.windows (L ∘ φ) x →
    (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L (φ n)))^(-(3/2):ℝ) < E ∧
        (L (φ n))^(99/100:ℝ) ≤ L (φ n)*E ∧ L (φ n)*E ≤ L (φ n)) →
    ∀ {j : ℕ → ℕ}, (∀ᶠ n in atTop, let d := L (φ n) * xNorm 0 (toEnergy c (x n))^2
      d/2 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 2*d) →
    ∀ {sign y}, BroadProfilePass C Z.window δ S.blocks.a j sign (L ∘ φ) x y →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      BroadPairAgreement Q (j ∘ ψ) (L ∘ φ ∘ ψ) ((if sign then x else y) ∘ ψ)

theorem broad_turn_extract {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first)) (hs : SmallSignal L b)
    (hSub : ∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ))
    (hReach : BroadReachPass C Z.window δ S.blocks.a L b P)
    (hPair : BroadActivePairs Q L b P) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    ∀ {X : Realized c} {f : Factors X} {T : Sectors X.H},
    (∀ {l : ℕ → ℝ} {x y : ℕ → Amp} {sign : Bool},
      BroadMotion (base c) completedSectors l (broadFrameLabel c l x) (broadFrameLabel c l y)
        (fun _ => if sign then U else U.symm) →
      BroadMotion X T l (broadFrameLabel c l x) (broadFrameLabel c l y)
        (fun _ => if sign then f.regular else f.regular.symm)) →
    ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v → ∀ sign : Bool,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareTurn C Z.window δ S.blocks.a f T (L ∘ φ ∘ ψ)
        (P (φ ∘ ψ)) (x ∘ ψ) sign := by
  intro U X f T hMap φ x u v hφ hP hx sign
  have ha := S.fit.region.a_pos
  have hSignal {σ : ℕ → ℕ} (hσ : StrictMono σ) : SmallSignal (L ∘ σ) (b ∘ σ) :=
    ⟨hs.1.comp hσ.tendsto_atTop,hs.2.comp hσ.tendsto_atTop⟩
  rcases broad_frequency_split S.design.windows (L ∘ φ) x with hLarge | ⟨ψ,hψ,hBound⟩
  · let l := L ∘ φ
    let d (n : ℕ) := l n * xNorm 0 (toEnergy c (x n))^2
    have hs' := hSignal hφ
    have hFloor := hLarge.floor hs' hW hx.entry
    have hd : Tendsto d atTop atTop := broad_turn_floored hs'.1 hFloor
    obtain ⟨_,_,hUpper⟩ := hx.turn_upper hs' hδ ha
    have hu : ∀ᶠ n in atTop, d n ≤ 1*l n := hUpper.mono fun n hn => by
      rw [one_mul]
      exact hn.2
    obtain ⟨j,hNear⟩ := broad_near_meeting c hd
    have hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n := by
      filter_upwards [hNear,hd.eventually_ge_atTop 0] with n hn hp
      constructor <;> linarith only [hn.1,hn.2,hp]
    obtain ⟨y,hPass⟩ := broad_profile_pass C Z.scheduled hδ ha sign hs'.1
      (hs'.2.mono_right nhdsWithin_le_nhds) zero_lt_one hu hm hx.entry
    obtain ⟨ψ,hψ,hAgree⟩ := hPair hφ hP hx hLarge
      ((hFloor.and hUpper).mono fun _ hn => ⟨hn.1.1,hn.1.2,hn.2.2⟩) hNear hPass
    have hRange : ∀ᶠ n in atTop, l n^(99/100:ℝ)/8 ≤ c.mass*r (j n) ∧
        c.mass*r (j n) ≤ 8*l n := by
      filter_upwards [hm,hFloor,hu] with n hm hf hu
      rw [one_mul] at hu
      exact ⟨(div_le_div_of_nonneg_right hf.2 (by norm_num)).trans hm.1,
        hm.2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩
    obtain ⟨hA,hj⟩ := broad_meeting_upper (c := c) (hRange.mono fun _ h => h.2)
    have hRad := (broad_meeting_radii hs'.1 hd zero_lt_one hu hm).2
    have hTop := hψ.tendsto_atTop
    have hPass' := hPass.subseq hTop
    have hPrice : BroadPairAgreement Q (j ∘ ψ) (L ∘ φ ∘ ψ)
        (if sign then (x ∘ ψ) else (y ∘ ψ)) := by
      cases sign <;> exact hAgree
    have hMove := hPass'.installed Q hF hPay hδ (hs'.1.comp hTop)
      ((hs'.2.mono_right nhdsWithin_le_nhds).comp hTop)
      (hd.comp hTop) zero_lt_one (hTop.eventually hu) (hTop.eventually hm)
      (hx.entry.subseq hTop) hPrice
    exact ⟨ψ,hψ,y ∘ ψ,j ∘ ψ,8/c.mass,hA,hTop.eventually hj,
      hTop.eventually (hRad.mono fun _ hn => hn.1),hPass',
      hSub hφ (hReach hφ hP hx.entry hRange hPass) hψ,hMap hMove⟩
  · have hs' := hSignal (hφ.comp hψ)
    have hb := hs'.2.mono_right nhdsWithin_le_nhds
    let l := L ∘ φ ∘ ψ
    have hEntry := hx.entry.subseq hψ.tendsto_atTop
    obtain ⟨j,hm⟩ := broad_meeting_exists c hs'.1
    have hu : ∀ᶠ n in atTop, l n ≤ 1*l n := .of_forall fun _ => by rw [one_mul]
    obtain ⟨y,hPass⟩ := broad_profile_pass C Z.scheduled hδ ha sign hs'.1 hb zero_lt_one hu hm hEntry
    have hRange : ∀ᶠ n in atTop, l n^(99/100:ℝ)/8 ≤ c.mass*r (j n) ∧
        c.mass*r (j n) ≤ 8*l n := by
      filter_upwards [hs'.1.eventually_ge_atTop 1,hm] with n hl hn
      exact ⟨(div_le_div_of_nonneg_right (Real.rpow_le_self_of_one_le hl (by norm_num))
        (by norm_num)).trans hn.1,hn.2⟩
    obtain ⟨hA,hj⟩ := broad_meeting_upper (c := c) (hRange.mono fun _ h => h.2)
    have hRad := (broad_meeting_radii hs'.1 hs'.1 zero_lt_one hu hm).2
    have hMove := broad_frequency_turn Q hF hPay hδ hW hSpace hFirst hs'.1 hb hEntry hBound hm hPass
    exact ⟨ψ,hψ,y,j,8/c.mass,hA,hj,hRad.mono fun _ hn => hn.1,hPass,
      hReach (hφ.comp hψ) (hSub hφ hP hψ) hEntry hRange hPass,hMap hMove⟩

end QG.Scalar.Dynamics.Radiation
