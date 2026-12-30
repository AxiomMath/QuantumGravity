import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitInitial
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightEntry
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSubsequence

/-! Two regular changes at a soft restart, on the same extraction.
The strength bound itself rules out the large-frequency branch in
both orientations. The second comparison starts at the flown label. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants}

/-- The forward and inverse fitted cuts used around one moving wait.
The displaced exit used in the second cut is in the original coordinates. -/
def OrbitSoftPair {x : Realized c} (f : Factors x) (B : Shear c) (S : Sectors x.H)
    (W : Windows) : Prop :=
  ∀ {L b : ℕ → ℝ} {y : ℕ → Amp}, SmallSignal L b → ∀ hl : ∀ n, 0 < L n,
    Tendsto (fun n => b n ^ 2 * (1 + (W.stage (L n ^ 5) : ℝ))) atTop (𝓝 0) →
    BroadEntry c L b (fun n => toAmp c (y n)) → ∀ t : ℕ → ℝ,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (q z : ℕ → Amp) (R V : ℕ → Tangent),
      BroadEntry c (L ∘ φ) (b ∘ φ) q ∧ BroadEntry c (L ∘ φ) (b ∘ φ) z ∧
      RotationLimit R ∧ RotationLimit V ∧
      RegularCut f B S (fun n => hl (φ n)) (y ∘ φ) (fun n => toEnergy c (q n)) R ∧
      RegularCut f B S (fun n => hl (φ n)) (fun n => toEnergy c (z n))
        (fun n => freeFlight (t (φ n)) (toEnergy c (q n))) V

variable {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)

theorem rotation_forward_of_soft {L b : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hSmall : Tendsto (fun n => b n ^ 2 * (1 + (S.design.windows.stage (L n ^ 5) : ℝ)))
      atTop (𝓝 0)) (hx : BroadEntry c L b x) (sign : Bool) :
    RotationForward Q L x sign := by
  intro hLarge
  exfalso
  let j (n : ℕ) := (S.design.windows.stage (L n ^ 5) : ℝ)
  have hj : Tendsto j atTop atTop := tendsto_natCast_atTop_atTop.comp
    (S.design.windows.unbounded.comp ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL))
  obtain ⟨n,hn,hb,hs⟩ := ((hj.eventually_ge_atTop 1).and
    ((hLarge.strength hx 1 zero_lt_one).and (hSmall.eventually_lt_const zero_lt_one))).exists
  have hPos := zero_lt_one.trans_le hn
  have hLower : (j n)⁻¹ < b n ^ 2 := by
    rw [← Real.rpow_neg_one]
    rw [one_mul] at hb
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1:ℝ) ≤ -(23/32))) hb
  have hOne : 1 < b n ^ 2 * j n :=
    (inv_mul_cancel₀ hPos.ne').symm.trans_lt (mul_lt_mul_of_pos_right hLower hPos)
  exact hs.not_ge (hOne.le.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)))

theorem orbit_soft_pair (f : Factors (base c)) (B : Shear c)
    (hReg : f.regular = (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first)) :
    OrbitSoftPair f B completedSectors S.design.windows := by
  intro L b y hs hl hSmall hy t
  have hL := hs.1
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  have hx := response_shear_entry B hL hb hy
  obtain ⟨φ,hφ,q,_,R,_,hq,hR,hStart⟩ :=
    rotation_zero_forward Q f B hReg hF hPay hδ hW hSpace hFirst hs hl hy
      (rotation_forward_of_soft Q hL hSmall hx true)
  have hTop := hφ.tendsto_atTop
  have hs' : SmallSignal (L ∘ φ) (b ∘ φ) := ⟨hL.comp hTop,hs.2.comp hTop⟩
  obtain ⟨hg,he⟩ := orbit_entry_flight hq (t ∘ φ)
  obtain ⟨ψ,hψ,x,_,V,_,hz,hV,hEnd⟩ :=
    rotation_zero_backward Q f B hReg hF hPay hδ hW hSpace hFirst hs'
      (fun n => hl (φ n)) hg (rotation_forward_of_soft Q hs'.1 (hSmall.comp hTop) hg false)
  refine ⟨φ ∘ ψ,hφ.comp hψ,q ∘ ψ,_,R ∘ ψ,V,hq.subseq hψ.tendsto_atTop,hz,
    hR.subseq hψ,hV,hStart.subseq hψ,?_⟩
  simp only [Function.comp_apply] at he
  simp only [he,Function.comp_apply] at hEnd
  exact hEnd

end QG.Scalar.Dynamics.Einstein
