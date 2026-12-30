import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJetPass
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetKick
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFlightCoefficient

/-! The quadratic primitive of the signed impulse and its flight difference. -/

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

open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Recognition

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

variable {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {d : ℕ → ℝ} {j : ℕ → ℕ} {sign : Bool}

variable {A : Shear c} {u : Amp} {v : ℕ → Amp}

/-- The normalization on each side agrees with the physical translated kick. -/
def broadFreePrimitive (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (A : Shear c) (l : ℝ) (u : Amp) : Amp :=
  broadFreeDrift A l u + broadFreeRotation C w l u

private theorem broad_free_drift_eq (A : Shear c) {l : ℝ} (hl : 1 ≤ l) (u : Amp) :
    broadFreeDrift A l u = responseLargeKickCenterLabel A (zero_lt_one.trans_le hl) u - u := by
  have hEq {s : ℝ} (hs : 0 < s) (eq : s = l) :
      responseLargeKickCenterLabel A hs u =
        responseLargeKickCenterLabel A (zero_lt_one.trans_le hl) u := by
    subst s
    rfl
  exact congrArg (fun f => f - u)
    (hEq (zero_lt_one.trans_le (le_max_left ..)) (max_eq_right hl))

theorem broad_free_primitive_zero (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (A : Shear c) {l : ℝ} (hl : 1 ≤ l) :
    broadFreePrimitive C w A l 0 =ᵐ[volume] 0 := by
  obtain ⟨I,_,hI⟩ := broad_jet_partition C w hl zero_amplitude
  have hD : broadFreeDrift A l 0 =ᵐ[volume] 0 := by
    rw [broad_free_drift_eq A hl]
    simpa only [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      broad_drift_smul A (zero_lt_one.trans_le hl) zero_amplitude 0
  have hV : middleSpeed C w I hl zero_amplitude =ᵐ[volume] 0 := by
    have hZero {g : Amp} (hg : Amplitude g) (eq : g = 0) :
        middleSpeed C w I hl hg = middleSpeed C w I hl zero_amplitude := by
      subst g
      rfl
    have h := broad_middle_smul C w I hl zero_amplitude 0
    rw [hZero (line_valid zero_amplitude 0) (smul_zero _),zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_smul] at h
    exact h
  rw [broadFreePrimitive,broadFreeRotation,hI]
  simpa only [smul_zero,add_zero] using hD.add (hV.const_smul (l⁻¹:ℝ))

theorem broad_free_primitive_flight (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (A : Shear c) (T : ℝ) (hu : Annular u) :
    ∀ᶠ l : ℝ in atTop, toEnergy c (freeFlight T (broadFreePrimitive C w A l u) -
      broadFreePrimitive C w A l (freeFlight T u)) =ᵐ[volume]
        pulseCoefficient w completedSectors (newtonCubicContact C w) A T u l := by
  filter_upwards [eventually_ge_atTop 1,broad_flight_coefficient C w A T hu] with l hl hc
  obtain ⟨I,hI,hV⟩ := broad_jet_partition C w hl hu.1
  obtain ⟨J,hJ,hW⟩ := broad_jet_partition C w hl (freeFlight_valid T hu.1)
  have hEq : J = I := Finset.ext fun i => (hJ i).trans (hI i).symm
  subst J
  simp only [broadFreePrimitive,broad_free_drift_eq A hl,broadFreeRotation,hV,hW]
  exact hc hl I hI

/-- Peel one letter before passing to the suffix. The incoming primitive
is subtracted before the flight and the outgoing one is added. -/
theorem BroadFreeExpansion.letter {p q : ℕ → Amp} {z : Label}
    (h : BroadFreeExpansion c W L b x u v) (T : ℝ)
    (hp : BroadProfilePass C w δ a j false L x p)
    (hq : BroadProfilePass C w δ a j true L (broadKick A L b z p) q)
    (hz : Annular (amplitude c.hbar z)) (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ)) :
    BroadFreeExpansion c W L b (fun n => freeFlight T (q n))
      (freeFlight T (u + amplitude c.hbar z))
      (fun n => freeFlight T (v n + broadFreePrimitive C w A (L n) (u + amplitude c.hbar z) -
        broadFreePrimitive C w A (L n) u)) := by
  have h₁ := h.pass hp hw hδ ha hs.1 hsmall hm
  have h₂ := h₁.kick A z hz hs.1 (hs.2.mono_right nhdsWithin_le_nhds) hsmall
  have h₃ := h₂.pass hq hw hδ ha hs.1 hsmall hm
  convert h₃.flight T using 1
  funext n
  apply congrArg (freeFlight T)
  simp only [broadFreePrimitive,Bool.false_eq_true,ite_false,ite_true]
  abel

end QG.Scalar.Dynamics.Radiation
