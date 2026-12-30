import QG.Scalar.Scattering.LateTime.Angles.LateShellTrack
import QG.Scalar.Scattering.LateTime.Angles.LateLabSpin

/-! First jets of the two finite spin sums in the laboratory and
in a rotating pair frame. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {X : Type*} {r s : ℕ} {B C G : ℝ}

def lateFramePull (L : X → Spins r → ℂ) (R : X → Spins s → ℂ)
    (H : X → Spins r → Spins s → ℂ) (z : X) : ℂ :=
  ∑ i, ∑ j, R z j * H z i j * L z i

def latePullCost (r s : ℕ) : ℝ :=
  4 * Fintype.card (Spins r) * Fintype.card (Spins s)

theorem late_pull_cost_nonneg (r s : ℕ) : 0 ≤ latePullCost r s := by
  unfold latePullCost
  positivity

theorem late_frame_pull_jet [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}
    {L : X → Spins r → ℂ} {R : X → Spins s → ℂ} {H : X → Spins r → Spins s → ℂ}
    (hL : ∀ i, LateLabJet (fun y => L y i) z B)
    (hR : ∀ j, LateLabJet (fun y => R y j) z C)
    (hH : ∀ i j, LateLabJet (fun y => H y i j) z G) :
    LateLabJet (lateFramePull L R H) z (latePullCost r s * B*C*G) := by
  have h (i : Spins r) (j : Spins s) := ((hR j).mul (hH i j)).mul (hL i)
  exact (LateLabJet.sum (fun i => LateLabJet.sum (h i))).mono (le_of_eq
    (by unfold latePullCost; ring))

def lateLabPull (p : Shell s → Shell r) (H : Shell s → Spins r → Spins s → ℂ)
    (i : Spins r) (j : Spins s) : Shell s → ℂ :=
  lateFramePull (fun z => lateRestSpin (total (p z)) (p z) i)
    (fun z => lateRestSpin (total z) z j) H

theorem late_lab_pull_jet (r s : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1 : ℝ), ∀ {δ e B G : ℝ} {p : Shell s → Shell r} {z : Shell s},
      δ ∈ Ioc (0 : ℝ) 1 → e ≤ 1 → C/δ^b ≤ B → LateLabRegion δ e z →
      total (p z) = total z → LateMotion p z (B^2) → (∀ a, δ ≤ ‖p z a‖) →
      ∀ H : Shell s → Spins r → Spins s → ℂ,
        (∀ i j, LateLabJet (fun y => H y i j) z G) → ∀ i j,
          LateLabJet (lateLabPull p H i j) z (latePullCost r s * B^4 * G) := by
  obtain ⟨a,C,hC,hl⟩ := late_lab_spin_jet r
  obtain ⟨b,J,hJ,hr⟩ := late_lab_spin_jet s
  let V := 1+C+J
  have hV : 1 ≤ V := by unfold V; linarith
  refine ⟨a+b,V,hV,?_⟩
  intro δ e B G p z hδ he hB hz hp hd hleg H hH i j
  have hB₁ := (late_one_le_price hδ hV).trans hB
  have hC' : C/δ^a ≤ B := (late_lab_enlarge hδ hC
    (show C ≤ V by unfold V; linarith) (by omega : a ≤ a+b)).trans hB
  have hJ' : J/δ^b ≤ B := (late_lab_enlarge hδ hJ
    (show J ≤ V by unfold V; linarith) (by omega : b ≤ a+b)).trans hB
  have hL (u : Spins r) :
      LateLabJet (fun q => lateRestSpin (total q) q i u) (p z) (C/δ^a) :=
    (hl _ hδ _ (hp.symm ▸ hz.future hδ.1) (hp.symm ▸ hz.energy.trans he)
      (hp.symm ▸ hz.mass) hleg).2 i u
  have hR (u : Spins s) :
      LateLabJet (fun q => lateRestSpin (total q) q j u) z (J/δ^b) :=
    (hr _ hδ _ (hz.future hδ.1) (hz.energy.trans he) hz.mass hz.leg).2 j u
  unfold lateLabPull
  refine LateLabJet.mono (B:=latePullCost r s*(B*B^2)*B*G) ?_ (le_of_eq (by ring))
  have hleft (u : Spins r) := LateLabJet.comp hd ((hL u).mono hC') (one_le_pow₀ hB₁)
  apply late_frame_pull_jet
  · exact hleft
  · exact fun u => (hR u).mono hJ'
  · exact hH

end QG.Scalar.Scattering
