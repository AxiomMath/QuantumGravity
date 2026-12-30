import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeExpansion
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetPartition
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcJet

/-! The quadratic centre update through the two signed colours. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)

set_option autoImplicit false

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {u : Amp} {v : ℕ → Amp}

def broadFreeRotation (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (l : ℝ) (u : Amp) : Amp :=
  broadJetVelocity C w (broadJetIndices w.d false l) l u +
    broadJetVelocity C w (broadJetIndices w.d true l) l u

private theorem broad_free_arc (h : BroadFreeExpansion c W L b x u v)
    {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp} (hf : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) (ht : |t| ≤ 1) :
    BroadFreeExpansion c W L b (fun n => f n t) u
      (fun n => v n + t • broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u) := by
  let q (n : ℕ) := broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u
  have hq : MiddleInput (broadJetCost W L) q :=
    broad_jet_velocity C hw hL (fun n => broadJetIndices w.d z (L n)) h.linear
  have hStep : MiddleInput (broadJetCost W L) (fun n => t • q n) := by
    refine broad_input_mono (broad_input_smul hq (fun _ => t)) (.of_forall fun n => ?_)
    exact mul_le_of_le_one_left (zero_le_one.trans (broad_jet_cost W L n)) ht
  have hScaled := broad_input_smul hStep (fun n => (b n)^2)
  refine ⟨h.entry.arc hw hL hf ht, h.linear, broad_input_add h.quadratic hStep, ?_⟩
  have hArcError : MiddleInput (fun n => (b n)^2 * ((broadJetCost W L n)^2 * |b n|))
      (fun n => f n t - x n - (b n)^2 • (t • q n)) := by
    refine ⟨fun n => amplitude_sub (amplitude_sub (hf.valid n t) (h.entry.input.valid n))
      (hScaled.valid n), ?_, ?_⟩
    · intro n m
      rw [weightAmp_sub, weightAmp_sub]
      exact amplitude_sub (amplitude_sub (hf.weighted n t m) (h.entry.input.weighted n m))
        (hScaled.weighted n m)
    · intro m
      obtain ⟨K, hK, hJet⟩ :=
        broad_soft_jet hf hw hδ ha h.entry hsmall hm hL h.linear (h.first hsmall) m
      refine ⟨K, hK, ?_⟩
      filter_upwards [hJet] with n ⟨hl, I, hI, hNorm⟩
      have hIndex : I = broadJetIndices w.d z (L n) :=
        Finset.ext fun i => (hI i).trans (broad_jet_indices w.d z hl i).symm
      dsimp only [q]
      rw [broad_jet_velocity_eq C w _ hl h.linear.1]
      simpa only [hIndex, broadJetCost] using hNorm t (abs_le.mp ht)
  have hError :
      (fun n => f n t - (b n • u + (b n)^2 • (v n + t • q n))) =
        (fun n => (x n - (b n • u + (b n)^2 • v n)) + (f n t - x n - (b n)^2 • (t • q n))) := by
    funext n
    rw [smul_add]
    abel
  change MiddleInput _ (fun n => f n t - (b n • u + (b n)^2 • (v n + t • q n)))
  rw [hError]
  exact broad_input_add h.error hArcError

theorem BroadFreeExpansion.pass {sign : Bool} (h : BroadFreeExpansion c W L b x u v)
    (hp : BroadProfilePass C w δ a j sign L x y) (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) :
    BroadFreeExpansion c W L b y u
      (fun n => if sign then v n + broadFreeRotation C w (L n) u else v n - broadFreeRotation C w (L n) u) := by
  let t : ℝ := if sign then 1 else -1
  obtain ⟨f, g, hf, hg, rfl⟩ := hp
  have ht : |t| ≤ 1 := by cases sign <;> norm_num [t]
  have hF := broad_free_arc h hf hw hδ ha hL hsmall hm ht
  have hG := broad_free_arc hF hg hw hδ ha hL hsmall hm ht
  have hCoefficient :
      (fun n => (v n + t • broadJetVelocity C w (broadJetIndices w.d (!sign) (L n)) (L n) u) +
        t • broadJetVelocity C w (broadJetIndices w.d sign (L n)) (L n) u) =
      (fun n => if sign then v n + broadFreeRotation C w (L n) u else v n - broadFreeRotation C w (L n) u) := by
    funext n
    let V₀ := broadJetVelocity C w (broadJetIndices w.d false (L n)) (L n) u
    let V₁ := broadJetVelocity C w (broadJetIndices w.d true (L n)) (L n) u
    cases sign
    · change (v n + (-1 : ℝ) • V₁) + (-1 : ℝ) • V₀ = v n - (V₀ + V₁)
      simp only [neg_one_smul]
      abel
    · change (v n + (1 : ℝ) • V₀) + (1 : ℝ) • V₁ = v n + (V₀ + V₁)
      simp only [one_smul, add_assoc]
  exact hCoefficient ▸ hG

end QG.Scalar.Dynamics.Radiation
