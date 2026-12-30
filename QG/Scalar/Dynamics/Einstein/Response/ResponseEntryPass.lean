import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryArc
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJetPass

/-! Compose both colour arcs in the signed order on a response entry. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)

set_option autoImplicit false

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {u : Amp} {v : ℕ → Amp}

/-- Carry the weighted response expansion through both colours of the pass. -/
theorem ResponseEntryJet.pass {sign : Bool} (h : ResponseEntryJet c W L b x u v)
    (hp : BroadProfilePass C w δ a j sign L x y) (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) :
    ResponseEntryJet c W L b y u
      (fun n => if sign then v n + broadFreeRotation C w (L n) u else v n - broadFreeRotation C w (L n) u) := by
  let t : ℝ := if sign then 1 else -1
  obtain ⟨f, g, hf, hg, rfl⟩ := hp
  have ht : |t| ≤ 1 := by cases sign <;> norm_num [t]
  have hF := h.arc hf hw hδ ha hL hsmall hm ht
  have hG := hF.arc hg hw hδ ha hL hsmall hm ht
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

end QG.Scalar.Fields
