import QG.Scalar.Dynamics.Einstein.Response.ResponseShareArc
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJetPass

/-! The signed rotating passes at a shared cutoff. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {u : Amp} {v : ℕ → Amp}

/-- Both colours of a signed pass contribute to the same rotational coefficient. -/
theorem ResponseShareJet.pass {sign : Bool} (hx : ResponseShareJet c W δ a L b x u v)
    (hp : BroadProfilePass C w δ a j sign L x y) (hw : Scheduled W j₀ w) (hW : TrialOnsets W)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) (hA : 0 < A)
    (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ)) :
    ResponseShareJet c W δ a L b y u
      (fun n => if sign then v n + broadShare W δ a (L n) (b n) • broadFreeRotation C w (L n) u
        else v n - broadShare W δ a (L n) (b n) • broadFreeRotation C w (L n) u) := by
  let t : ℝ := if sign then 1 else -1
  obtain ⟨f, g, hf, hg, rfl⟩ := hp
  have ht : |t| ≤ 1 := by cases sign <;> norm_num [t]
  have hF := hx.arc hf hw hW hδ ha hs hA hTop hm ht
  have hG := hF.arc hg hw hW hδ ha hs hA hTop hm ht
  let k (n : ℕ) := broadShare W δ a (L n) (b n)
  let V (z : Bool) (n : ℕ) := broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u
  have hCoefficient :
      (fun n => (v n + t • (k n • V (!sign) n)) + t • (k n • V sign n)) =
      (fun n => if sign then v n + k n • broadFreeRotation C w (L n) u
        else v n - k n • broadFreeRotation C w (L n) u) := by
    funext n
    cases sign
    · change (v n + (-1 : ℝ) • (k n • V true n)) + (-1 : ℝ) • (k n • V false n) =
        v n - k n • (V false n + V true n)
      simp only [neg_one_smul, smul_add]
      abel
    · change (v n + (1 : ℝ) • (k n • V false n)) + (1 : ℝ) • (k n • V true n) =
        v n + k n • (V false n + V true n)
      simp only [one_smul, smul_add, add_assoc]
  exact hCoefficient ▸ hG

end QG.Scalar.Fields
