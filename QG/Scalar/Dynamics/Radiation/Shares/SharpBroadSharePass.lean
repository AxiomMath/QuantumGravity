import QG.Scalar.Dynamics.Radiation.Shares.BroadShareJet
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareKick
import QG.Scalar.Dynamics.Radiation.Shares.BroadSharePrimitive

/-! The signed rotating passes and the translated impulse at a shared cutoff. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {u : Amp} {v : ℕ → Amp}

/-- Both colours of a signed pass contribute to the same rotational coefficient. -/
theorem BroadShareExpansion.pass {sign : Bool} (hx : BroadShareExpansion c W δ a L b x u v)
    (hp : BroadProfilePass C w δ a j sign L x y) (hw : Scheduled W j₀ w) (hW : TrialOnsets W)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) (hA : 0 < A)
    (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ)) :
    BroadShareExpansion c W δ a L b y u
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

/-- The translated impulse changes the quadratic coefficient by the difference
of the shared primitives at the outgoing and incoming linear labels. -/
theorem BroadShareExpansion.impulse {B : Shear c} {j' : ℕ → ℕ} {A' : ℝ} {z : Label} {p q : ℕ → Amp}
    (hx : BroadShareExpansion c W δ a L b x u v)
    (hp : BroadProfilePass C w δ a j false L x p)
    (hq : BroadProfilePass C w δ a j' true L (broadKick B L b z p) q)
    (hz : Annular (amplitude c.hbar z)) (hw : Scheduled W j₀ w) (hW : TrialOnsets W)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) (hA : 0 < A)
    (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ)) (hA' : 0 < A')
    (hTop' : ∀ᶠ n in atTop, r (j' n) ≤ A'*L n)
    (hm' : ∀ᶠ n in atTop, r (j' n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ)) :
    BroadShareExpansion c W δ a L b q (u + amplitude c.hbar z)
      (fun n => v n +
        broadSharePrimitive C w B (broadShare W δ a (L n) (b n)) (L n) (u + amplitude c.hbar z) -
        broadSharePrimitive C w B (broadShare W δ a (L n) (b n)) (L n) u) := by
  have hIn := hx.pass hp hw hW hδ ha hs hA hTop hm
  have hKick := hIn.kick B z hz hs.1 (hs.2.mono_right nhdsWithin_le_nhds)
    (broad_share_rate (W := W) hδ ha hs)
  have hOut := hKick.pass hq hw hW hδ ha hs hA' hTop' hm'
  convert hOut using 1
  funext n
  simp only [broadSharePrimitive, Bool.false_eq_true, ite_false, ite_true]
  abel

end QG.Scalar.Dynamics.Radiation
