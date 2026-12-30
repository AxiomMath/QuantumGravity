import QG.Scalar.Fields.Newton.Angular.HighAngularPrice
import QG.Scalar.Integration.Propagation.RegisteredConeMesh

/-! Choose the angular tolerance of the common trial with its two
controlled polynomials, followed by the paid physical windows. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical Canonical.CellRegion Canonical.RadialDelay Scattering
open QG.Scalar.Integration.RegisteredContinuation (coneWidthPrice exists_paid_cone_stages)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The polynomial and the weak derivatives on the selected cone
use the same first edge. Both polynomial onsets and the inverse
tolerance cost are paid after choosing the tolerance. -/
theorem high_angular_stages {c : Constants} (x : Realized c) (C₀ : ℝ) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ → a ≤ 4 →
      ∀ (b ℓ : ℕ → ℝ) (J : ℕ) (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j),
      (∀ j ≥ J, bmin ≤ b j) →
      ∀ (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hℓ : ∀ j ≥ J, 1 ≤ ℓ j),
      ∃ (F : Profiles) (T : ∀ j : {j : ℕ // J ≤ j},
        TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) (hJ.trans j.property)
          (hb j j.property) (hbj j j.property) (zero_lt_one.trans_le (hℓ j j.property))
          (trialOrderedEinsteinTerms c j)),
      F.step = trialProfiles.step ∧ F.turn = trialProfiles.turn ∧ F.lambda = trialProfiles.lambda ∧
      F.epsilon ≤ trialProfiles.epsilon ∧
      (∀ j, (T j).controls ∧ ∀ ε, 0 < ε → ε ≤ F.epsilon j →
        HighAngularPrice c a (hJ.trans j.property) (hb j j.property) (hbj j j.property)
          (zero_lt_one.trans_le (hℓ j j.property)) (T j).saturation ε) ∧
      ∀ {B εM high δ : ℝ}, 0 < B → 0 < εM → 0 < high → δ ∈ Ioo 0 1 →
      ∀ (fastStart : ℕ) (floor : ℝ) (cost : ℕ → ℝ),
      ∃ (W : Windows) (M : RadialDelay.UpperMesh) (C : CellReserve.Blocks M),
        W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧ M.B = B ∧ M.ε = εM ∧ C.a = a ∧
        1 ≤ C.Eres ∧ floor < C.Eres ∧ 4 / c.mass ≤ C.Eres ∧
        16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
        (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        ∀ r ≥ scale C.trialPower, ∃ hj : J ≤ W.stage r, let j := ⟨W.stage r,hj⟩
          (T j).onset ≤ r ∧
          trialOrderedGramCutWidth c j 1 (T j).saturation (T j).slack (j.val ^ 4) ≤ r ∧
          Real.exp ((j.val : ℝ)^4) ≤ r ∧ coneWidthPrice F j ≤ r ∧ cost j ≤ r := by
  obtain ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,hStages⟩ := exists_paid_cone_stages x C₀
  refine ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,?_⟩
  intro a ha ha₀' h4 b ℓ J hJ hb hbmin hbj hℓ
  obtain ⟨S,_,hPick⟩ := hStages ha ha₀' h4 b ℓ J hJ hb hbmin hbj
    (fun j hj => zero_lt_one.trans_le (hℓ j hj))
  choose cap hCap price using fun j : {j : ℕ // J ≤ j} =>
    high_angular_price c ha (hJ.trans j.property) (hb j j.property) (hbj j j.property)
      (hℓ j j.property) (S j).saturation (S j).saturation_zero
  obtain ⟨F,T,hStep,hTurn,hLambda,hSmall,hT,hPay⟩ := hPick (fun _ => 1) cap hCap
  refine ⟨F,T,hStep,hTurn,hLambda,hSmall,?_,hPay⟩
  intro j
  obtain ⟨hControl,hSame,_,_,hε,_⟩ := hT j
  refine ⟨hControl,?_⟩
  intro ε hPos hLe
  rw [hSame]
  exact price j ε hPos (hLe.trans_lt hε)

end QG.Scalar.Fields
