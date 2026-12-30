import QG.Scalar.Fields.SplitStress.LabSplitWickMode
import QG.Scalar.Fields.SplitStress.LabSplitWickRatio
import QG.Scalar.Fields.SplitStress.LabSplitWhiteShift

/-! Both open legs of the phased Wick mode retain the cutoff support
and its logarithmic bound. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private phasedPlane from QG.Boson.Removal.Pair

set_option autoImplicit false

/-- The real-plane average and both leg reflections preserve the
pointwise bounds supplied by the cutoff and the white shift. -/
theorem labSplitWickMode_price {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) :
    ∃ D ≥ (0 : ℝ), ∀ (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (j : Index) (s : Spins 3) (g : Space3 → ℂ),
        (∀ k, ‖g k‖ ≤ labSplitFourierNormalization) →
        ∀ (e b : Bool) (k l : Space3),
          let z := labSplitWickMode c K h j s g e b (k, l)
          z ≠ 0 →
            (0 < ‖k‖ ∧ ‖k‖ ≤ 2 ∧
              ‖l‖ ≤ ‖k‖ * (2 * Real.sqrt (Real.log (2 + 2 / ‖k‖))) ∧
              ‖z‖ ≤ D * Real.log (2 + 2 / ‖k‖)) ∧
            (0 < ‖l‖ ∧ ‖l‖ ≤ 2 ∧
              ‖k‖ ≤ ‖l‖ * (2 * Real.sqrt (Real.log (2 + 2 / ‖l‖))) ∧
              ‖z‖ ≤ D * Real.log (2 + 2 / ‖l‖)) := by
  obtain ⟨B, hB, hWhite⟩ := labSplitWhiteShift_coeff_norm_le c
  have hN : 0 ≤ labSplitFourierNormalization := by
    unfold labSplitFourierNormalization
    positivity
  let D := B * labSplitFourierNormalization * C
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro h hh hClose j s g hg e b k l z hz
  let P := labSplitWickProfile c K h j s g
  let shell (p : MomentumPair) : Shell 3 := ![-p.1 - p.2, p.1, p.2]
  let supported (x y : ℝ) : Prop :=
    0 < x ∧ x ≤ 2 ∧ y ≤ x * (2 * Real.sqrt (Real.log (2 + 2 / x)))
  have hSupport (p : MomentumPair) (hp : P p ≠ 0) :
      supported ‖p.1‖ ‖p.2‖ ∧ supported ‖p.2‖ ‖p.1‖ := by
    have hCut : cut.weight (shell p) ≠ 0 := by
      intro hOff
      apply hp
      change labSplitWickPair c K h j s p * g (-p.1 - p.2) = 0
      rw [labSplitWickPair_eq_zero_of_weight_eq_zero c K h j s cut
        (fun u hu => hzero u s hu) p hOff, zero_mul]
    have h₁ := labSplitWickRatio cut (shell p) hCut 1 2
    have h₂ := labSplitWickRatio cut (shell p) hCut 2 1
    exact ⟨⟨h₁.1, h₁.2.1, h₁.2.2.1⟩, ⟨h₂.1, h₂.2.1, h₂.2.2.1⟩⟩
  have hPrice (p : MomentumPair) (i : Fin 3) : ‖P p‖ ≤
      D * Real.log (2 + 2 / ‖shell p i‖) := by
    let W := if j = 0 then 2 * labSplitY c h j (shell p 0) (s 0) else 0
    have hW : ‖W‖ ≤ B * Real.sqrt ‖shell p 0‖ := hWhite h hh hClose j (shell p 0) (s 0)
    change ‖(K (shell p) s * W) * g (shell p 0)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (‖K (shell p) s‖ * (B * Real.sqrt ‖shell p 0‖)) * labSplitFourierNormalization :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW (norm_nonneg _)) (hg _)
          (norm_nonneg _) (by positivity)
      _ = (B * labSplitFourierNormalization) * (‖K (shell p) s‖ * Real.sqrt ‖shell p 0‖) :=
        by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hlog (shell p) s i) (mul_nonneg hB hN)).trans_eq
        (by unfold D; ring)
  let q := reflectPair e b (k, l)
  let q' := reflectPair true true q
  have hActive : P q ≠ 0 ∨ P q' ≠ 0 := by
    by_contra! hOff
    apply hz
    change (P q + conj (P q')) / 2 * legPhase e (s 1) * legPhase b (s 2) = 0
    simp [hOff.1, hOff.2]
  have hLive : supported ‖k‖ ‖l‖ ∧ supported ‖l‖ ‖k‖ := by
    rcases hActive with hq | hq'
    · simpa only [q, reflectPair_apply, norm_reflectLeg] using hSupport q hq
    · simpa only [q', q, reflectPair_apply, norm_reflectLeg] using hSupport q' hq'
  have hMode : ‖z‖ ≤ (‖P q‖ + ‖P q'‖) / 2 := by
    change ‖(P q + conj (P q')) / 2 * legPhase e (s 1) * legPhase b (s 2)‖ ≤ _
    simp only [norm_mul, norm_legPhase, mul_one, norm_div, Complex.norm_ofNat]
    simpa only [Complex.norm_conj] using
      div_le_div_of_nonneg_right (norm_add_le (P q) (conj (P q'))) (by norm_num : (0 : ℝ) ≤ 2)
  have hBound {d : ℝ} (hq : ‖P q‖ ≤ d) (hq' : ‖P q'‖ ≤ d) : ‖z‖ ≤ d :=
    hMode.trans ((div_le_div_of_nonneg_right (add_le_add hq hq')
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  have hFirst (p : MomentumPair) : ‖P p‖ ≤ D * Real.log (2 + 2 / ‖p.1‖) := hPrice p 1
  have hSecond (p : MomentumPair) : ‖P p‖ ≤ D * Real.log (2 + 2 / ‖p.2‖) := hPrice p 2
  refine ⟨⟨hLive.1.1, hLive.1.2.1, hLive.1.2.2, hBound ?_ ?_⟩,
    ⟨hLive.2.1, hLive.2.2.1, hLive.2.2.2, hBound ?_ ?_⟩⟩
  · simpa only [q, reflectPair_apply, norm_reflectLeg] using hFirst q
  · simpa only [q', q, reflectPair_apply, norm_reflectLeg] using hFirst q'
  · simpa only [q, reflectPair_apply, norm_reflectLeg] using hSecond q
  · simpa only [q', q, reflectPair_apply, norm_reflectLeg] using hSecond q'

end QG.Scalar.Fields
