import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenFixedScaleProducts

/-! Fixed-radius bounds for frozen monomials and for reached minus frozen
monomials. Only the configurations' unweighted Fourier L¹ size is small. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm eLpNorm_cylinderMode_L2_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeMonomial_L1_le_pow from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2
open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private modeSourceNorm_zero_sub_le modeProduct_sub_frozen_ae
  carrierRescaledNorm_add_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTaylorDifference

private abbrev normFactor := ‖(auxFourierNormalization : ℂ)‖ₑ

set_option maxHeartbeats 2800000 in
/-- The degree-dependent factor has a fixed base. The frozen high norm is at
most `a * h`, while the increment has high norm at most `d`. -/
theorem exists_affineFrozen_fixed_scale_monomials (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
    ∀ (n : ℕ) (ε : ℝ) {f g : Fin (n+1) → ModeDensity} {h a d : ℝ≥0∞},
      h < ∞ → 1 ≤ a → a < ∞ → d < ∞ →
      (∀ i l, Measurable (f i l)) → (∀ i l, Measurable (g i l)) →
      (∀ i, modeSourceNorm 0 1 (f i) ≤ h) →
      (∀ i, modeSourceNorm 0 1 (g i) ≤ h) →
      (∀ i, affineFrozenNorm ε m (g i) ≤ a*h) →
      (∀ i, carrierRescaledNorm ε m (f i-g i) ≤ d) →
      affineFrozenNorm ε m (modeMonomial n g) ≤ C*a*((12*normFactor)^n*h^(n+1)) ∧
      affineOrdinaryNorm (modeMonomial n f-modeMonomial n g) ≤ (12*normFactor)^n*h^n*d ∧
      carrierRescaledNorm ε m (modeMonomial n f-modeMonomial n g) ≤
        C^2*a*((12*normFactor)^n*h^n*d) := by
  obtain ⟨C₁,hC₁,hC₁fin,hMixed⟩ := exists_affineFrozen_fixed_scale_products m
  obtain ⟨C₂,_,hC₂fin,hBoth⟩ := exists_affineRescaled_product m
  let C := max C₁ C₂
  let L := 12*normFactor
  have hC : 1 ≤ C := hC₁.trans (le_max_left ..)
  refine ⟨C,hC,max_lt hC₁fin hC₂fin,?_⟩
  intro n
  induction n with
  | zero =>
    intro ε f g h a d _ ha _ _ hf hg _ _ hHigh hDiff
    have hOne : 1 ≤ C^2*a := by simpa only [one_mul] using mul_le_mul' (one_le_pow₀ hC : 1 ≤ C^2) ha
    refine ⟨?_,?_,?_⟩
    · exact (hHigh 0).trans (by
        simp only [pow_zero,one_mul,zero_add,pow_one]
        rw [mul_assoc]
        exact le_mul_of_one_le_left' hC)
    · simp only [pow_zero,one_mul]
      change affineOrdinaryNorm (f 0-g 0) ≤ d
      exact (eLpNorm_cylinderMode_L2_le ε m
        (f := f 0-g 0) (fun l => (hf 0 l).sub (hg 0 l))).trans (hDiff 0)
    · exact (hDiff 0).trans (by
        simp only [pow_zero,one_mul]
        exact le_mul_of_one_le_left' hOne)
  | succ n ih =>
    intro ε f g h a d hh ha haFin hd hf hg hf₀ hg₀ hgH hdH
    let F := modeMonomial n (fun i => f i.succ)
    let G := modeMonomial n (fun i => g i.succ)
    let D := F-G
    let e := f 0-g 0
    let R := L^n
    let X := R*h^(n+1)
    let Y := R*h^n*d
    have hF : ∀ l, Measurable (F l) := modeMonomial_measurable (fun i => hf i.succ)
    have hG : ∀ l, Measurable (G l) := modeMonomial_measurable (fun i => hg i.succ)
    have hD : ∀ l, Measurable (D l) := fun l => (hF l).sub (hG l)
    have he : ∀ l, Measurable (e l) := fun l => (hf 0 l).sub (hg 0 l)
    have hNL : normFactor ≤ L := le_mul_of_one_le_left' (by norm_num)
    have hX : X < ∞ := ENNReal.mul_lt_top
      (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)) (ENNReal.pow_lt_top hh)
    have hF₀ : modeSourceNorm 0 1 F ≤ X :=
      (modeMonomial_L1_le_pow (fun i => hf i.succ) (fun i => hf₀ i.succ)).trans
        (mul_le_mul' (pow_le_pow_left' hNL _) le_rfl)
    have hG₀ : modeSourceNorm 0 1 G ≤ X :=
      (modeMonomial_L1_le_pow (fun i => hg i.succ) (fun i => hg₀ i.succ)).trans
        (mul_le_mul' (pow_le_pow_left' hNL _) le_rfl)
    have hD₀ : modeSourceNorm 0 1 D ≤ 2*X :=
      ((modeSourceNorm_zero_sub_le hF hG).trans (add_le_add hF₀ hG₀)).trans_eq (by ring)
    have he₀ : modeSourceNorm 0 1 e ≤ 2*h :=
      ((modeSourceNorm_zero_sub_le (hf 0) (hg 0)).trans (add_le_add (hf₀ 0) (hg₀ 0))).trans_eq
        (by ring)
    have hDfin := hD₀.trans_lt (ENNReal.mul_lt_top (by norm_num) hX)
    have hefin := he₀.trans_lt (ENNReal.mul_lt_top (by norm_num) hh)
    obtain ⟨hGH,hDL,hDH⟩ := ih ε hh ha haFin hd (fun i => hf i.succ) (fun i => hg i.succ)
      (fun i => hf₀ i.succ) (fun i => hg₀ i.succ) (fun i => hgH i.succ) (fun i => hdH i.succ)
    have heH : carrierRescaledNorm ε m e ≤ d := hdH 0
    have heL : affineOrdinaryNorm e ≤ d := (eLpNorm_cylinderMode_L2_le ε m he).trans heH
    let U := normalizedModeProduct (g 0) D
    let V := normalizedModeProduct e D
    let W := normalizedModeProduct e G
    have hAF : (fun q : PhaseFrequency =>
        (modeMonomial (n+1) f-modeMonomial (n+1) g) q.1 q.2) =ᵐ[phaseFrequencyMeasure]
        fun q => (U+V+W) q.1 q.2 :=
      cylinder_ae_of_mode
        (fun l => ((modeMonomial_measurable hf) l).sub ((modeMonomial_measurable hg) l))
        (fun l => ((normalizedModeProduct_measurable (hg 0) hD l).add
          (normalizedModeProduct_measurable he hD l)).add (normalizedModeProduct_measurable he hG l))
        (modeProduct_sub_frozen_ae (hf 0) (hg 0) hF hG
          ((hf₀ 0).trans_lt hh) ((hg₀ 0).trans_lt hh) (hF₀.trans_lt hX) (hG₀.trans_lt hX))
    have hOrdinaryAdd (p q : ModeDensity) :
        affineOrdinaryNorm (p+q) ≤ affineOrdinaryNorm p + affineOrdinaryNorm q :=
      eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hXY : X*d = h*Y := by
      dsimp only [X,Y,R]
      rw [pow_succ h]
      ring
    have hOneA : 1 ≤ C^2*a := by simpa only [one_mul] using mul_le_mul' (one_le_pow₀ hC : 1 ≤ C^2) ha
    have hCtoA : C ≤ C^2*a := by
      rw [pow_two, mul_assoc]
      exact le_mul_of_one_le_right' (by simpa only [one_mul] using mul_le_mul' hC ha)
    refine ⟨?_,?_,?_⟩
    · have hProd := (hMixed ε (hg 0) hG ((hg₀ 0).trans_lt hh) (hG₀.trans_lt hX)).1
      refine hProd.trans ((mul_le_mul' le_rfl (add_le_add
        (mul_le_mul' le_rfl (mul_le_mul' (hg₀ 0) hGH))
        (mul_le_mul' (le_max_left C₁ C₂) (mul_le_mul' (hgH 0) hG₀)))).trans ?_)
      change normFactor * (2 * (h * (C*a*X)) + C * ((a*h)*X)) ≤
        C*a*(L^(n+1)*h^(n+1+1))
      rw [pow_succ L,pow_succ h (n+1)]
      calc
        _ = 3*(normFactor*(h*(C*a*X))) := by ring
        _ ≤ 12*(normFactor*(h*(C*a*X))) := mul_le_mul' (by norm_num) le_rfl
        _ = _ := by dsimp only [X,R,L]; ring
    · rw [show affineOrdinaryNorm (modeMonomial (n+1) f-modeMonomial (n+1) g) =
          affineOrdinaryNorm (U+V+W) from eLpNorm_congr_ae hAF]
      refine (hOrdinaryAdd (U+V) W).trans
        ((add_le_add (hOrdinaryAdd U V) le_rfl).trans ?_)
      have hU := (affineOrdinaryNorm_normalizedModeProduct (hg 0) hD
        ((hg₀ 0).trans_lt hh) hDfin).trans (mul_le_mul' le_rfl (mul_le_mul' (hg₀ 0) hDL))
      have hV := (affineOrdinaryNorm_normalizedModeProduct he hD hefin hDfin).trans
        (mul_le_mul' le_rfl (mul_le_mul' he₀ hDL))
      have hW := (affineOrdinaryNorm_normalizedModeProduct_right hG he (hG₀.trans_lt hX) hefin).trans
        (mul_le_mul' le_rfl (mul_le_mul' hG₀ heL))
      refine (add_le_add (add_le_add hU hV) hW).trans ?_
      change normFactor*(h*Y) + normFactor*((2*h)*Y) + normFactor*(X*d) ≤
        L^(n+1)*h^(n+1)*d
      rw [hXY,pow_succ L,pow_succ h]
      calc
        _ = 4*(normFactor*(h*Y)) := by ring
        _ ≤ 12*(normFactor*(h*Y)) := mul_le_mul' (by norm_num) le_rfl
        _ = _ := by dsimp only [Y,R,L]; ring
    · rw [show carrierRescaledNorm ε m (modeMonomial (n+1) f-modeMonomial (n+1) g) =
          carrierRescaledNorm ε m (U+V+W) from eLpNorm_congr_ae
            (hAF.mono fun q hq => by simp only [cylinderRescaledMode,hq])]
      refine (carrierRescaledNorm_add_le ε m (U+V) W).trans
        ((add_le_add (carrierRescaledNorm_add_le ε m U V) le_rfl).trans ?_)
      have hU := (hMixed ε (hg 0) hD ((hg₀ 0).trans_lt hh) hDfin).2.1.trans
        (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (hg₀ 0) hDH))
          (mul_le_mul' (le_max_left C₁ C₂) (mul_le_mul' (hgH 0) hDL))))
      have hV := (hBoth ε he hD hefin hDfin).trans
        (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' he₀ hDH))
          (mul_le_mul' (le_max_right C₁ C₂) (mul_le_mul' hD₀ heH))))
      have hW := (hMixed ε hG he (hG₀.trans_lt hX) hefin).2.2.trans
        (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' hG₀ heH))
          (mul_le_mul' (le_max_left C₁ C₂) (mul_le_mul' hGH heL))))
      refine (add_le_add (add_le_add hU hV) hW).trans ?_
      change normFactor * (2*(h*(C^2*a*Y)) + C*((a*h)*Y)) +
        normFactor * (2*((2*h)*(C^2*a*Y)) + C*((2*X)*d)) +
        normFactor * (2*(X*d) + C*((C*a*X)*d)) ≤ C^2*a*(L^(n+1)*h^(n+1)*d)
      have hCa : C*a ≤ C^2*a := mul_le_mul' (le_self_pow₀ hC (by decide)) le_rfl
      calc
        _ = normFactor * (2*(h*(C^2*a*Y)) + C*a*(h*Y)) +
            normFactor * (2*((2*h)*(C^2*a*Y)) + C*(2*(h*Y))) +
            normFactor * (2*(h*Y) + C^2*a*(h*Y)) := by
              have hXY₂ : (2*X)*d = 2*(h*Y) := by rw [mul_assoc,hXY]
              have hXY₃ : (C*a*X)*d = C*a*(h*Y) := by rw [mul_assoc,hXY]
              rw [hXY₂,hXY₃,hXY]
              ring
        _ ≤ normFactor * (2*(h*(C^2*a*Y)) + C^2*a*(h*Y)) +
            normFactor * (2*((2*h)*(C^2*a*Y)) + C^2*a*(2*(h*Y))) +
            normFactor * (2*(C^2*a*(h*Y)) + C^2*a*(h*Y)) := by
              exact add_le_add
                (add_le_add
                  (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' hCa le_rfl)))
                  (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' hCtoA le_rfl))))
                (mul_le_mul' le_rfl (add_le_add
                  (mul_le_mul' le_rfl (le_mul_of_one_le_left' hOneA)) le_rfl))
        _ = _ := by rw [pow_succ L,pow_succ h]; dsimp only [Y,R,L]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
