import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol
import QG.Scalar.Dynamics.Einstein.Opening.OpeningNearLip
import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed

/-! Admissibility, support, and fixed-scale regularity of the retained opening speed. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (M T : Finset ℕ) {L : ℝ} (hL : 1 ≤ L)

/-- The retained speed is admissible at every label order and has bounded frequency support. -/
theorem opening_speed_support {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (openingSpeed C w δ a j M T hL hf) ∧
      (∀ m, Amplitude (weightAmp (labelWeight m) (openingSpeed C w δ a j M T hL hf))) ∧
      (∀ᵐ k ∂volume, 6*L + L/c.length < ‖k‖ → openingSpeed C w δ a j M T hL hf k = 0) := by
  let v (i : ℕ) := broadNearDirection C w δ a j hL hf i
  have hv (i : ℕ) : Amplitude (v i) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (v i)) :=
    (opening_near_valid C w δ a j hL hf hw i).2
  obtain ⟨hMiddle, hWeight, hSupport⟩ := middle_support C w T hL hf
  refine ⟨amplitude_add (amplitude_sum v M (fun i _ => (hv i).1)) hMiddle, ?_, ?_⟩
  · intro m
    rw [openingSpeed, weighted_amp_add]
    have hSum : weightAmp (labelWeight m) (∑ i ∈ M, v i) =
        ∑ i ∈ M, weightAmp (labelWeight m) (v i) := by
      funext k
      simp only [weightAmp, Finset.sum_apply, Finset.smul_sum]
    change Amplitude (weightAmp (labelWeight m) (∑ i ∈ M, v i) +
      weightAmp (labelWeight m) (middleSpeed C w T hL hf))
    rw [hSum]
    exact amplitude_add (amplitude_sum _ M (fun i _ => (hv i).2 m)) (hWeight m)
  · have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
    have hRadius : 6*L ≤ 6*L + L/c.length :=
      le_add_of_nonneg_right (div_nonneg (zero_le_one.trans hL) hc.le)
    filter_upwards [(Finset.eventually_all M).mpr (fun i _ =>
      opening_near_support C w δ a j hL hf i), hSupport] with k hk hMiddleOut hLarge
    have hNearOut : (∑ i ∈ M, v i) k = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero (fun i hi => hk i hi hLarge)
    change ((∑ i ∈ M, v i) + middleSpeed C w T hL hf) k = 0
    rw [Pi.add_apply, hNearOut, hMiddleOut (hRadius.trans_lt hLarge), add_zero]

/-- The forcing part is admissible at every label order. -/
theorem opening_force_valid {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (openingForce C w δ a j M T hL hf) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (openingForce C w δ a j M T hL hf)) := by
  let v (i : ℕ) := openingNearForce C w δ a j hL hf i
  have hv (i : ℕ) : Amplitude (v i) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (v i)) :=
    (opening_near_valid C w δ a j hL hf hw i).1
  obtain ⟨hMiddle, hWeight, _⟩ := middle_support C w T hL hf
  refine ⟨amplitude_add (amplitude_sum v M (fun i _ => (hv i).1)) hMiddle, ?_⟩
  intro m
  rw [openingForce, weighted_amp_add]
  have hSum : weightAmp (labelWeight m) (∑ i ∈ M, v i) =
      ∑ i ∈ M, weightAmp (labelWeight m) (v i) := by
    funext k
    simp only [weightAmp, Finset.sum_apply, Finset.smul_sum]
  change Amplitude (weightAmp (labelWeight m) (∑ i ∈ M, v i) +
    weightAmp (labelWeight m) (middleSpeed C w T hL hf))
  rw [hSum]
  exact amplitude_add (amplitude_sum _ M (fun i _ => (hv i).2 m)) (hWeight m)

/-- The retained speed is the sum of the force and a purely imaginary diagonal term. -/
theorem opening_speed_diagonal {f : Amp} (hf : Amplitude f) :
    ∃ b : Space3 → ℝ, ∀ᵐ k ∂volume,
      openingSpeed C w δ a j M T hL hf k =
        openingForce C w δ a j M T hL hf k + Complex.I • ((b k : ℂ) • f k) := by
  choose b hb using fun i : ℕ => opening_near_diagonal C w δ a j hL hf i
  refine ⟨fun k => ∑ i ∈ M, b i k, Eventually.of_forall fun k => ?_⟩
  simp only [openingSpeed, openingForce, Pi.add_apply, Finset.sum_apply, hb,
    Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
  abel

local notation "W₂" => weightAmp (labelWeight 2)

/-- At fixed dilation and finite shell lists, the retained speed is Lipschitz on
each ball of the order-two label norm. -/
theorem opening_speed_lip (hδ : 0 < δ) (ha : 0 < a) :
    ∀ D > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        (∀ m, Amplitude (weightAmp (labelWeight m) g)) →
        normAmp (W₂ f) ≤ D → normAmp (W₂ g) ≤ D →
        normAmp (W₂ (openingSpeed C w δ a j M T hL hf - openingSpeed C w δ a j M T hL hg)) ≤
          K * normAmp (W₂ (f - g)) := by
  intro D hD
  choose K hK hNear using fun i : ℕ => opening_near_lip C w hδ ha hD 2 j hL i
  obtain ⟨P, hP, hShell⟩ := middle_polar C w 2
  let p (i : ℕ) := P * wickVertexDyadicStageLength (w.J i)^127 *
    min (L/idealColourCutRadius w i) (idealColourCutRadius w i/L) * L
  have hp (i : ℕ) : 0 ≤ p i := by
    have hStage := zero_le_one.trans (idealColourCut_stage w i).1
    have hRadius := zero_le_one.trans (idealColourCut_radius_one w i)
    have hScale := zero_le_one.trans hL
    dsimp only [p]
    positivity
  have hPolar {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
      (hf₂ : Amplitude (W₂ f)) (hg₂ : Amplitude (W₂ g)) :
      normAmp (W₂ (middlePolarSpeed C w T hL hf hg)) ≤
        (∑ i ∈ T, p i) * normAmp (W₂ f) * normAmp (W₂ g) := by
    let v (i : ℕ) := W₂ (middlePolar C w i hL hf hg)
    have hSum : W₂ (middlePolarSpeed C w T hL hf hg) = ∑ i ∈ T, v i := by
      funext k
      simp only [v, middlePolarSpeed, weightAmp, Finset.sum_apply, Finset.smul_sum]
    rw [hSum]
    calc
      _ ≤ ∑ i ∈ T, normAmp (v i) :=
        normAmp_finset_le T v (fun i _ => (hShell hL i hf hg hf₂ hg₂).1)
      _ ≤ ∑ i ∈ T, p i * normAmp (W₂ f) * normAmp (W₂ g) :=
        Finset.sum_le_sum (fun i _ => (hShell hL i hf hg hf₂ hg₂).2)
      _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
  let Q := (∑ i ∈ T, p i) * (D + D)
  have hPrice : 0 ≤ ∑ i ∈ T, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hQ : 0 ≤ Q := mul_nonneg hPrice (add_nonneg hD.le hD.le)
  refine ⟨(∑ i ∈ M, K i) + Q, add_nonneg (Finset.sum_nonneg (fun i _ => hK i)) hQ, ?_⟩
  intro f g hf hg hfW hgW hfD hgD
  let v (i : ℕ) := broadNearDirection C w δ a j hL hf i - broadNearDirection C w δ a j hL hg i
  let z := middleSpeed C w T hL hf - middleSpeed C w T hL hg
  have hv (i : ℕ) : Amplitude (W₂ (v i)) := by
    dsimp only [v]
    rw [weightAmp_sub]
    exact amplitude_sub ((opening_near_valid C w δ a j hL hf hfW i).2.2 2)
      ((opening_near_valid C w δ a j hL hg hgW i).2.2 2)
  have hz : Amplitude (W₂ z) := by
    dsimp only [z]
    rw [weightAmp_sub]
    exact amplitude_sub ((middle_support C w T hL hf).2.1 2) ((middle_support C w T hL hg).2.1 2)
  have hNearSum : normAmp (∑ i ∈ M, W₂ (v i)) ≤
      (∑ i ∈ M, K i) * normAmp (W₂ (f - g)) := by
    rw [Finset.sum_mul]
    exact (normAmp_finset_le M _ (fun i _ => hv i)).trans
      (Finset.sum_le_sum (fun i _ => hNear i hf hg hfW hgW hfD hgD))
  have hMiddle : normAmp (W₂ z) ≤ Q * normAmp (W₂ (f - g)) :=
    middle_speed_lip C w T hL hPrice hPolar hD.le hf hg (hfW 2) (hgW 2) hfD hgD
  have hDiff : openingSpeed C w δ a j M T hL hf - openingSpeed C w δ a j M T hL hg =
      (∑ i ∈ M, v i) + z := by
    simp only [openingSpeed, v, z, Finset.sum_sub_distrib]
    abel
  have hWeightSum : W₂ (∑ i ∈ M, v i) = ∑ i ∈ M, W₂ (v i) := by
    funext k
    simp only [weightAmp, Finset.sum_apply, Finset.smul_sum]
  rw [hDiff, weighted_amp_add, hWeightSum, add_mul]
  exact (normAmp_add_bound (amplitude_sum _ M (fun i _ => hv i)) hz).trans
    (add_le_add hNearSum hMiddle)

end QG.Scalar.Dynamics.Einstein
