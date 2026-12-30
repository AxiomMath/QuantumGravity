import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairColumn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonCentre

/-! The integrated ordinary field on the exact displaced closing pair. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

variable {c : Constants} {x : Realized c}

private theorem closing_pair_subpower_mul {L F G : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hF : subpower atTop L F 0) (hG : subpower atTop L G 0) :
    subpower atTop L (fun n => F n * G n) 0 := by
  intro ε hε
  filter_upwards [hF (ε/2) (half_pos hε), hG (ε/2) (half_pos hε),
    hL.eventually (eventually_gt_atTop (0 : ℝ))] with n h₁ h₂ hLn
  simp only [abs_mul, zero_add] at h₁ h₂ ⊢
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (Real.rpow_nonneg hLn.le _)).trans_eq
    (by rw [← Real.rpow_add hLn, add_halves])

/-- The laboratory displacement difference of the exact positive-phase
bare closing pair, before the registered map. -/
def rareReturn_closing_pairDisplacementDifference (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) (T L b : ℝ) : x.H.E :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let τ := -1 / c.hbar
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  let pair := (x.F.scaling L) (rareReturn_centeredFreeColumn A S B z T L)
  S.displacement (((b^2 : ℝ) : ℂ) • X) pair - pair

/-- Integrating the field of the restored displacement on the exact bare
closing pair costs one count-scale factor at every fixed incident order. -/
theorem rareReturn_closing_pair_displacement_graph (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0)) (m : ℕ) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound m
        ((x.F.scaling (L n)).symm (rareReturn_closing_pairDisplacementDifference A S B z T (L n) (b n)))
        (E n * countScale L b n) := by
  obtain ⟨δ, M, hδ, hδM, hf⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨C₀, hC₀, hDrift⟩ := rareReturn_closing_normalized_drift A hδ hM
  obtain ⟨C, D₁, _, hC, hD₁, _, hTaylor⟩ :=
    rareReturn_closing_restored_centre_taylor S c.quantum m
  obtain ⟨E, hE, hPair⟩ := rareReturn_closing_pair_column_graph A S B hF hx z hz hscalar T L b
    hsmall hcount (p := ((2*m+2 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  let H u := rareReturn_annularLog δ u
  let r u := δ / (2*H u)
  let R u := 2*(1+M)*H u
  let W u (j : ℕ) := (1+R u)^j * (1+(r u)^(-3/4 : ℝ))
  let τ := -1 / c.hbar
  let N := 2*normAmp (amplitude c.hbar z)
  let Z u := (C₀ * |τ| * N^2) * (H u)^4
  let P u := (3 + C*(c.hbar*R u*W u m*Z u) + c.hbar*R u*(Z u)^2)^m
  let J u := P u * (D₁ * W u (2*m+2) * Z u)
  have hH₀ (u : ℝ) : 0 < H u := zero_lt_one.trans_le (le_max_left _ _)
  have hr (u : ℝ) : 0 < r u := by dsimp only [r]; positivity [hH₀ u]
  have hR₀ (u : ℝ) : 0 ≤ R u := by dsimp only [R]; positivity [hH₀ u]
  have hZ₀ (u : ℝ) : 0 ≤ Z u := by dsimp only [Z]; positivity
  have hW₀ (u : ℝ) (j : ℕ) : 0 ≤ W u j := by dsimp only [W]; positivity [(hr u).le, hR₀ u]
  have hJ₀ (u : ℝ) : 0 ≤ J u := by
    dsimp only [J, P]
    positivity [c.quantum, hR₀ u, hW₀ u m, hW₀ u (2*m+2), hZ₀ u]
  have hH : subpower atTop id H 0 := rareReturn_scheduledClosing_annularLog_subpower hδ
  have hR : subpower atTop id R 0 := radialSubpower_mul (radialSubpower_const _) hH
  have hInv : subpower atTop id (fun u => (r u)^(-3/4 : ℝ)) 0 := by
    have he (u : ℝ) : (r u)^(-3/4 : ℝ) = ((2/δ)*H u)^(3/4 : ℝ) := by
      rw [neg_div, Real.rpow_neg_eq_inv_rpow]
      congr 1
      dsimp only [r]
      rw [inv_div]
      ring
    simp only [he]
    exact radialSubpower_rpow (by norm_num) (radialSubpower_mul (radialSubpower_const _) hH)
      (Eventually.of_forall fun u => by positivity [(hH₀ u).le])
  have hW (j : ℕ) : subpower atTop id (fun u => W u j) 0 :=
    radialSubpower_mul (freePrice_nat (freePrice_add (radialSubpower_const 1) hR)
      (fun u => by positivity [hR₀ u]) j) (freePrice_add (radialSubpower_const 1) hInv)
  have hZ : subpower atTop id Z 0 :=
    radialSubpower_mul (radialSubpower_const _) (freePrice_nat hH (fun u => (hH₀ u).le) 4)
  have hJ : subpower atTop id J 0 := by
    dsimp only [J, P]
    repeat' first
      | assumption
      | apply hW
      | apply radialSubpower_const
      | apply freePrice_add
      | apply radialSubpower_mul
      | apply freePrice_nat
      | intro u; positivity [c.quantum, hR₀ u, hW₀ u m, hZ₀ u]
  have hJ' : subpower atTop L (fun n => J (L n)) 0 :=
    fun ε hε => hsmall.1.eventually (hJ ε hε)
  refine ⟨fun n => J (L n) * E n, closing_pair_subpower_mul hsmall.1 hJ' hE, ?_⟩
  filter_upwards [hPair, hsmall.1.eventually (eventually_gt_atTop (0 : ℝ)),
    hcount.eventually (ge_mem_nhds zero_lt_one)] with n hPairₙ hL hs
  let g := L n • dilate (L n) (amplitude c.hbar z)
  let t := L n*T
  let q := freeFlight t g
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  let F := (L n)⁻¹ • dilate (L n)⁻¹ X
  let a := rareReturn_centeredFreeColumn A S B z T (L n)
  let pair := (S.scaling (L n)) a
  let s := countScale L b n
  have hs₀ : 0 ≤ s := mul_nonneg hL.le (sq_nonneg _)
  have hN : 0 ≤ N := by dsimp only [N, normAmp]; positivity
  obtain ⟨hg, hq, hgs, hqs, hNg, hNq⟩ := closing_nonlinear_lab_inputs hz.1 hf T hL
  obtain ⟨hX, hF₀, hBand, hSize⟩ := hDrift hL B g q t τ N hN
    (shift_support hg hgs) (shift_support hq hqs) hNg hNq
  change normAmp F ≤ C₀ * H (L n)^4 * |τ| * N^2 at hSize
  have hSize' : normAmp F ≤ Z (L n) := hSize.trans_eq (by dsimp only [Z]; ring)
  obtain ⟨y, hy, hyN⟩ := hPairₙ
  have hy' : Graph ((S.fock c.hbar).energy.power ((2*m+2 : ℕ) : ℝ))
      ((S.scaling (L n)).symm pair) y := by
    rw [hF] at hy
    rwa [show pair = (S.scaling (L n)) a from rfl, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨_, _, hRem⟩ := hTaylor hL hX (hr (L n)) (hR₀ (L n)) hBand hy'
  obtain ⟨⟨w, hw, hwN⟩, _⟩ := hRem (b n) hs
  refine ⟨w, ?_, hwN.trans ?_⟩
  · dsimp only [rareReturn_closing_pairDisplacementDifference]
    rw [hF, map_sub]
    exact hw
  · change s * ((3 + C*(c.hbar*R (L n)*W (L n) m*normAmp F) +
      c.hbar*R (L n)*(normAmp F)^2)^m * (D₁*W (L n) (2*m+2)*normAmp F*‖y‖))
        ≤ (J (L n)*E n)*s
    calc
      _ ≤ s * (P (L n) * (D₁*W (L n) (2*m+2)*Z (L n)*E n)) := by
        dsimp only [P]
        gcongr
        all_goals try dsimp only [normAmp]
        all_goals positivity [c.quantum, hR₀ (L n), hW₀ (L n) m, hW₀ (L n) (2*m+2), hZ₀ (L n)]
      _ = _ := by dsimp only [J]; ring

end QG.Scalar.Fields
