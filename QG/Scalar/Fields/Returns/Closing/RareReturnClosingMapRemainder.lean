import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPositivePowers

/-! The registered map defect of the exact restored closing remainder. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

variable {c : Constants} {x : Realized c}

/-- The exact quadratic displacement removed from the free closing word. -/
def rareReturn_closing_restoreDisplacement (A : Shear c) (S : Sectors x.H)
    (z : Label) (T L b : ℝ) : x.H.E ≃ₗᵢ[ℂ] x.H.E :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let τ := -1 / c.hbar
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  S.displacement (((b^2 : ℝ) : ℂ) • X)

/-- The laboratory remainder with the canonical phase, vacuum and bare pair
of `RareReturnClosingNonlinearPhysical`. -/
def rareReturn_closing_compensatedRemainder (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) (T L b : ℝ) : x.H.E :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let P := rareReturn_closing_restoreDisplacement A S z T L b
  let Y := A.W S B (-((b : ℂ) • q)) (x.F.free t (A.W S B ((b : ℂ) • g) S.vac))
  let phase := rareReturn_centeredFreePhase A S B z T L b
  let pair := (x.F.scaling L) (rareReturn_centeredFreeColumn A S B z T L)
  P.symm (phase⁻¹ • Y) - (S.vac + (b : ℂ) • pair)

set_option maxHeartbeats 1400000 in
/-- The literal `Kmap` graph. The installed carry is required only on the
restored laboratory remainder at its fixed input order. -/
theorem rareReturn_closing_map_price_of_scaled_carry (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0))
    (hCarry : ∃ p C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      let R := rareReturn_closing_compensatedRemainder A S B z T (L n) (b n)
      let u := rareReturn_closing_restoreDisplacement A S z T (L n) (b n) R
      let D := (x.F.scaling (L n)).symm
      ∀ {y : x.H.E}, Graph (x.F.energy.power p) (D u) y →
        x.F.energy.graphBound (1/2) (D (x.energyMap (x.J u))) (C*‖y‖)) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      let R := rareReturn_closing_compensatedRemainder A S B z T (L n) (b n)
      let P := rareReturn_closing_restoreDisplacement A S z T (L n) (b n)
      let D := (x.F.scaling (L n)).symm
      let V := (x.J.trans x.energyMap).trans D
      x.F.energy.graphBound (1/2) (V (P R) - D R) (E n * (b n^2 + |b n| * countScale L b n)) := by
  obtain ⟨p, C, hC, hCarry⟩ := hCarry
  obtain ⟨m, hm⟩ := exists_nat_ge (max p 1)
  have hp : p ≤ (m : ℝ) := (le_max_left _ _).trans hm
  have hhalf : (1/2 : ℝ) ≤ (m : ℝ) :=
    (show (1/2 : ℝ) ≤ 1 by norm_num).trans ((le_max_right _ _).trans hm)
  obtain ⟨E, hE, hRem⟩ := rareReturn_closing_positive_power_remainder A S B hF hx z hz hscalar
    T L b hsmall hcount m
  obtain ⟨δ, M, hδ, hδM, hf⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨C₀, hC₀, hDrift⟩ := rareReturn_closing_normalized_drift A hδ hM
  obtain ⟨C₁, hC₁, hDisplacement⟩ := rareReturn_closing_annular_displacement_power S c.quantum m
  let H u := rareReturn_annularLog δ u
  let r u := δ / (2*H u)
  let R u := 2*(1+M)*H u
  let W u := (1+R u)^m * (1+(r u)^(-3/4 : ℝ))
  let τ := -1 / c.hbar
  let N := 2*normAmp (amplitude c.hbar z)
  let Z u := (C₀ * |τ| * N^2) * (H u)^4
  let G u := (3 + C₁*(c.hbar*R u*W u*Z u) + c.hbar*R u*(Z u)^2)^m
  have hH₀ (u : ℝ) : 0 < H u := zero_lt_one.trans_le (le_max_left _ _)
  have hr (u : ℝ) : 0 < r u := by dsimp only [r]; positivity [hH₀ u]
  have hR₀ (u : ℝ) : 0 ≤ R u := by dsimp only [R]; positivity [hH₀ u]
  have hZ₀ (u : ℝ) : 0 ≤ Z u := by dsimp only [Z]; positivity
  have hW₀ (u : ℝ) : 0 ≤ W u := by dsimp only [W]; positivity [(hr u).le, hR₀ u]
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
  have hW : subpower atTop id W 0 :=
    radialSubpower_mul (freePrice_nat (freePrice_add (radialSubpower_const 1) hR)
      (fun u => by positivity [hR₀ u]) m) (freePrice_add (radialSubpower_const 1) hInv)
  have hZ : subpower atTop id Z 0 :=
    radialSubpower_mul (radialSubpower_const _) (freePrice_nat hH (fun u => (hH₀ u).le) 4)
  have hG : subpower atTop id G 0 := by
    dsimp only [G]
    repeat' first
      | assumption
      | apply radialSubpower_const
      | apply freePrice_add
      | apply radialSubpower_mul
      | apply freePrice_nat
      | intro u; positivity [c.quantum, hR₀ u, hW₀ u, hZ₀ u]
  have hPrice : subpower atTop L (fun n => C*G (L n) + 1) 0 :=
    fun ε hε => hsmall.1.eventually
      ((freePrice_add (radialSubpower_mul (radialSubpower_const C) hG) (radialSubpower_const 1)) ε hε)
  refine ⟨fun n => (C*G (L n)+1)*E n, closing_pair_subpower_mul hsmall.1 hPrice hE, ?_⟩
  filter_upwards [hRem, hCarry, hsmall.1.eventually (eventually_gt_atTop (0 : ℝ)),
    hcount.eventually (ge_mem_nhds zero_lt_one)] with n hRemₙ hCarryₙ hL hs
  let g := L n • dilate (L n) (amplitude c.hbar z)
  let t := L n*T
  let q := freeFlight t g
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  let F := (L n)⁻¹ • dilate (L n)⁻¹ X
  let P := rareReturn_closing_restoreDisplacement A S z T (L n) (b n)
  let v := rareReturn_closing_compensatedRemainder A S B z T (L n) (b n)
  let D := (x.F.scaling (L n)).symm
  let s := countScale L b n
  have hs₀ : 0 ≤ s := mul_nonneg hL.le (sq_nonneg _)
  have hN : 0 ≤ N := by dsimp only [N, normAmp]; positivity
  obtain ⟨hg, hq, hgs, hqs, hNg, hNq⟩ := closing_nonlinear_lab_inputs hz.1 hf T hL
  obtain ⟨hX, hValid, hBand, hSize⟩ := hDrift hL B g q t τ N hN
    (shift_support hg hgs) (shift_support hq hqs) hNg hNq
  change normAmp F ≤ C₀ * H (L n)^4 * |τ| * N^2 at hSize
  have hSize' : normAmp F ≤ Z (L n) := hSize.trans_eq (by dsimp only [Z]; ring)
  have hScaled : D v =
      vacuumPositive S.vac (rareReturn_centeredFreeWord A S B z T (L n) (b n)) -
        (S.vac + (b n : ℂ) • rareReturn_centeredFreeColumn A S B z T (L n)) := by
    have hvac : ((S.fock c.hbar).scaling (L n)).symm S.vac = S.vac :=
      (S.scaling (L n)).symm_apply_eq.mpr (S.scaling_vac hL).symm
    dsimp only [D, v, rareReturn_closing_compensatedRemainder]
    rw [hF]
    simp only [map_sub, map_add, map_smul, hvac,
      LinearIsometryEquiv.symm_apply_apply]
    change (rareReturn_centeredFreePhase A S B z T (L n) (b n))⁻¹ •
      rareReturn_centeredFreeWord A S B z T (L n) (b n) - _ = _
    rw [rareReturn_centeredFreePhase_apply]
  obtain ⟨y, hy, hyN⟩ := hRemₙ
  rw [← hScaled] at hy
  have hyS : Graph ((S.fock c.hbar).energy.power m) ((S.scaling (L n)).symm v) y := by
    dsimp only [D] at hy
    rw [hF] at hy
    exact hy
  have hBand' : ∀ᵐ k ∂volume, ¬(r (L n) ≤ ‖k‖ ∧ ‖k‖ ≤ R (L n)) →
      (s • F) k = 0 := hBand.mono fun k h hk => by
    rw [Pi.smul_apply, show F k = 0 from h hk, smul_zero]
  have hLabel : normAmp (s • F) ≤ Z (L n) := by
    change normAmp ((s : ℂ) • F) ≤ _
    rw [← ampLp_norm (amplitude_smul _ hValid), ampLp_smul _ hValid, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hs₀, ampLp_norm hValid]
    exact (mul_le_of_le_one_left (by dsimp only [normAmp]; positivity) hs).trans hSize'
  obtain ⟨a, ha, haN⟩ := hDisplacement (hr (L n)) (hR₀ (L n))
    (amplitude_smul (s : ℂ) hValid) hBand' hyS
  have hRestore : D (P v) = S.displacement (s • F) ((S.scaling (L n)).symm v) := by
    dsimp only [D, P, rareReturn_closing_restoreDisplacement]
    rw [hF]
    exact rareReturn_closing_displacement_scale S hL (b n) hX v
  have haS : Graph (x.F.energy.power m) (D (P v)) a := by
    rw [hRestore, hF]
    exact ha
  change ‖a‖ ≤ (3 + C₁*(c.hbar*R (L n)*W (L n)*normAmp (s • F)) +
    c.hbar*R (L n)*(normAmp (s • F))^2)^m * ‖y‖ at haN
  have hNorm₀ : 0 ≤ normAmp (s • F) := by dsimp only [normAmp]; positivity
  have hEnergy₀ : 0 ≤ c.hbar*R (L n) := mul_nonneg c.quantum.le (hR₀ _)
  have hLinear : c.hbar*R (L n)*W (L n)*normAmp (s • F) ≤ c.hbar*R (L n)*W (L n)*Z (L n) :=
    mul_le_mul_of_nonneg_left hLabel (mul_nonneg hEnergy₀ (hW₀ _))
  have hSquare := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNorm₀ hLabel 2) hEnergy₀
  have hBase := add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hLinear hC₁.le) 3) hSquare
  have haPrice : ‖a‖ ≤ G (L n) * ‖y‖ := haN.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity [hEnergy₀, hW₀ (L n), hNorm₀]) hBase m) (norm_nonneg _))
  have hE₀ := (freeOrbit x.F c.quantum).positive
  obtain ⟨a', ha', ha'N⟩ := powerMono hE₀ hp haS
  obtain ⟨y', hy', hy'N⟩ := powerMono hE₀ hhalf hy
  obtain ⟨w, hw, hwN⟩ := hCarryₙ ha'
  refine ⟨w-y', graphSub hw hy', (norm_sub_le _ _).trans ?_⟩
  calc
    _ ≤ C*(G (L n)*‖y‖) + ‖y‖ :=
      add_le_add (hwN.trans (mul_le_mul_of_nonneg_left (ha'N.trans haPrice) hC)) hy'N
    _ = (C*G (L n)+1)*‖y‖ := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left hyN
      dsimp only [G]
      positivity [c.quantum, hR₀ (L n), hW₀ (L n), hZ₀ (L n)]

end QG.Scalar.Fields
