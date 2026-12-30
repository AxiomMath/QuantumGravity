import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonLastKickCentered
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonCentre
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBand

/-! Joint occupation and energy moments of the original closing kick. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private configuration_support normAmp_configuration undilated_configuration_support
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private freePrice_add freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening

private theorem reached_annular_joint_lineFlow {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → 0 ≤ R → ∀ {g : Amp}, Amplitude g →
      (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
      let W := (1+R)^m * (1+r^(-3/4 : ℝ))
      RareReturnOrderedPowerFlow (S.jointEnergy h 1) (fun β => S.displacement (β • g)) m
        ((3 + C*((h*R+1)*W*normAmp g) + (h*R+1)*(normAmp g)^2)^m) := by
  obtain ⟨C, hC, hDispl⟩ := rareReturn_reached_annular_displacement_joint_power S hh m
  refine ⟨C, hC, ?_⟩
  intro r R hr hR g hg hBand W β hβ v z hz
  have hβ₀ : |β| ≤ 1 := abs_le.mpr hβ
  have hf := line_valid hg β
  have hSupport : ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → (β • g) k = 0 := by
    filter_upwards [hBand] with k hk hk'
    simp [hk hk']
  have hN : normAmp (β • g) ≤ normAmp g := by
    change Amplitude ((β : ℂ) • g) at hf
    change normAmp ((β : ℂ) • g) ≤ normAmp g
    rw [← ampLp_norm hf, ampLp_smul _ hg, norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hg]
    exact mul_le_of_le_one_left (by dsimp [normAmp]; positivity) hβ₀
  obtain ⟨y, hy, hyN⟩ := hDispl hr hR hf hSupport hz
  refine ⟨y, hy, hyN.trans ?_⟩
  gcongr
  all_goals try dsimp [normAmp]
  all_goals positivity

set_option maxHeartbeats 1600000 in
/-- At every fixed integer order, the exact last kick preserves the
comoving joint energy and occupation graph of the displacement-centered input with a subpower
price. The drift translation uses a polynomial estimate throughout the
unit count window. -/
theorem rareReturn_closing_reached_postKick_joint_graph {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (m : ℕ) {δ M N : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) {q : Amp}, Amplitude q →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
        ‖shift q‖ ≤ L*N →
        ∀ (b : ℝ), L*b^2 ≤ 1 → ∀ {v y : H.E},
          Graph ((S.jointEnergy c.hbar 1).power m) v y →
          (S.jointEnergy c.hbar 1).graphBound m
            ((S.scaling L).symm
              (A.W S B (-((b : ℂ) • q)) (S.displacement ((b : ℂ) • q) (S.scaling L v))))
            (G L * ‖y‖) := by
  let τ := 1/c.hbar
  obtain ⟨C, hC, hQuad⟩ := relativeEntry_annular_quadratic_jointGraph A S hδ hM
  obtain ⟨F, hF, hDrift⟩ := rareReturn_annular_drift A hδ hM
  obtain ⟨D, hD, hMove⟩ := reached_annular_joint_lineFlow S c.quantum m
  let hlog := rareReturn_annularLog δ
  let r (L : ℝ) := δ / (2*hlog L)
  let R (L : ℝ) := 2*(1+M)*hlog L
  let W (L : ℝ) := (1+R L)^m * (1+(r L)^(-3/4 : ℝ))
  let Z (L : ℝ) := (3*F*|τ| * N^2) * (hlog L)^4
  let P (L : ℝ) := 3 + D*((c.hbar*R L+1)*W L*Z L) + (c.hbar*R L+1)*(Z L)^2
  let K (L : ℝ) := C m * ((1+R L)^(m+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R L+1)^3) * R L / Real.sqrt ((r L)^3) * N * |τ|
  have hlog₁ (L : ℝ) : 1 ≤ hlog L := le_max_left _ _
  have hlog₀ (L : ℝ) : 0 ≤ hlog L := zero_le_one.trans (hlog₁ L)
  have hr (L : ℝ) : 0 < r L := by dsimp [r]; positivity [zero_lt_one.trans_le (hlog₁ L)]
  have hR (L : ℝ) : 0 ≤ R L := by dsimp [R]; positivity [hlog₀ L]
  have hZ (L : ℝ) : 0 ≤ Z L := by dsimp [Z]; positivity
  have hW (L : ℝ) : 0 ≤ W L := by dsimp [W]; positivity [hR L, (hr L).le]
  have hP (L : ℝ) : 0 ≤ P L := by dsimp [P]; positivity [c.quantum, hR L, hW L, hZ L]
  have hK (L : ℝ) : 0 ≤ K L := by dsimp [K]; positivity [hC m, hR L, (hr L).le]
  have hLogPrice : subpower atTop id hlog 0 := by
    simpa only [hlog, one_mul, max_eq_right (hlog₁ _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hRPrice : subpower atTop id R 0 := radialSubpower_mul (radialSubpower_const _) hLogPrice
  have hRPower (k : ℕ) : subpower atTop id (fun L => (1+R L)^k) 0 :=
    freePrice_nat (freePrice_add (radialSubpower_const 1) hRPrice) (fun L => by positivity [hR L]) k
  have hInv (p : ℝ) (hp : 0 ≤ p) : subpower atTop id (fun L => (r L)^(-p)) 0 := by
    have he (L : ℝ) : (r L)^(-p) = ((2/δ)*hlog L)^p := by
      rw [Real.rpow_neg_eq_inv_rpow]
      congr 1
      dsimp [r]
      rw [inv_div]
      ring
    simp only [he]
    exact radialSubpower_rpow hp (radialSubpower_mul (radialSubpower_const _) hLogPrice)
      (Eventually.of_forall fun L => by positivity [hlog₀ L])
  have hWPrice : subpower atTop id W 0 :=
    radialSubpower_mul (hRPower m) (freePrice_add (radialSubpower_const 1)
      (by simpa only [neg_div] using hInv (3/4) (by norm_num)))
  have hZPrice : subpower atTop id Z 0 :=
    radialSubpower_mul (radialSubpower_const _) (freePrice_nat hLogPrice hlog₀ 4)
  have hAddedPrice : subpower atTop id (fun L => c.hbar*R L+1) 0 :=
    freePrice_add (radialSubpower_mul (radialSubpower_const _) hRPrice) (radialSubpower_const 1)
  have hPPrice : subpower atTop id P 0 :=
    freePrice_add (freePrice_add (radialSubpower_const 3)
      (radialSubpower_mul (radialSubpower_const _)
        (radialSubpower_mul (radialSubpower_mul
          hAddedPrice hWPrice) hZPrice)))
      (radialSubpower_mul hAddedPrice
        (freePrice_nat hZPrice hZ 2))
  have hBall : subpower atTop id (fun L => Real.sqrt ((4*Real.pi/3) * (R L+1)^3)) 0 := by
    simp only [Real.sqrt_eq_rpow, add_comm (R _) 1]
    exact radialSubpower_rpow (by norm_num)
      (radialSubpower_mul (radialSubpower_const _) (hRPower 3))
      (Eventually.of_forall fun L => by positivity [hR L, Real.pi_pos])
  have hDiv : subpower atTop id (fun L => (Real.sqrt ((r L)^3))⁻¹) 0 := by
    have he (L : ℝ) : (Real.sqrt ((r L)^3))⁻¹ = (r L)^(-(3/2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r L), ← Real.rpow_mul (hr L).le,
        Real.rpow_neg (hr L).le]
      congr 2
      norm_num
    simpa only [he] using hInv (3/2) (by norm_num)
  have hKPrice : subpower atTop id K 0 := by
    simp only [K, div_eq_mul_inv, neg_mul, one_mul]
    have hSq := freePrice_nat (radialSubpower_mul (hRPower (m+1))
      (freePrice_add (radialSubpower_const 1)
        (by simpa only [neg_div] using hInv (1/2) (by norm_num))))
      (fun L => by positivity [hR L, (hr L).le]) 2
    simp only [div_eq_mul_inv, one_mul] at hSq
    exact radialSubpower_mul (radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
      (radialSubpower_mul (radialSubpower_mul (radialSubpower_const _) hSq) hBall) hRPrice)
      hDiv) (radialSubpower_const _)) (radialSubpower_const _)
  refine ⟨fun L => P L^m * Real.exp 1,
    radialSubpower_mul (freePrice_nat hPPrice hP m) (radialSubpower_const _), ?_⟩
  filter_upwards [hKPrice (1/2) (by norm_num), eventually_ge_atTop (1 : ℝ)] with L hKL hL₁
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  intro B q hq hBand hNorm b hb v y hy
  let Q := A.form (shift q)
  let T := Q.quadraticPart.pullback (dilationFrame hL)
  let d := Q.drift τ
  let s := L*b^2
  let w := T.action S B (τ*b) v
  let cost (j : ℕ) := C j * ((1+R L)^(j+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R L+1)^3) * R L / (L * Real.sqrt ((r L)^3)) * ‖shift q‖
  have hControl : T.GraphControl S B (S.jointEnergy c.hbar 1) cost :=
    hQuad hL (shift q) B hBand
  have hSize : cost m * |τ*b| ≤ K L * |b| := by
    rw [abs_mul]
    let k := C m * ((1+R L)^(m+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
      Real.sqrt ((4*Real.pi/3) * (R L+1)^3) * R L / Real.sqrt ((r L)^3)
    have hk : 0 ≤ k := by dsimp [k]; positivity [hC m, hR L, (hr L).le]
    have hCost : cost m = k * (‖shift q‖ / L) := by
      dsimp only [cost, k]
      field_simp [hL.ne', (Real.sqrt_pos.2 (pow_pos (hr L) 3)).ne']
    have hBase : cost m * |τ| ≤ K L := by
      change _ ≤ k * N * |τ|
      rw [hCost]
      have hNorm' : ‖shift q‖ / L ≤ N :=
        (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hNorm)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm' hk) (abs_nonneg τ)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBase (abs_nonneg b)
  have hSmall : Real.sqrt L * |b| ≤ 1 := by
    have hSq : (Real.sqrt L * |b|)^2 = s := by rw [mul_pow, Real.sq_sqrt hL.le, sq_abs]
    nlinarith only [hSq, hb, mul_nonneg (Real.sqrt_nonneg L) (abs_nonneg b)]
  have hTime : cost m * |τ*b| ≤ 1 := by
    have hKL' : K L ≤ Real.sqrt L := by
      simpa only [id_eq, zero_add, abs_of_nonneg (hK L), Real.sqrt_eq_rpow] using hKL
    exact hSize.trans ((mul_le_mul_of_nonneg_right hKL' (abs_nonneg b)).trans hSmall)
  obtain ⟨z, hz, hzN⟩ := hControl.action_bound (S.joint_nonnegative c.quantum zero_le_one) m (τ*b) hy
  have hzN' : ‖z‖ ≤ Real.exp 1 * ‖y‖ :=
    hzN.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hTime) (norm_nonneg _))
  obtain ⟨hd, hdN⟩ := (hDrift hL (shift q) B hBand τ 0).1
  have hd' : ∀ᵐ k ∂volume, ¬(r L/L ≤ ‖k‖ ∧ ‖k‖ ≤ R L/L) → frameRep d k = 0 := by
    simpa only [d, Q, show r L/L = δ / (2*L*hlog L) by dsimp [r]; ring, R, hlog] using hd
  let u := (dilationFrame hL).symm d
  let a := L⁻¹ • u
  let g := configuration a
  have hg : ∀ᵐ k ∂volume, ¬(r L ≤ ‖k‖ ∧ ‖k‖ ≤ R L) → g k = 0 := by
    filter_upwards [configuration_support (undilated_configuration_support hL hd'),
      config_smul L⁻¹ u] with k hk ha hOutside
    rw [show g k = (((L⁻¹ : ℝ) : ℂ) • configuration u) k from ha, Pi.smul_apply, hk hOutside, smul_zero]
  have hgN : normAmp g ≤ Z L := by
    rw [normAmp_configuration, show a = L⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hL.le), show ‖u‖ = ‖d‖ from LinearIsometryEquiv.norm_map _ _,
      ← div_eq_inv_mul]
    apply (div_le_iff₀ hL).mpr
    change ‖d‖ ≤ 3 * (F * (hlog L)^4 / L) * |τ| * ‖shift q‖^2 at hdN
    refine hdN.trans ?_
    calc
      _ ≤ 3 * (F * (hlog L)^4 / L) * |τ| * (L*N)^2 := by gcongr
      _ = _ := by dsimp only [Z]; field_simp [hL.ne']
  have hs₀ : 0 ≤ s := mul_nonneg hL.le (sq_nonneg b)
  have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨(by linarith), hb⟩
  obtain ⟨u', hu', huN⟩ := hMove (hr L) (hR L) (config_valid a) hg s hs hz
  have hMoveEq : (S.scaling L).symm (S.M (b^2 • d) (S.scaling L w)) =
      S.displacement (s • g) w := by
    have hDilation : dilationFrame hL (s • a) = b^2 • d := by
      have hSa : s • a = b^2 • u := by
        dsimp only [s, a]
        rw [smul_smul, mul_comm L, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
      rw [hSa, map_smul, LinearIsometryEquiv.apply_symm_apply]
    rw [← hDilation, ← S.scaling_M hL, LinearIsometryEquiv.symm_apply_apply, Sectors.M]
    rw [S.displacement_congr (config_valid _) (line_valid (config_valid a) s) (config_smul s a)]
  let phase := wave τ (b^3 * Q.r)
  have hEq := rareReturn_closing_lastKick_centered A S B hL hq b v
  dsimp only at hEq
  simp only [neg_div, neg_neg] at hEq
  change _ = phase • (S.scaling L).symm (S.M (b^2 • d) (S.scaling L w)) at hEq
  rw [hEq, hMoveEq]
  refine ⟨phase • u', graphMem.mpr (((S.jointEnergy c.hbar 1).power m).graph.smul_mem _
    (graphMem.mp hu')), ?_⟩
  rw [norm_smul, show ‖phase‖ = 1 from waveNorm _ _, one_mul, mul_assoc]
  refine huN.trans ?_
  have hg₀ : 0 ≤ normAmp (configuration a) := by rw [normAmp_configuration]; exact norm_nonneg _
  dsimp only [P, W]
  gcongr
  all_goals positivity [c.quantum, hR L, (hr L).le, hZ L]

end QG.Scalar.Fields
