import QG.Scalar.Fields.Returns.Closing.RareReturnClosingCenteredPowers
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

/-! The signed integrated remainder of the exact positive-phase free word. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_nonlinear_vac_graph closing_nonlinear_lab_inputs
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private vacuumPositive_graph_remainder vacuumPositive_smul
  from QG.Scalar.Fields.Returns.Closing.RareReturnIdealVacuumPhase
open private vacuum_inner_of_empty_sector from QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalGapDerivative
open private freeClosingSmall_price from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearRate
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private freePrice_add freePrice_finset freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

variable {c : Constants} {x : Realized c}

/-- Both explicit prices in the phase-corrected freely transported word
are subpower for a fixed annulus and fixed incident norm bound. -/
private theorem closing_centered_power_coefficients (j : ℕ) (C : ℕ → ℝ) (K₀ τ N : ℝ)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    let H L := rareReturn_annularLog δ L
    let r L := δ/(2*H L)
    let R L := 2*(1+M)*H L
    let D L := ∑ m ∈ Finset.range (j+3), C m *
      ((1+R L)^(m+1) * (1+(r L)^(-1/2 : ℝ)))^2 *
      Real.sqrt ((4*Real.pi/3) * (R L+1)^3) * R L / Real.sqrt ((r L)^3) * (|τ| * N)
    let K L := K₀ * ((1+R L)^(j+1) * (1+(r L)^(-3/4 : ℝ))) * (H L)^8 * |τ|^2 * N^3
    subpower atTop id D 0 ∧ subpower atTop id K 0 := by
  intro H r R D K
  have hH₁ (L : ℝ) : 1 ≤ H L := le_max_left _ _
  have hH₀ (L : ℝ) : 0 ≤ H L := zero_le_one.trans (hH₁ L)
  have hH : subpower atTop id H 0 := by
    have h := radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ
    change subpower atTop id (fun L => max 1 (1 * H L)) 0 at h
    simpa only [one_mul, max_eq_right (hH₁ _)] using h
  have hr₀ (L : ℝ) : 0 ≤ r L := by dsimp [r]; positivity [hH₀ L]
  have hR₀ (L : ℝ) : 0 ≤ R L := by dsimp [R]; positivity [hH₀ L]
  have hR : subpower atTop id R 0 := radialSubpower_mul (radialSubpower_const _) hH
  have hR₁ : subpower atTop id (fun L => 1 + R L) 0 := freePrice_add (radialSubpower_const 1) hR
  have hInv (p : ℝ) (hp : 0 ≤ p) : subpower atTop id (fun L => (r L)^(-p)) 0 := by
    have he (L : ℝ) : (r L)^(-p) = ((2/δ) * H L)^p := by
      rw [Real.rpow_neg_eq_inv_rpow]
      congr 1
      dsimp [r]
      rw [inv_div]
      ring
    simp only [he]
    exact radialSubpower_rpow hp (radialSubpower_mul (radialSubpower_const _) hH)
      (Eventually.of_forall fun L => by positivity [hH₀ L])
  have hA : subpower atTop id (fun L => 1 + (r L)^(-1/2 : ℝ)) 0 :=
    freePrice_add (radialSubpower_const 1) (by simpa only [neg_div] using hInv (1/2) (by norm_num))
  have hB : subpower atTop id (fun L => 1 + (r L)^(-3/4 : ℝ)) 0 :=
    freePrice_add (radialSubpower_const 1) (by simpa only [neg_div] using hInv (3/4) (by norm_num))
  have hBall : subpower atTop id (fun L => Real.sqrt ((4*Real.pi/3) * (R L+1)^3)) 0 := by
    simp only [Real.sqrt_eq_rpow, add_comm (R _) 1]
    exact radialSubpower_rpow (by norm_num)
      (radialSubpower_mul (radialSubpower_const _)
        (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) 3))
      (Eventually.of_forall fun L => by positivity [hR₀ L, Real.pi_pos])
  have hDiv : subpower atTop id (fun L => (Real.sqrt ((r L)^3))⁻¹) 0 := by
    have he (L : ℝ) : (Real.sqrt ((r L)^3))⁻¹ = (r L)^(-(3/2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r L), ← Real.rpow_mul (hr₀ L),
        Real.rpow_neg (hr₀ L)]
      congr 2
      norm_num
    simpa only [he] using hInv (3/2) (by norm_num)
  constructor
  · apply freePrice_finset
    intro m hm
    simp only [div_eq_mul_inv]
    have hSq := freePrice_nat
      (radialSubpower_mul (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) (m+1)) hA)
      (fun L => by positivity [hR₀ L, hr₀ L]) 2
    exact radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
      (radialSubpower_mul (radialSubpower_mul (radialSubpower_const _) hSq) hBall) hR) hDiv)
      (radialSubpower_const _)
  · exact radialSubpower_mul (radialSubpower_mul (radialSubpower_mul
      (radialSubpower_mul (radialSubpower_const _)
        (radialSubpower_mul (freePrice_nat hR₁ (fun L => by positivity [hR₀ L]) (j+1)) hB))
      (freePrice_nat hH hH₀ 8)) (radialSubpower_const _)) (radialSubpower_const _)

set_option maxHeartbeats 1200000 in
/-- The same positive-phase free word has its signed endpoint remainder in
each fixed integer comoving energy graph, with a subpower price. -/
theorem rareReturn_closing_positive_power_remainder
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0)) (j : ℕ) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      let v := vacuumPositive S.vac (rareReturn_centeredFreeWord A S B z T (L n) (b n))
      let a := rareReturn_centeredFreeColumn A S B z T (L n)
      x.F.energy.graphBound j (v - (S.vac + (b n : ℂ) • a))
        (E n * (b n^2 + |b n| * countScale L b n)) := by
  let f := amplitude c.hbar z
  obtain ⟨δ, M, hδ, hδM, hfSupp⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨C, hC, K₀, hK₀, hWord⟩ := rareReturn_closing_centered_word_power_taylor A S hδ hM j
  obtain ⟨J, hJ, hPair⟩ := rareReturn_closing_pair_column_graph A S B hF hx z hz hscalar T L b
    hsmall hcount (Nat.cast_nonneg j)
  obtain ⟨_, _, hIdeal⟩ := rareReturn_closing_nonlinear_positive_ideal A S B hx z hz hscalar T L b
    hsmall hcount
  let τ := -1 / c.hbar
  let N := 2 * normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  let H u := rareReturn_annularLog δ u
  let r u := δ/(2*H u)
  let R u := 2*(1+M)*H u
  let D u := ∑ m ∈ Finset.range (j+3), C m *
    ((1+R u)^(m+1) * (1+(r u)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R u+1)^3) * R u / Real.sqrt ((r u)^3) * (|τ| * N)
  let K u := K₀ * ((1+R u)^(j+1) * (1+(r u)^(-3/4 : ℝ))) * (H u)^8 * |τ|^2 * N^3
  have hCoefficients := closing_centered_power_coefficients j C K₀ τ N hδ hM
  have hD : subpower atTop id D 0 := hCoefficients.1
  have hK : subpower atTop id K 0 := hCoefficients.2
  let P u := Real.exp 3 * (2*(D u)^2 + K u)
  have hP : subpower atTop id P 0 := radialSubpower_mul (radialSubpower_const _)
    (freePrice_add (radialSubpower_mul (radialSubpower_const 2)
      (by simpa only [pow_two] using radialSubpower_mul hD hD)) hK)
  have hPrice (F : ℝ → ℝ) (hF : subpower atTop id F 0) :
      ∀ᶠ n in atTop, |b n| * |F (L n)| ≤ 1 :=
    freeClosingSmall_price hsmall.1 hcount (fun ε hε => hsmall.1.eventually (hF ε hε))
  have hH (u : ℝ) : 0 < H u := zero_lt_one.trans_le (le_max_left _ _)
  have hD₀ (u : ℝ) : 0 ≤ D u := by
    unfold D
    exact Finset.sum_nonneg fun m _ => by positivity [hC m, hH u]
  have hK₀' (u : ℝ) : 0 ≤ K u := by unfold K; positivity [hH u]
  have hP₀ (u : ℝ) : 0 ≤ P u := by unfold P; positivity [hK₀' u]
  refine ⟨fun n => 5*P (L n), fun ε hε => hsmall.1.eventually
    ((radialSubpower_mul (radialSubpower_const 5) hP) ε hε), ?_⟩
  filter_upwards [hsmall.1.eventually (eventually_ge_atTop (1 : ℝ)),
    hcount.eventually (ge_mem_nhds zero_lt_one),
    hPrice D hD, hPrice K hK, freeClosingSmall_price hsmall.1 hcount hJ, hPair, hIdeal,
    hPrice (fun u => 4 * P u) (radialSubpower_mul (radialSubpower_const 4) hP)]
    with n hL₁ hCount hDn hKn hJn hPairₙ hIdealₙ hPn
  have hL := zero_lt_one.trans_le hL₁
  let g := L n • dilate (L n) f
  let t := L n*T
  let q := freeFlight t g
  obtain ⟨hg, hq, hgs, hqs, hNg, hNq⟩ := closing_nonlinear_lab_inputs hz.1 hfSupp T hL
  obtain ⟨v₁, hv₁, hTaylor⟩ := hWord hL B g hg T N hN
    (shift_support hg hgs) (shift_support hq hqs) hNg hNq
  obtain ⟨hZero, a₀, ha₀, hWave₀, hVanishing₀⟩ :=
    rareReturn_gapNonlinear_free_jet A S B hx z hz hscalar T hL
  obtain ⟨a, hWave, hVanishing, hDeriv, _⟩ := hIdealₙ
  have hColumn : rareReturn_centeredFreeColumn A S B z T (L n) = a := hDeriv.deriv
  have hEqual : a₀ = a := by
    apply S.ext
    intro m
    by_cases hm : m = 2
    · subst m
      exact hWave₀.trans hWave.symm
    · exact (hVanishing₀ m hm).trans (hVanishing m hm).symm
  have hvEq : v₁ = a := (hv₁.unique ha₀).trans hEqual
  have hOrth := vacuum_inner_of_empty_sector S c.hbar (hVanishing 0 (by decide))
  obtain ⟨a', haG, haN⟩ := hPairₙ
  rw [hF, hColumn] at haG
  let β := b n
  let s := countScale L b n
  have hs₀ : 0 ≤ s := mul_nonneg hL.le (sq_nonneg _)
  have hβ₁ : |β| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) hL₁).trans hCount
  have hDb : D (L n) * |β| ≤ 1 := by
    rw [mul_comm]
    simpa only [abs_of_nonneg (hD₀ _)] using hDn
  have hKb : |β| * K (L n) ≤ 1 := by
    simpa only [abs_of_nonneg (hK₀' _)] using hKn
  let k := |β| * s * K (L n)
  have hk₀ : 0 ≤ k := mul_nonneg (mul_nonneg (abs_nonneg β) hs₀) (hK₀' (L n))
  have hk₁ : k ≤ 1 := by
    unfold k
    rw [mul_comm |β| s, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hKb hs₀).trans (by simpa only [mul_one] using hCount)
  let err := 2 * (D (L n))^2 * Real.exp (2 * D (L n) * |β|) * β^2 +
      k * Real.exp k * Real.exp (2 * D (L n) * |β|)
  have hErr : err ≤ P (L n) * (β^2 + |β| * s) := by
    have hExp : 2*D (L n)*|β| ≤ 2 := by linarith only [hDb]
    have hBoth : Real.exp k * Real.exp (2*D (L n)*|β|) ≤ Real.exp 3 := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      err ≤ 2 * (D (L n))^2 * Real.exp 3 * β^2 + k * Real.exp 3 := by
        unfold err
        rw [mul_assoc k]
        refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (by norm_num) (sq_nonneg (D (L n))))) (sq_nonneg β))
          (mul_le_mul_of_nonneg_left hBoth hk₀)
        exact Real.exp_le_exp.mpr (hExp.trans (by norm_num : (2 : ℝ) ≤ 3))
      _ = Real.exp 3 * ((2*(D (L n))^2)*β^2 + K (L n)*(|β| * s)) := by unfold k; ring
      _ ≤ _ := by
        unfold P
        rw [mul_assoc (Real.exp 3)]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg 3)
        nlinarith only [mul_nonneg (sq_nonneg (D (L n))) (mul_nonneg (abs_nonneg β) hs₀),
          mul_nonneg (hK₀' (L n)) (sq_nonneg β)]
  have hSmall : P (L n) * (β^2 + |β| * s) < 1 := by
    have hβP : |β| * (4*P (L n)) ≤ 1 :=
      by simpa only [abs_of_nonneg (by positivity [hP₀ (L n)] : 0 ≤ 4*P (L n))] using hPn
    have hβsq : β^2 ≤ |β| := by
      rw [← sq_abs, pow_two]
      exact (mul_le_mul_of_nonneg_left hβ₁ (abs_nonneg _)).trans_eq (mul_one _)
    have hsum : β^2 + |β| * s ≤ 2*|β| := by
      linarith only [hβsq, mul_le_mul_of_nonneg_left hCount (abs_nonneg β)]
    exact (mul_le_mul_of_nonneg_left hsum (hP₀ _)).trans_lt (by nlinarith only [hβP])
  have hA' : |β| * ‖a'‖ ≤ 1 := by
    have hJ₀ : 0 ≤ J n := (norm_nonneg _).trans haN
    exact (mul_le_mul_of_nonneg_left haN (abs_nonneg _)).trans
      (by simpa only [abs_of_nonneg hJ₀] using hJn)
  obtain ⟨p, hp, y, hy, hyN⟩ := hTaylor β
  rw [hvEq, hZero] at hy
  simp only [map_smul] at hy
  let v := rareReturn_centeredFreeWord A S B z T (L n) β
  change Graph ((S.fock c.hbar).energy.power j)
    (p⁻¹ • v - (S.vac + (β : ℂ) • a)) y at hy
  have hE := (S.energyScale c.quantum).nonnegative
  have hDom (v y : x.H.E) (h : Graph ((S.fock c.hbar).energy.power j) v y) : ‖v‖ ≤ ‖y‖ := by
    obtain ⟨u, hu, huN⟩ := powerMono hE (Nat.cast_nonneg j) h
    rwa [← (powerZero (S.fock c.hbar).energy _ _).mp hu] at huN
  obtain ⟨hOverlap, _, u, hu, huN⟩ := vacuumPositive_graph_remainder
    S.vac_norm (closing_nonlinear_vac_graph S c.hbar j) hOrth haG hDom hy
    (hyN.trans hErr) hSmall
  have hRaw : ⟪S.vac,v⟫_ℂ ≠ 0 := by
    intro e
    exact hOverlap (by rw [inner_smul_right, e, mul_zero])
  have hPhase := (vacuumPositive_smul S.vac v (p := p⁻¹) (by simp [hp])).resolve_right hRaw
  rw [hPhase] at hu
  rw [hF, hColumn]
  refine ⟨u, hu, huN.trans ?_⟩
  calc
    _ ≤ 5 * (P (L n) * (β^2 + |β| * s)) := mul_le_mul_of_nonneg_right (by linarith only [hA'])
      (mul_nonneg (hP₀ (L n)) (add_nonneg (sq_nonneg β) (mul_nonneg (abs_nonneg β) hs₀)))
    _ = _ := (mul_assoc 5 (P (L n)) (β^2 + |β| * s)).symm

end QG.Scalar.Fields
