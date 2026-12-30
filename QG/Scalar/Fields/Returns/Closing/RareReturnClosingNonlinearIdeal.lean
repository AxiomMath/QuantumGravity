import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearRemainder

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
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

variable {c : Constants} {x : Realized c}

/-- The freely transported two-kick word, with the exact quadratic
ordinary displacement removed before inverse dilation. The scalar is
chosen subsequently by positive vacuum overlap. -/
def rareReturn_centeredFreeWord (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) (T L b : ℝ) : x.H.E :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let τ := -1 / c.hbar
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  let F := S.fock c.hbar
  (S.scaling L).symm ((S.displacement (((b^2 : ℝ) : ℂ) • X)).symm
    (A.W S B (-((b : ℂ) • q)) (F.free t (A.W S B ((b : ℂ) • g) S.vac))))

/-- The phase whose inverse makes the vacuum overlap positive. At a zero
overlap it is one, as in `vacuumPositive`. -/
def rareReturn_centeredFreePhase (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) (T L b : ℝ) : ℂ :=
  let v := ⟪S.vac, rareReturn_centeredFreeWord A S B z T L b⟫_ℂ
  if v = 0 then 1 else v / (‖v‖ : ℂ)

theorem rareReturn_centeredFreePhase_norm (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) (T L b : ℝ) : ‖rareReturn_centeredFreePhase A S B z T L b‖ = 1 := by
  dsimp only [rareReturn_centeredFreePhase]
  split_ifs with h
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

theorem rareReturn_centeredFreePhase_apply (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) (T L b : ℝ) :
    (rareReturn_centeredFreePhase A S B z T L b)⁻¹ • rareReturn_centeredFreeWord A S B z T L b =
      vacuumPositive S.vac (rareReturn_centeredFreeWord A S B z T L b) := by
  dsimp only [rareReturn_centeredFreePhase, vacuumPositive]
  split_ifs <;> simp only [inv_one, inv_div]

set_option maxHeartbeats 1200000 in
/-- In the small-count regime the very same positive-vacuum-phase word
has a uniform integrated half-order remainder on the signed interval.
The pure quadratic Taylor cost is proportional to `β²`, and the
translated cubic displacement costs `|β| * (L*β²)`. -/
theorem rareReturn_closing_nonlinear_positive_ideal
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0)) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      ∃ a : x.H.E,
        (S.wave 2 a =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
          (rareShearFilter x.θ.boundary.cut.cut (L n)) 0) ∧
        (∀ m, m ≠ 2 → S.wave m a =ᵐ[volume] 0) ∧
        HasDerivAt (fun β => vacuumPositive S.vac (rareReturn_centeredFreeWord A S B z T (L n) β)) a 0 ∧
        ∀ β : ℝ, |β| ≤ |b n| →
          let v := vacuumPositive S.vac (rareReturn_centeredFreeWord A S B z T (L n) β)
          (0 < (⟪S.vac,v⟫_ℂ).re ∧ (⟪S.vac,v⟫_ℂ).im = 0) ∧
          (S.fock c.hbar).energy.graphBound (1/2) (v - (S.vac + (β : ℂ) • a))
            (E n * (β^2 + |β| * (L n*β^2))) := by
  let f := amplitude c.hbar z
  obtain ⟨δ, M, hδ, hδM, hfSupp⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨C, hC, K₀, hK₀, hWord⟩ := rareReturn_centered_free_word_taylor A S hδ hM
  obtain ⟨J, hJ, hJet⟩ := rareReturn_closing_nonlinear_bare_jet A S B hx z hz hscalar T
  let τ := -1 / c.hbar
  let N := 2 * normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  let H u := rareReturn_annularLog δ u
  let r u := δ/(2*H u)
  let R u := 2*(1+M)*H u
  let D u := ∑ m ∈ Finset.range 4, C m *
    ((1+R u)^(m+1) * (1+(r u)^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R u+1)^3) * R u / Real.sqrt ((r u)^3) * (|τ| * N)
  let K u := K₀ * ((1+R u)^2 * (1+(r u)^(-3/4 : ℝ))) * (H u)^8 * |τ|^2 * N^3
  have hCoefficients := rareReturn_gapNonlinear_free_coefficients C K₀ τ N hδ hM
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
    hPrice D hD, hPrice K hK, hPrice J hJ,
    hPrice (fun u => 4 * P u) (radialSubpower_mul (radialSubpower_const 4) hP)]
    with n hL₁ hCount hDn hKn hJn hPn
  have hL := zero_lt_one.trans_le hL₁
  let g := L n • dilate (L n) f
  let t := L n*T
  let q := freeFlight t g
  obtain ⟨hg, hq, hgs, hqs, hNg, hNq⟩ := closing_nonlinear_lab_inputs hz.1 hfSupp T hL
  obtain ⟨v₁, hv₁, hTaylor⟩ := hWord hL B g hg T N hN
    (shift_support hg hgs) (shift_support hq hqs) hNg hNq
  obtain ⟨a, ha, hWave, hWave₀, a', haG, haN⟩ := hJet hL
  have hvEq : v₁ = a := hv₁.unique ha
  obtain ⟨hZero, _⟩ := rareReturn_gapNonlinear_free_jet A S B hx z hz hscalar T hL
  have hOrth := vacuum_inner_of_empty_sector S c.hbar (hWave₀ 0 (by decide))
  obtain ⟨a₁, _, _, _, _, _, _, _, hWave₁, hWave₁₀, _, hPosDeriv, _⟩ :=
    rareReturn_centered_free_positive_derivative A S B hx z hz hscalar T hL
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
  have haa : a₁ = a := by
    apply S.ext
    intro m
    by_cases hm : m = 2
    · subst m
      exact hWave₁.trans hWave.symm
    · exact (hWave₁₀ m hm).trans (hWave₀ m hm).symm
  refine ⟨a, hWave, hWave₀, ?_, ?_⟩
  · exact haa ▸ hPosDeriv
  intro β hβ
  let s := L n*β^2
  have hs₀ : 0 ≤ s := mul_nonneg hL.le (sq_nonneg _)
  have hs₁ : s ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq).mpr hβ) hL.le).trans hCount
  have hb₁ : |b n| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) hL₁).trans hCount
  have hβ₁ := hβ.trans hb₁
  have hDb : D (L n) * |β| ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hβ (hD₀ _)).trans
      (by simpa only [abs_of_nonneg (hD₀ _)] using hDn)
  have hKb : |β| * K (L n) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hβ (hK₀' _)).trans
      (by simpa only [abs_of_nonneg (hK₀' _)] using hKn)
  let k := |β| * s * K (L n)
  have hk₀ : 0 ≤ k := mul_nonneg (mul_nonneg (abs_nonneg β) hs₀) (hK₀' (L n))
  have hk₁ : k ≤ 1 := by
    unfold k
    rw [mul_comm |β| s, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hKb hs₀).trans (by rwa [mul_one])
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
      (mul_le_mul_of_nonneg_right hβ (by positivity [hP₀ (L n)])).trans
        (by simpa only [abs_of_nonneg (by positivity [hP₀ (L n)] : 0 ≤ 4*P (L n))] using hPn)
    have hβsq : β^2 ≤ |β| := by
      rw [← sq_abs, pow_two]
      exact (mul_le_mul_of_nonneg_left hβ₁ (abs_nonneg _)).trans_eq (mul_one _)
    have hsum : β^2 + |β| * s ≤ 2*|β| := by
      linarith only [hβsq, mul_le_mul_of_nonneg_left hs₁ (abs_nonneg β)]
    exact (mul_le_mul_of_nonneg_left hsum (hP₀ _)).trans_lt (by nlinarith only [hβP])
  have hA' : |β| * ‖a'‖ ≤ 1 := by
    have hJ₀ : 0 ≤ J (L n) := (norm_nonneg _).trans haN
    exact (mul_le_mul hβ haN (norm_nonneg _) (abs_nonneg _)).trans
      (by simpa only [abs_of_nonneg hJ₀] using hJn)
  obtain ⟨p, hp, y, hy, hyN⟩ := hTaylor β
  rw [hvEq, hZero] at hy
  simp only [map_smul] at hy
  let v := rareReturn_centeredFreeWord A S B z T (L n) β
  change Graph ((S.fock c.hbar).energy.power (1/2))
    (p⁻¹ • v - (S.vac + (β : ℂ) • a)) y at hy
  have hE := (S.energyScale c.quantum).nonnegative
  have hDom (v y : x.H.E) (h : Graph ((S.fock c.hbar).energy.power (1/2)) v y) : ‖v‖ ≤ ‖y‖ := by
    obtain ⟨u, hu, huN⟩ := powerMono hE (by norm_num : (0 : ℝ) ≤ 1/2) h
    rwa [← (powerZero (S.fock c.hbar).energy _ _).mp hu] at huN
  obtain ⟨hOverlap, hPositive, u, hu, huN⟩ := vacuumPositive_graph_remainder
    S.vac_norm (closing_nonlinear_vac_graph S c.hbar (1/2)) hOrth haG hDom hy
    (hyN.trans hErr) hSmall
  have hRaw : ⟪S.vac,v⟫_ℂ ≠ 0 := by
    intro e
    exact hOverlap (by rw [inner_smul_right, e, mul_zero])
  have hPhase := (vacuumPositive_smul S.vac v (p := p⁻¹) (by simp [hp])).resolve_right hRaw
  rw [hPhase] at hPositive hu
  refine ⟨hPositive, u, hu, huN.trans ?_⟩
  calc
    _ ≤ 5 * (P (L n) * (β^2 + |β| * s)) := mul_le_mul_of_nonneg_right (by linarith only [hA'])
      (mul_nonneg (hP₀ (L n)) (add_nonneg (sq_nonneg β) (mul_nonneg (abs_nonneg β) hs₀)))
    _ = _ := (mul_assoc 5 (P (L n)) (β^2 + |β| * s)).symm

end QG.Scalar.Fields
