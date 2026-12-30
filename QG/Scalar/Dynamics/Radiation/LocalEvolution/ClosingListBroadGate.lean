import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval

/-! An energy gate with a plateau on the inner colour band and support
in the outer colour band. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

namespace QG.Scalar.Dynamics.Radiation

open private shellSubtractionWeight_borel
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private bbSub boundedSub boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

def broadGate (c : Constants) (d α β : ℝ) : Op completedHilbert :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let A := fun b => E.bounded (shellSubtractionWeight b 1)
  (((β-α)*(d/1000) : ℝ) : ℂ)⁻¹ •
    ((A (d-α*(d/1000)) - A (d-β*(d/1000))) -
      (A (d+β*(d/1000)) - A (d+α*(d/1000))))

private def gateHeight (lower innerLower innerUpper upper x : ℝ) : ℝ :=
  (min x innerLower - min x lower) - (min x upper - min x innerUpper)

private theorem gateHeight_bounds {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hWidth : d-c = b-a) (x : ℝ) :
    0 ≤ gateHeight a b c d x ∧ gateHeight a b c d x ≤ b-a := by
  rcases le_or_gt x a with ha | ha
  · simp only [gateHeight, min_eq_left ha, min_eq_left (ha.trans hab),
      min_eq_left (ha.trans (hab.trans hbc)), min_eq_left (ha.trans (hab.trans (hbc.trans hcd)))]
    constructor <;> linarith
  rcases le_or_gt x b with hb | hb
  · simp only [gateHeight, min_eq_right ha.le, min_eq_left hb,
      min_eq_left (hb.trans hbc), min_eq_left (hb.trans (hbc.trans hcd))]
    constructor <;> linarith
  rcases le_or_gt x c with hc | hc
  · simp only [gateHeight, min_eq_right (hab.trans hb.le), min_eq_right hb.le,
      min_eq_left hc, min_eq_left (hc.trans hcd)]
    constructor <;> linarith
  rcases le_or_gt x d with hd | hd
  · simp only [gateHeight, min_eq_right ((hab.trans hbc).trans hc.le),
      min_eq_right (hbc.trans hc.le), min_eq_right hc.le, min_eq_left hd]
    constructor <;> linarith
  · simp only [gateHeight, min_eq_right ((hab.trans (hbc.trans hcd)).trans hd.le),
      min_eq_right ((hbc.trans hcd).trans hd.le), min_eq_right (hcd.trans hd.le),
      min_eq_right hd.le]
    constructor <;> linarith

theorem broad_gate (c : Constants) {d α β : ℝ} (hd : 0 < d) (hα : 0 ≤ α)
    (h : α < β) (hβ : β ≤ 10) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := broadGate c d α β
    ‖G‖ ≤ 1 ∧ star G = G ∧
      (∀ V : Set ℝ, MeasurableSet V → Commute G (E.P V)) ∧
      (∀ n x, finiteCount (base c) n x → finiteCount (base c) n (G x)) ∧
      E.P (newtonColourBand d β) * G = G ∧
      G * E.P (newtonColourBand d α) = E.P (newtonColourBand d α) := by
  intro E G
  let k := d/1000
  let lower := d-β*k
  let innerLower := d-α*k
  let innerUpper := d+α*k
  let upper := d+β*k
  let width := (β-α)*k
  have hk : 0 < k := div_pos hd (by norm_num)
  have hLower : 0 ≤ lower := by
    have hβk := mul_le_mul_of_nonneg_right hβ hk.le
    dsimp only [lower, k] at hβk ⊢
    linarith only [hβk, hd]
  have hab : lower ≤ innerLower := by
    dsimp only [lower, innerLower]
    linarith only [mul_le_mul_of_nonneg_right h.le hk.le]
  have hbc : innerLower ≤ innerUpper := by
    dsimp only [innerLower, innerUpper]
    linarith only [mul_nonneg hα hk.le]
  have hcd : innerUpper ≤ upper := by
    dsimp only [innerUpper, upper]
    linarith only [mul_le_mul_of_nonneg_right h.le hk.le]
  have hOuterWidth : upper-innerUpper = innerLower-lower := by
    dsimp only [upper, innerUpper, innerLower, lower]
    ring
  have hInnerWidth : innerLower-lower = width := by
    dsimp only [innerLower, lower, width]
    ring
  have hWidth : 0 < width := mul_pos (sub_pos.mpr h) hk
  let w (b : ℝ) := shellSubtractionWeight b 1
  let f : ℝ → ℂ := (↑width : ℂ)⁻¹ • ((w innerLower - w lower) - (w upper - w innerUpper))
  have hw (b : ℝ) : IsBoundedBorel (w b) := shellSubtractionWeight_borel b 1
  have hLeft := bbSub (hw innerLower) (hw lower)
  have hRight := bbSub (hw upper) (hw innerUpper)
  have hf : IsBoundedBorel f := bbSmul _ (bbSub hLeft hRight)
  have hG : G = E.bounded f := by
    symm
    apply ContinuousLinearMap.ext
    intro v
    change E.bounded f v = G v
    dsimp only [f]
    rw [boundedSmul E _ (bbSub hLeft hRight), boundedSub E hLeft hRight,
      boundedSub E (hw innerLower) (hw lower), boundedSub E (hw upper) (hw innerUpper)]
    rfl
  have hReal (e : ℝ) :
      f e = ((gateHeight lower innerLower innerUpper upper (max e 0)/width : ℝ) : ℂ) := by
    change (↑width : ℂ)⁻¹ * ((w innerLower e-w lower e) - (w upper e-w innerUpper e)) = _
    conv_rhs => rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_comm (↑width : ℂ)⁻¹]
    congr 1
    simp only [w, shellSubtractionWeight, pow_one, max_eq_left hLower,
      max_eq_left (hLower.trans hab), max_eq_left (hLower.trans (hab.trans hbc)),
      max_eq_left (hLower.trans (hab.trans (hbc.trans hcd))), gateHeight,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hOutside (e : ℝ) (he : e ∉ newtonColourBand d β) : f e = 0 := by
    change ¬ (lower ≤ e ∧ e ≤ upper) at he
    rw [hReal]
    rcases lt_or_ge e lower with helo | helo
    · have hx : max e 0 ≤ lower := max_le helo.le hLower
      simp only [gateHeight, min_eq_left hx, min_eq_left (hx.trans hab),
        min_eq_left (hx.trans (hab.trans hbc)), min_eq_left (hx.trans (hab.trans (hbc.trans hcd))),
        sub_self, zero_div, Complex.ofReal_zero]
    · have hehi : upper < e := lt_of_not_ge fun hu => he ⟨helo, hu⟩
      have hx : upper ≤ max e 0 := hehi.le.trans (le_max_left _ _)
      simp only [gateHeight, min_eq_right hx, min_eq_right (hcd.trans hx),
        min_eq_right (hbc.trans (hcd.trans hx)), min_eq_right (hab.trans (hbc.trans (hcd.trans hx))),
        hOuterWidth, sub_self, zero_div, Complex.ofReal_zero]
  have hInside (e : ℝ) (he : e ∈ newtonColourBand d α) : f e = 1 := by
    change innerLower ≤ e ∧ e ≤ innerUpper at he
    have hel : 0 ≤ e := (hLower.trans hab).trans he.1
    rw [hReal]
    simp only [max_eq_left hel, gateHeight, min_eq_right he.1,
      min_eq_right (hab.trans he.1), min_eq_left he.2, min_eq_left (he.2.trans hcd),
      sub_self, sub_zero, hInnerWidth, div_self hWidth.ne', Complex.ofReal_one]
  have hProd {f₁ f₂ : ℝ → ℂ} (hf₁ : IsBoundedBorel f₁) (hf₂ : IsBoundedBorel f₂) :
      E.bounded f₁ * E.bounded f₂ = E.bounded (f₁*f₂) :=
    ContinuousLinearMap.ext fun v => boundedMul E hf₁ hf₂ v
  rw [hG]
  refine ⟨boundedNorm E hf zero_le_one ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨hn, hN⟩ := gateHeight_bounds hab hbc hcd hOuterWidth (max e 0)
    rw [hReal, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hn hWidth.le)]
    exact (div_le_one hWidth).mpr (hN.trans_eq hInnerWidth)
  · change (E.bounded f).adjoint = E.bounded f
    rw [boundedAdj E hf]
    apply congrArg E.bounded
    funext e
    change star (f e) = f e
    rw [hReal]
    simp
  · intro V hV
    change E.bounded f * E.P V = E.P V * E.bounded f
    rw [← boundedInd E hV, hProd hf (indBB hV), hProd (indBB hV) hf, mul_comm f]
  · intro n x hx
    apply (finiteCount_iff (x := base c) n _).mpr
    intro m hm
    filter_upwards [fock_energy_bounded_wave (base c).F hf m x,
      (finiteCount_iff (x := base c) n x).mp hx m hm] with e he hz
    change completedSectors.wave m (E.bounded f x) e = (0 : Spins m → ℂ)
    change completedSectors.wave m x e = (0 : Spins m → ℂ) at hz
    change completedSectors.wave m (E.bounded f x) e =
      f (freeTotal c.hbar e).1 • completedSectors.wave m x e at he
    rw [he, hz, smul_zero]
  · have hV : MeasurableSet (newtonColourBand d β) := measurableSet_Icc
    rw [← boundedInd E hV, hProd (indBB hV) hf]
    apply congrArg E.bounded
    funext e
    by_cases he : e ∈ newtonColourBand d β
    · simp only [Pi.mul_apply, ind, indicator_of_mem he, Pi.one_apply, one_mul]
    · simp only [Pi.mul_apply, ind, indicator_of_notMem he, zero_mul, hOutside e he]
  · have hV : MeasurableSet (newtonColourBand d α) := measurableSet_Icc
    rw [← boundedInd E hV, hProd hf (indBB hV)]
    apply congrArg E.bounded
    funext e
    by_cases he : e ∈ newtonColourBand d α
    · simp only [Pi.mul_apply, hInside e he, one_mul]
    · simp only [Pi.mul_apply, ind, indicator_of_notMem he, mul_zero]

end QG.Scalar.Dynamics.Radiation
