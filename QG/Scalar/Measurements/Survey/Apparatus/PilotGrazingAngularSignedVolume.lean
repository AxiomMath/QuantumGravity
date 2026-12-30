import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularLiteral

/-! Weighted residual on the literal real sine/cosine profiles by
linearity from the two compact signed residual envelopes. -/

noncomputable section
open MeasureTheory
open scoped SchwartzMap ContDiff LineDeriv

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private complexify from QG.Boson.Labels.Fourier
open private modulatedBump modulatedBump_smooth grazingRealModulatedBump_complex
  grazingPhaseCoefficient_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank
open private rawInput_zero_off from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel
open private schwartzAngular from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorFourier

set_option autoImplicit false
set_option maxHeartbeats 2500000

local notation "Schwartz" => 𝓢(Space3, ℂ)

private def grazingSignedScalarSchwartz (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) (z ξ : Space3) {d : ℝ} (hd : 0 < d) : Schwartz :=
  (HasCompactSupport.intro (grazingDilatedSupport_compact hH z d) (fun y hy => by
    have hx : d⁻¹ • (y-z) ∉ H := by
      intro hx
      apply hy
      refine ⟨d⁻¹ • (y-z), hx, ?_⟩
      change z + d • (d⁻¹ • (y-z)) = y
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_comm, sub_add_cancel]
    simp [modulatedBump, hb _ hx])).toSchwartzMap (modulatedBump_smooth b z ξ d)

private theorem grazingSignedScalarSchwartz_coe (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) (z ξ : Space3) {d : ℝ} (hd : 0 < d) :
    (grazingSignedScalarSchwartz b hH hb z ξ hd : Space3 → ℂ) = modulatedBump b z ξ d := rfl

private theorem grazingLiteralScalarTest_signed (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) (z ξ : Space3) {d : ℝ} (hd : 0 < d) (sine : Bool) :
    complexify (grazingLiteralScalarTest b hH hb z ξ hd sine) =
      grazingPhaseCoefficient sine false • grazingSignedScalarSchwartz b hH hb z ξ hd +
        grazingPhaseCoefficient sine true • grazingSignedScalarSchwartz b hH hb z (-ξ) hd := by
  ext y
  change (grazingLiteralScalarTest b hH hb z ξ hd sine y : ℂ) =
    grazingPhaseCoefficient sine false * modulatedBump b z ξ d y +
      grazingPhaseCoefficient sine true * modulatedBump b z (-ξ) d y
  rw [grazingLiteralScalarTest_apply]
  exact congrFun (grazingRealModulatedBump_complex b z ξ d sine) y

private def schwartzAngularLinear (i : Axis) : Schwartz →ₗ[ℂ] Schwartz where
  toFun := schwartzAngular i
  map_add' f g := by
    fin_cases i <;>
      simp [schwartzAngular, grazingSchwartzD, LineDeriv.lineDerivOp_add, sub_eq_add_neg] <;> abel
  map_smul' a f := by
    fin_cases i <;>
      simp [schwartzAngular, grazingSchwartzD, LineDeriv.lineDerivOp_smul, smul_sub]

private def grazingSchwartzCenteredLinear (center : ℝ) : Schwartz →ₗ[ℂ] Schwartz :=
  -(∑ i : Axis, (schwartzAngularLinear i).comp (schwartzAngularLinear i)) - (center : ℂ) • LinearMap.id

private theorem grazingSchwartzCenteredLinear_apply (center : ℝ) (f : Schwartz) :
    grazingSchwartzCenteredLinear center f = grazingSchwartzCentered center f := by
  simp [grazingSchwartzCenteredLinear, grazingSchwartzCentered, schwartzAngularLinear,
    LinearMap.sum_apply]

private theorem grazingSchwartzCentered_iterate_add (center : ℝ) (m : ℕ) (f g : Schwartz) :
    (grazingSchwartzCentered center)^[m] (f+g) =
      (grazingSchwartzCentered center)^[m] f + (grazingSchwartzCentered center)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, ← grazingSchwartzCenteredLinear_apply, map_add, grazingSchwartzCenteredLinear_apply,
      grazingSchwartzCenteredLinear_apply]

private theorem grazingSchwartzCentered_iterate_smul (center : ℝ) (m : ℕ) (a : ℂ) (f : Schwartz) :
    (grazingSchwartzCentered center)^[m] (a • f) =
      a • (grazingSchwartzCentered center)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ← grazingSchwartzCenteredLinear_apply, map_smul, grazingSchwartzCenteredLinear_apply]

theorem grazingLiteralScalarCentered_fourier_weighted
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    {A : Set GrazingAngularParameters} (hA : IsCompact A)
    {V : ℝ} (hV : 0 ≤ V) (j m : ℕ) :
    ∃ B ≥ 0, ∀ (z v q : Space3) {δ ε κ : ℝ},
      (hδ : 0 < δ) → (hε : 0 < ε) → 0 < κ →
      (z, v, q, δ, ε, (κ*δ)⁻¹) ∈ A →
      (z, -v, -q, δ, ε, (κ*δ)⁻¹) ∈ A →
      (∀ a, grazingCross z q a = ε^2 * v a) →
      ‖q‖ ≤ V →
      let d := δ * ε^4
      let K := κ * (ε^9)⁻¹
      let ξ := K • q
      let center := (K*ε^2)^2 * ‖v‖^2
      let hd : 0 < d := by dsimp only [d]; positivity
      1 ≤ K*d →
      ∀ sine : Bool,
        let f := complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)
        let F := grazingComplexFourier ((grazingSchwartzCentered center)^[m] f)
        let G := fun k : Space3 => ((1+‖k‖/K)^j * ‖F k‖)^2
        Integrable G ∧ ∫ k, G k ≤ B * d^3 * ((K^2 * ε^6)^m)^2 := by
  obtain ⟨S, hS, envelopes⟩ := grazingLiteralModulatedBump_angularEnvelopes b hH hb hA m
  obtain ⟨B, hB, bound⟩ := grazingAngularFourier_weighted_of_profiles S hS hV j
  refine ⟨2*B, by positivity, ?_⟩
  intro z v q δ ε κ hδ hε hκ hp hm hc hq d K ξ center hd hKd sine f F G
  have hK : 0 < K := by dsimp only [K]; positivity
  have hneg (a : Axis) : grazingCross z (-q) a = ε^2 * (-v) a := by
    rw [PiLp.neg_apply, ← neg_mul_eq_mul_neg]
    calc
      grazingCross z (-q) a = -grazingCross z q a := by
        simp only [grazingCross_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
      _ = -(ε^2 * v a) := congrArg Neg.neg (hc a)
  obtain ⟨ep, hSp, hep⟩ := envelopes z v q hδ hε hκ hp hc
  obtain ⟨em, hSm, hem⟩ := envelopes z (-v) (-q) hδ hε hκ hm hneg
  let p := grazingSignedScalarSchwartz b hH hb z ξ hd
  let n := grazingSignedScalarSchwartz b hH hb z (-ξ) hd
  let R := grazingSchwartzCentered center
  let bp := grazingPhaseCoefficient sine false
  let bm := grazingPhaseCoefficient sine true
  let M : ℂ := ((K^2*ε^6 : ℝ) : ℂ)^m
  let fp := bp • R^[m] p
  let fm := bm • R^[m] n
  have hfp (y : Space3) : fp (z+d • y) = (bp*M) * grazingCarrierPhase ξ (z+d • y) * ep y := by
    change bp * (R^[m] p) (z+d • y) = _
    rw [show R = grazingSchwartzCentered center from rfl, grazingSchwartzCentered_iterate_coe,
      grazingSignedScalarSchwartz_coe]
    rw [show (grazingAngularCentered center)^[m] (modulatedBump b z ξ d) (z+d • y) =
      grazingCarrierPhase ξ (z+d • y) * M * ep y from hep y]
    ring
  have hfm (y : Space3) : fm (z+d • y) = (bm*M) * grazingCarrierPhase (-ξ) (z+d • y) * em y := by
    change bm * ((R^[m] n : Schwartz) : Space3 → ℂ) (z+d • y) = _
    rw [show R = grazingSchwartzCentered center from rfl, grazingSchwartzCentered_iterate_coe,
      grazingSignedScalarSchwartz_coe]
    have ha : K • (-q) = -ξ := smul_neg K q
    have he := hem y
    change (grazingAngularCentered ((K*ε^2)^2 * ‖-v‖^2))^[m]
      (modulatedBump b z (K • (-q)) d) (z+d • y) =
        grazingCarrierPhase (K • (-q)) (z+d • y) * M * em y at he
    rw [norm_neg, ha] at he
    rw [he]
    ring
  have hξ : ‖ξ‖ ≤ V*K := by
    rw [show ξ = K • q from rfl, norm_smul, Real.norm_of_nonneg hK.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hq hK.le
  have hf : (grazingSchwartzCentered center)^[m] f = fp + fm := by
    change R^[m] (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)) = _
    rw [grazingLiteralScalarTest_signed]
    change (grazingSchwartzCentered center)^[m] (bp • p + bm • n) = _
    rw [grazingSchwartzCentered_iterate_add, grazingSchwartzCentered_iterate_smul,
      grazingSchwartzCentered_iterate_smul]
  have h := bound hd hK hKd fp fm ep em z ξ (bp*M) (bm*M) hξ hSp hSm hfp hfm
  change Integrable G ∧ (∫ k, G k) ≤ _
  have hG : G = fun k => ((1+‖k‖/K)^j * ‖grazingComplexFourier (fp+fm) k‖)^2 := by
    dsimp only [G,F]
    rw [hf]
  rw [hG]
  refine ⟨h.1, h.2.trans ?_⟩
  have hbp : ‖bp*M‖ ≤ (K^2 * ε^6)^m := by
    rw [norm_mul, show M = ((K^2*ε^6 : ℝ) : ℂ)^m from rfl, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (grazingPhaseCoefficient_norm sine false)
  have hbm : ‖bm*M‖ ≤ (K^2 * ε^6)^m := by
    rw [norm_mul, show M = ((K^2*ε^6 : ℝ) : ℂ)^m from rfl, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (grazingPhaseCoefficient_norm sine true)
  calc
    _ ≤ B*d^3 * (((K^2*ε^6)^m)^2 + ((K^2*ε^6)^m)^2) := by gcongr
    _ = _ := by ring

theorem grazingLiteralScalarCentered_fourier_radialMoments
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    {A : Set GrazingAngularParameters} (hA : IsCompact A)
    {V : ℝ} (hV : 0 ≤ V) (m : ℕ) :
    ∃ B ≥ 0, ∀ (z v q : Space3) {δ ε κ : ℝ},
      (hδ : 0 < δ) → (hε : 0 < ε) → 0 < κ →
      (z, v, q, δ, ε, (κ*δ)⁻¹) ∈ A →
      (z, -v, -q, δ, ε, (κ*δ)⁻¹) ∈ A →
      (∀ a, grazingCross z q a = ε^2 * v a) → ‖q‖ ≤ V →
      let d := δ * ε^4
      let K := κ * (ε^9)⁻¹
      let ξ := K • q
      let center := (K*ε^2)^2 * ‖v‖^2
      let hd : 0 < d := by dsimp only [d]; positivity
      1 ≤ K*d →
      ∀ (sine : Bool) (n : ℕ), n ≤ 4 →
        let f := complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)
        let F := grazingComplexFourier ((grazingSchwartzCentered center)^[m] f)
        let G := fun k : Space3 => ‖k‖^n * ‖F k‖^2
        Integrable G ∧ (∫ k, G k) ≤ K^n * (B * d^3 * ((K^2 * ε^6)^m)^2) := by
  obtain ⟨B, hB, bound⟩ := grazingLiteralScalarCentered_fourier_weighted b hH hb hA hV 2 m
  refine ⟨B, hB, ?_⟩
  intro z v q δ ε κ hδ hε hκ hp hm hc hq d K ξ center hd hKd sine n hn f F G
  have hK : 0 < K := by dsimp only [K]; positivity
  let E := fun k : Space3 => ((1+‖k‖/K)^2 * ‖F k‖)^2
  have hbnd : Integrable E ∧ (∫ k, E k) ≤ B * d^3 * ((K^2 * ε^6)^m)^2 :=
    bound z v q hδ hε hκ hp hm hc hq hKd sine
  have hG : Continuous G := ((continuous_norm : Continuous (fun k : Space3 => ‖k‖)).pow n).mul
    (F.continuous.norm.pow 2)
  have hDom (k : Space3) : G k ≤ K^n * E k := by
    have h1 : (‖k‖/K)^n ≤ (1+‖k‖/K)^n := by gcongr; linarith
    have h2 : (1+‖k‖/K)^n ≤ (1+‖k‖/K)^4 :=
      pow_le_pow_right₀ (by linarith [div_nonneg (norm_nonneg k) hK.le]) hn
    have he : ‖k‖^n = K^n * (‖k‖/K)^n := by
      rw [← mul_pow, mul_div_cancel₀ _ hK.ne']
    change ‖k‖^n * ‖F k‖^2 ≤ K^n * (((1+‖k‖/K)^2 * ‖F k‖)^2)
    rw [he, mul_pow ((1+‖k‖/K)^2) ‖F k‖, ← pow_mul, show 2 * 2 = 4 by decide, mul_assoc]
    gcongr
    exact h1.trans h2
  have hIE : Integrable (fun k => K^n * E k) := hbnd.1.const_mul _
  have hIG : Integrable G := hIE.mono' hG.aestronglyMeasurable
    (ae_of_all _ fun k => by rw [Real.norm_of_nonneg (by dsimp [G]; positivity)]; exact hDom k)
  refine ⟨hIG, (integral_mono hIG hIE hDom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbnd.2 (by positivity)

end QG.Scalar.Laboratory.NativePilotAdmission
