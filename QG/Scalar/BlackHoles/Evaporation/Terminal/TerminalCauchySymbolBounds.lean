import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonSobolev
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

/-! Derivative bounds for the positive-band Cauchy symbols. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open QG.ScalarModel

namespace QG.Scalar.Evaporation.TerminalCauchySymbolBounds

open TerminalCottonInverse TerminalCottonSobolev TerminalOuterLocalization
open TerminalOuterSymbolBudget
open TerminalRadialWindow (Taper)
open TerminalInnerLocalization (radialSymbol)
open TerminalRadialPacketTail (derivativeL1 detectorInterval)

open private directionalJet_eq_fderiv directionalJet_affine directionalJet_congr directionalJet_smoothAt from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

/-- Positive radial homogeneity of one Cartesian momentum component. -/
def Homogeneous (e : ℝ) (f : Space3 → ℂ) : Prop :=
  ∀ r > 0, ∀ k ≠ 0, f (r • k) = (r ^ e : ℝ) • f k

/-- A derivative of order `n` of a smooth homogeneous component lowers
its frequency degree by exactly `n`. The identity is local off the origin. -/
theorem homogeneous_jet (e : ℝ) {f : Space3 → ℂ}
    (hs : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k) (hf : Homogeneous e f)
    {r : ℝ} (hr : 0 < r) {k : Space3} (hk : k ≠ 0) (u : Space3) (n : ℕ) :
    directionalJet u n f (r • k) = (r ^ (e - (n : ℝ)) : ℝ) • directionalJet u n f k := by
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hL (z : Space3) : L z = r • z := rfl
  have hrk : r • k ≠ 0 := smul_ne_zero hr.ne' hk
  have haff := directionalJet_affine L 0 u k n (f := f) (by simpa only [zero_add, hL] using hs _ hrk)
  simp only [zero_add, hL] at haff
  have he : (fun z => f (r • z)) =ᶠ[𝓝 k] fun z => (r ^ e : ℝ) • f z := by
    filter_upwards [eventually_ne_nhds hk] with z hz
    exact hf r hr z hz
  have hmul : directionalJet u n (fun z => (r ^ e : ℝ) • f z) k =
      (r ^ e : ℝ) • directionalJet u n f k := by
    have hsmul : ContDiffAt ℝ ∞ (fun z => (r ^ e : ℝ) • f z) k :=
      (contDiffAt_const (c := r ^ e)).smul (hs _ hk)
    rw [directionalJet_eq_fderiv u k n hsmul,
      directionalJet_eq_fderiv u k n (hs _ hk),
      iteratedFDeriv_const_smul_apply' ((hs _ hk).of_le (by simp))]
    rfl
  have hdir : directionalJet (r • u) n f (r • k) = r ^ n • directionalJet u n f (r • k) := by
    rw [directionalJet_eq_fderiv _ _ _ (hs _ hrk), directionalJet_eq_fderiv _ _ _ (hs _ hrk)]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ n f (r • k)).map_smul_univ (fun _ => r) (fun _ => u)
  rw [directionalJet_congr u n he, hmul, hdir] at haff
  calc
    _ = (r ^ (-(n : ℝ)) : ℝ) • ((r ^ n : ℝ) • directionalJet u n f (r • k)) := by
      rw [smul_smul, ← Real.rpow_natCast, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_smul]
    _ = _ := by rw [← haff, smul_smul, ← Real.rpow_add hr, neg_add_eq_sub]

/-- Compactness on the unit spheres gives a uniform angular constant for
each fixed order, with the exact radial loss kept separate. -/
theorem homogeneous_jet_le (e : ℝ) {f : Space3 → ℂ}
    (hs : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k) (hf : Homogeneous e f) (n : ℕ) :
    ∃ B ≥ 0, ∀ u k : Space3, ‖u‖ = 1 → k ≠ 0 →
      ‖directionalJet u n f k‖ ≤ B * ‖k‖ ^ (e - (n : ℝ)) := by
  let S : Set (Space3 × Space3) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  let D := fun z : Space3 × Space3 => ‖iteratedFDeriv ℝ n f z.2 (fun _ => z.1)‖
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hD : ContinuousOn D S := by
    intro z hz
    have hp : ‖z.2‖ = 1 := by simpa using hz.2
    have hk := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
    have hd := (hs _ hk).continuousAt_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)
    have huv : Continuous (fun z : Space3 × Space3 => fun _ : Fin n => z.1) :=
      continuous_pi (fun _ => continuous_fst)
    exact ((((hd.comp continuousAt_snd).eval huv.continuousAt).norm).continuousWithinAt)
  obtain ⟨B, hB⟩ := hS.bddAbove_image hD
  refine ⟨max 0 B, le_max_left _ _, fun u k hu hk => ?_⟩
  let w := direction k
  have hw : ‖w‖ = 1 := direction_norm hk
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hm : (u, w) ∈ S := ⟨by simpa using hu, by simpa using hw⟩
  have hb : ‖directionalJet u n f w‖ ≤ max 0 B := by
    rw [directionalJet_eq_fderiv u w n (hs _ hw₀)]
    exact (hB (mem_image_of_mem D hm)).trans (le_max_right _ _)
  have hkw : ‖k‖ • w = k := by simp [w, direction, smul_smul, norm_ne_zero_iff.mpr hk]
  have he := congrArg norm (homogeneous_jet e hs hf (norm_pos_iff.mpr hk) hw₀ u n)
  rw [hkw, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at he
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg _) _)

/-- Extend a Cartesian symbol smoothly through zero below the taper's
positive lower edge. On the retained band the extension agrees locally. -/
def extendAnnulus {lo : ℝ} (hlo : 0 < lo) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  let bump : ContDiffBump (0 : Space3) := ⟨lo / 4, lo / 2, by positivity, by linarith⟩
  (1 - bump k) • f k

theorem extendAnnulus_smooth {lo : ℝ} (hlo : 0 < lo) {f : Space3 → ℂ}
    (hf : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k) : ContDiff ℝ ∞ (extendAnnulus hlo f) := by
  let bump : ContDiffBump (0 : Space3) := ⟨lo / 4, lo / 2, by positivity, by linarith⟩
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [bump.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self bump.rIn_pos)] with x hx
    have hx' : bump x = 1 := hx
    change (1 - bump x) • f x = 0
    simp [hx']
  · have h : ContDiffAt ℝ ∞ (fun x => (1 - bump x) • f x) k :=
      (contDiffAt_const.sub bump.contDiff.contDiffAt).smul (hf k hk)
    exact h

theorem extendAnnulus_eventuallyEq {lo : ℝ} (hlo : 0 < lo) (f : Space3 → ℂ) {k : Space3}
    (hk : lo ≤ ‖k‖) : extendAnnulus hlo f =ᶠ[𝓝 k] f := by
  let bump : ContDiffBump (0 : Space3) := ⟨lo / 4, lo / 2, by positivity, by linarith⟩
  have hn : ∀ᶠ x in 𝓝 k, lo / 2 < ‖x‖ :=
    continuous_norm.continuousAt.eventually (Ioi_mem_nhds (show lo / 2 < ‖k‖ by linarith))
  filter_upwards [hn] with x hx
  have hz : bump x = 0 := bump.zero_of_le_dist (by simpa using hx.le)
  change (1 - bump x) • f x = _
  simp [hz]

theorem cartesianSymbol_extendAnnulus {lo hi : ℝ} (hlo : 0 < lo) (T : Taper)
    (hband : tsupport T.χ ⊆ Icc lo hi) (f : Space3 → ℂ) :
    cartesianSymbol T (extendAnnulus hlo f) (fun _ => 1) = cartesianSymbol T f (fun _ => 1) := by
  funext k
  by_cases hk : ‖k‖ ∈ tsupport T.χ
  · simp only [cartesianSymbol, (extendAnnulus_eventuallyEq hlo f (hband hk).1).eq_of_nhds]
  · simp [cartesianSymbol, image_eq_zero_of_notMem_tsupport hk]

/-- Each inverse Cotton entry is a signed copy of this coefficient or zero. -/
def inverseCottonCoeff (i : Axis) (k : Space3) : ℂ :=
  Complex.I * (‖k‖ ^ (-4 : ℝ) : ℝ) * (k i : ℂ)

private theorem coord_smooth (i : Axis) : ContDiff ℝ ∞ (fun k : Space3 => (k i : ℂ)) := by
  let P : Space3 →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Axis => ℝ) i
  exact Complex.ofRealCLM.contDiff.comp P.contDiff

theorem inverseCottonCoeff_smooth (i : Axis) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (inverseCottonCoeff i) k := by
  have hn := (contDiffAt_norm ℝ (n := ∞) hk).rpow_const_of_ne (p := (-4 : ℝ)) (norm_ne_zero_iff.mpr hk)
  have hr := Complex.ofRealCLM.contDiff.contDiffAt.comp k hn
  exact (contDiffAt_const.mul hr).mul (coord_smooth i).contDiffAt

theorem inverseCottonCoeff_homogeneous (i : Axis) : Homogeneous (-3) (inverseCottonCoeff i) := by
  intro r hr k _
  simp only [inverseCottonCoeff, norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply,
    smul_eq_mul, Real.mul_rpow hr.le (norm_nonneg k), Complex.ofReal_mul, Complex.real_smul]
  rw [show (-3 : ℝ) = -4 + 1 by norm_num, Real.rpow_add hr, Real.rpow_one, Complex.ofReal_mul]
  ring

theorem inverseCottonCoeff_jet_le (i : Axis) (n : ℕ) :
    ∃ B ≥ 0, ∀ u k : Space3, ‖u‖ = 1 → k ≠ 0 →
      ‖directionalJet u n (inverseCottonCoeff i) k‖ ≤ B * ‖k‖ ^ (-3 - (n : ℝ)) :=
  homogeneous_jet_le (-3) (fun _ => inverseCottonCoeff_smooth i) (inverseCottonCoeff_homogeneous i) n

open private kCoord tensorPart tensorCurl inverseCotton_tt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
open TerminalCompactLabels (crossColumn)

theorem inverseCotton_tt_coeff (k : Space3) (v : Fibre) (i j : Axis) :
    inverseCotton k v (tt i j) = crossColumn (fun a => inverseCottonCoeff a k) (tensorPart v) i j := by
  have hc (a : Axis) : inverseCottonCoeff a k = (Complex.I / (‖k‖ ^ 4 : ℝ)) * kCoord k a := by
    simp only [inverseCottonCoeff, kCoord, Real.rpow_neg (norm_nonneg _),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Complex.ofReal_inv, div_eq_mul_inv]
  rw [inverseCotton_tt]
  fin_cases i <;> simp [tensorCurl, crossColumn, hc] <;> ring

/-- The scalar radial degree of the Cauchy Fourier normalization. -/
def slotDegree (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

theorem slotWeight_rpow (h : ℝ) (b : Bool) {k : Space3} (hk : k ≠ 0) :
    slotWeight h b k = Real.sqrt (2 * h) * ‖k‖ ^ slotDegree b := by
  rw [slotWeight, Real.sqrt_mul' (2 * h) (norm_nonneg k)]
  cases b
  · simp only [Bool.false_eq_true, ite_false, slotDegree]
    rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub (norm_pos_iff.mpr hk),
      Real.rpow_one, Real.sqrt_eq_rpow ‖k‖]
    ring
  · simp [slotDegree, Real.sqrt_eq_rpow]

theorem homogeneous_mul {a b : ℝ} {f g : Space3 → ℂ}
    (hf : Homogeneous a f) (hg : Homogeneous b g) : Homogeneous (a + b) (fun k => f k * g k) := by
  intro r hr k hk
  dsimp only
  rw [hf r hr k hk, hg r hr k hk, Real.rpow_add hr]
  push_cast [Complex.real_smul]
  ring

theorem slotWeight_homogeneous (h : ℝ) (b : Bool) :
    Homogeneous (slotDegree b) (fun k => (slotWeight h b k : ℂ)) := by
  intro r hr k hk
  dsimp only
  rw [slotWeight_rpow h b (smul_ne_zero hr.ne' hk), slotWeight_rpow h b hk,
    norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
  push_cast [Complex.real_smul]
  ring

open private slotWeight_contDiffAt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse

theorem slotWeight_jet_le {h : ℝ} (hh : 0 < h) (b : Bool) (n : ℕ) :
    ∃ B ≥ 0, ∀ u k : Space3, ‖u‖ = 1 → k ≠ 0 →
      ‖directionalJet u n (fun k => (slotWeight h b k : ℂ)) k‖ ≤
        B * ‖k‖ ^ (slotDegree b - (n : ℝ)) :=
  homogeneous_jet_le _ (fun _ => slotWeight_contDiffAt hh b) (slotWeight_homogeneous h b) n

open TerminalShellDerivatives (momentumSymbol)
open private momentumWord_factor momentumWord_factor_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonSobolev

theorem momentumWord_homogeneous {e : ℝ} {f : Space3 → ℂ} (hf : Homogeneous e f)
    (n : ℕ) (w : Fin n → Axis) : Homogeneous ((n : ℝ) + e) (momentumWord n w f) := by
  induction n with
  | zero => simpa [momentumWord] using hf
  | succ n ih =>
    unfold momentumWord
    have hlin : Homogeneous 1 (momentumSymbol (axis (w 0)) (fun _ => 1)) := by
      intro r hr k _
      simp only [momentumSymbol, real_inner_smul_right, mul_one, Real.rpow_one, Complex.real_smul,
        Complex.ofReal_mul]
      ring
    have hp := homogeneous_mul hlin (ih (Fin.tail w))
    have he : ((n + 1 : ℕ) : ℝ) + e = 1 + ((n : ℝ) + e) := by push_cast; ring
    rw [he]
    change Homogeneous (1 + ((n : ℝ) + e))
      (fun k => Complex.I * (inner ℝ (axis (w 0)) k : ℝ) * momentumWord n (Fin.tail w) f k)
    simpa only [momentumSymbol, mul_one] using hp

theorem momentumWordCoeff_jet_le (n : ℕ) (w : Fin n → Axis) (j : ℕ) :
    ∃ B ≥ 0, ∀ u k : Space3, ‖u‖ = 1 → k ≠ 0 →
      ‖directionalJet u j (momentumWord n w (fun _ => 1)) k‖ ≤
        B * ‖k‖ ^ ((n : ℝ) - (j : ℝ)) := by
  have hc : Homogeneous 0 (fun _ => (1 : ℂ)) := by simp [Homogeneous]
  exact homogeneous_jet_le _ (fun _ _ => (momentumWord_factor_smooth w).contDiffAt)
    (by simpa using momentumWord_homogeneous hc n w) j

/-- Componentwise smoothness of the actual pre-Cotton potential away from
zero follows from that of the Cartesian physical amplitude. -/
theorem potentialSymbol_smooth_off_origin {h : ℝ} (hh : 0 < h) (b : Bool) {A : Amp}
    (hA : ∀ k ≠ 0, ∀ a, ContDiffAt ℝ ∞ (fun x => A x a) k) (a : Component)
    {k : Space3} (hk : k ≠ 0) : ContDiffAt ℝ ∞ (fun x => potentialSymbol h b A x a) k := by
  have hs := slotWeight_contDiffAt hh b hk
  rcases a with ⟨i, j⟩ | a
  · change ContDiffAt ℝ ∞ (fun x => (slotWeight h b x : ℂ) * inverseCotton x (A x) (tt i j)) k
    simp_rw [inverseCotton_tt_coeff]
    apply hs.mul
    have hprod (l m : Axis) : ContDiffAt ℝ ∞
        (fun x => inverseCottonCoeff l x * A x (tt m j)) k :=
      (inverseCottonCoeff_smooth l hk).mul (hA k hk (tt m j))
    fin_cases i
    · exact (hprod 1 2).sub (hprod 2 1)
    · exact (hprod 2 0).sub (hprod 0 2)
    · exact (hprod 0 1).sub (hprod 1 0)
  · cases a
    exact hs.mul (hA k hk sc)

/-- The globally smooth representative of a physical annular potential.
The singular Cotton and Cauchy weights are included in `f`. Removing a
neighborhood of zero leaves the actual tapered symbol unchanged. -/
def annularPotentialData (T : ℝ → Taper) (lo hi : ℝ → ℝ) (hlo : ∀ R, 0 < lo R)
    (hband : ∀ R, 1 ≤ R → tsupport (T R).χ ⊆ Icc (lo R) (hi R))
    (hT : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ) (f : ℝ → Space3 → ℂ)
    (hf : ∀ R, 1 ≤ R → ∀ k ≠ 0, ContDiffAt ℝ ∞ (f R) k) : CartesianPotentialData where
  taper := T
  physical R := extendAnnulus (hlo R) (f R)
  cottonInv _ _ := 1
  positive R hR := fun r hr => (hlo R).trans_le ((hband R (by linarith) hr).1)
  regular R hR := cartesianSymbol_regular (hlo R) (hband R hR) (hT R hR)
    (fun _ _ => (extendAnnulus_smooth (hlo R) (hf R hR)).contDiffAt) (fun _ _ => contDiffAt_const)
  taperSmooth R hR := hT R (by linarith)
  physicalRadial R hR n := by
    have hn : ContDiff ℝ ∞ (fun r : ℝ => r • (n : Space3)) := contDiff_id.smul contDiff_const
    exact (Complex.ofRealCLM.contDiff.pow _).mul ((extendAnnulus_smooth (hlo R) (hf R (by linarith))).comp hn)
  inverseRadial _ _ _ := contDiff_const
  physicalMeasurable R hR := by
    have hv : Continuous (fun ar : Angle × ℝ => ar.2 • (ar.1 : Space3)) :=
      continuous_snd.smul (continuous_subtype_val.comp continuous_fst)
    exact ((Complex.continuous_ofReal.comp continuous_snd).pow 2).measurable.mul
      ((extendAnnulus_smooth (hlo R) (hf R (by linarith))).continuous.comp hv).measurable
  inverseMeasurable _ _ := measurable_const

theorem annularPotentialData_symbol (T : ℝ → Taper) (lo hi : ℝ → ℝ) (hlo : ∀ R, 0 < lo R)
    (hband : ∀ R, 1 ≤ R → tsupport (T R).χ ⊆ Icc (lo R) (hi R))
    (hT : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ) (f : ℝ → Space3 → ℂ)
    (hf : ∀ R, 1 ≤ R → ∀ k ≠ 0, ContDiffAt ℝ ∞ (f R) k) {R : ℝ} (hR : 1 ≤ R) :
    (annularPotentialData T lo hi hlo hband hT f hf).symbol R =
      cartesianSymbol (T R) (f R) (fun _ => 1) :=
  cartesianSymbol_extendAnnulus (hlo R) (T R) (hband R hR) (f R)

open private outer_parameters from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization

/-- The outer transport keeps the larger of the frequency-margin and the
directional-jet scales. In particular it can use a rate above `3/2` to
accommodate the angular cutoff while still gaining from the outer radius. -/
theorem exterior_transport_budget_of_rate (A : ℝ → Space3 → ℂ) (C K rate : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (A R) ∧ HasCompactSupport (A R) ∧
      (0 : Space3) ∉ tsupport (A R))
    (hfreq : ∀ R, 1 ≤ R → ∀ k ∈ tsupport (A R), ‖k‖⁻¹ ≤ R ^ rate)
    (hamp : ∀ i : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ u : Space3, ‖u‖ = 1 →
      jetL1 u i (A R) ≤ D * R ^ (K + rate * (i : ℝ))) :
    ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R, ∀ x ∈ outerRegion C R,
      (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) (A R) j k‖) ≤
        D * R ^ (K + rate * (j : ℝ)) := by
  let Q := (C + 1) / (C + 2)
  have hQ : Q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  choose B hB₀ hB using (fun n : ℕ => reciprocalSlope_jet_le hQ n)
  choose D hD₀ hD using hamp
  refine fun j => ⟨transportConstant B D j 0, transportConstant_nonneg hB₀ hD₀ j 0,
    fun R hR d hd x hx => ?_⟩
  obtain ⟨hx₀, hq₀, hq₁⟩ := outer_parameters hC hR hd hx
  obtain ⟨hA, hAc, hz⟩ := hreg R hR
  let u := direction x
  let q := d / ‖x‖
  let S := R ^ rate
  have hu : ‖u‖ = 1 := direction_norm hx₀
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hscale (i : ℕ) : S ^ i = R ^ (rate * (i : ℝ)) := by
    change (R ^ rate) ^ i = _
    rw [Real.rpow_mul_natCast hr.le]
  have hB' (i : ℕ) (k : Space3) (hk : k ∈ tsupport (A R)) :
      ‖directionalJet u i (reciprocalSlope u q) k‖ ≤ B i * S ^ i := by
    have hk₀ : k ≠ 0 := fun h => hz (h ▸ hk)
    exact (hB i u k hu hk₀ q ⟨hq₀, hq₁⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hfreq R hR k hk) i) (hB₀ i))
  have hD' (i : ℕ) : jetL1 u i (A R) ≤ D i * R ^ K * S ^ i := by
    rw [hscale, mul_assoc, ← Real.rpow_add hr]
    exact hD i R hR u hu
  have h := transportedSymbol_jetL1_le (M := R ^ K) hu hq₀ (hq₁.trans_lt hQ)
    (by positivity : 0 ≤ S) hA hAc hz B D hB₀ hB' hD' j 0
  rw [add_zero, hscale, mul_assoc, ← Real.rpow_add hr] at h
  exact h

/-- Turn a radial allowance and a directional Fourier-symbol allowance
into the bounds consumed by the cutoff Sobolev estimate. The latter is
before the normalized directional transport. -/
def weightedSymbolBounds_of_jets {C Ki Ko rate : ℝ} (hC : 0 ≤ C) (hRate : rate < 3)
    (P : CartesianPotentialData) {n : ℕ} (w : Fin n → Axis)
    (hband : ∀ R, 1 ≤ R → ∀ k ∈ tsupport (P.symbol R), ‖k‖⁻¹ ≤ R ^ rate)
    (hinner : ∀ j : ℕ, 0 < j → ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ a : Angle,
      derivativeL1 (radialSymbol (P.taper R)
        (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * momentumWord n w (P.physical R) (r • (a : Space3)))
        (fun (a : Angle) (r : ℝ) => P.cottonInv R (r • (a : Space3))) a) j ≤
          D * R ^ (Ki + 3 * (j : ℝ) / 2))
    (houter : ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ u : Space3, ‖u‖ = 1 →
      jetL1 u j (momentumWord n w (P.symbol R)) ≤ D * R ^ (Ko + rate * (j : ℝ))) :
    WeightedSymbolBounds C P w where
  Ki := Ki
  Ko := Ko
  rate := rate
  rate_lt := hRate
  inner := hinner
  outer j _ := exterior_transport_budget_of_rate (fun R => momentumWord n w (P.symbol R)) C Ko rate hC
    (fun R hR => by
      obtain ⟨hs, hc, hz⟩ := P.regular R hR
      exact momentumWord_regular w hs hc hz)
    (fun R hR k hk => hband R hR k (momentumWord_support w (P.symbol R) hk)) houter j

open QG.ScalarModel.Null (Harmonics ModeIndex)
open QG.ScalarModel.BH (mode angularFiber)

theorem unitRadialMode_homogeneous (H : Harmonics) (i : ModeIndex) (a : Component) :
    Homogeneous (-1) (fun k => mode H i (fun _ => 1) k a) := by
  intro r hr k hk
  have hb : (r * ‖k‖)⁻¹ • (r • k) = ‖k‖⁻¹ • k := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  simp only [mode, norm_smul, Real.norm_of_nonneg hr.le, hb, one_mul, Real.rpow_neg_one,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
  rw [div_mul_eq_div_div, div_eq_mul_inv]
  ring

private theorem homogeneous_sub {e : ℝ} {f g : Space3 → ℂ}
    (hf : Homogeneous e f) (hg : Homogeneous e g) : Homogeneous e (fun k => f k - g k) := by
  intro r hr k hk
  dsimp only
  rw [hf r hr k hk, hg r hr k hk, smul_sub]

/-- The radial degree of the physical amplitude after the Cauchy weights
and the inverse Cotton multiplier. For raw angular modes, `e = -1`. -/
def potentialDegree (e : ℝ) (b : Bool) (a : Component) : ℝ :=
  slotDegree b + a.elim (fun _ => -3 + e) (fun _ => e)

theorem potentialSymbol_homogeneous (h : ℝ) (b : Bool) {e : ℝ} {A : Amp}
    (hA : ∀ a, Homogeneous e (fun k => A k a)) (a : Component) :
    Homogeneous (potentialDegree e b a) (fun k => potentialSymbol h b A k a) := by
  have hs := slotWeight_homogeneous h b
  rcases a with ⟨i, j⟩ | a
  · change Homogeneous (slotDegree b + (-3 + e))
      (fun x => (slotWeight h b x : ℂ) * inverseCotton x (A x) (tt i j))
    simp_rw [inverseCotton_tt_coeff]
    apply homogeneous_mul hs
    have hprod (l m : Axis) : Homogeneous (-3 + e) (fun x => inverseCottonCoeff l x * A x (tt m j)) :=
      homogeneous_mul (inverseCottonCoeff_homogeneous l) (hA (tt m j))
    fin_cases i
    · exact homogeneous_sub (hprod 1 2) (hprod 2 1)
    · exact homogeneous_sub (hprod 2 0) (hprod 0 2)
    · exact homogeneous_sub (hprod 0 1) (hprod 1 0)
  · cases a
    exact homogeneous_mul hs (hA sc)

/-- Along a positive ray the Cauchy factor, the fixed Cartesian momentum
word and the radial Jacobian combine into one real power of the radius.
The angular coefficient is evaluated only once, on the unit sphere. -/
theorem radialSymbol_annular_eq (T : Taper) {lo hi e : ℝ} (hlo : 0 < lo)
    (hband : tsupport T.χ ⊆ Icc lo hi) {f : Space3 → ℂ} (hf : Homogeneous e f)
    (n : ℕ) (w : Fin n → Axis) (a : Angle) :
    radialSymbol T
      (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * momentumWord n w (extendAnnulus hlo f) (r • (a : Space3)))
      (fun _ _ => 1) a =
    fun r => ((T.χ r : ℂ) * (r ^ (2 + (n : ℝ) + e) : ℝ)) * momentumWord n w f a := by
  funext r
  by_cases hχ : r ∈ tsupport T.χ
  · have hr : 0 < r := hlo.trans_le (hband hχ).1
    have ha : ‖(a : Space3)‖ = 1 := by simp
    have ha₀ : (a : Space3) ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    have hband' : lo ≤ ‖r • (a : Space3)‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg hr.le, ha, mul_one] using (hband hχ).1
    have hext := (extendAnnulus_eventuallyEq hlo f hband').eq_of_nhds
    simp only [radialSymbol, momentumWord_factor w (extendAnnulus hlo f), hext, mul_one]
    rw [← momentumWord_factor w f (r • (a : Space3)), momentumWord_homogeneous hf n w r hr a ha₀]
    have hp : r ^ (2 + (n : ℝ) + e) = r ^ (2 : ℕ) * r ^ ((n : ℝ) + e) := by
      rw [show 2 + (n : ℝ) + e = (2 : ℝ) + ((n : ℝ) + e) by ring, Real.rpow_add hr,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hp]
    push_cast [Complex.real_smul]
    ring
  · simp [radialSymbol, image_eq_zero_of_notMem_tsupport hχ]

theorem radialSymbol_annular_derivativeL1 (T : Taper) {lo hi e : ℝ} (hlo : 0 < lo)
    (hband : tsupport T.χ ⊆ Icc lo hi) {f : Space3 → ℂ} (hf : Homogeneous e f)
    (n : ℕ) (w : Fin n → Axis) (a : Angle) (j : ℕ) :
    derivativeL1 (radialSymbol T
      (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * momentumWord n w (extendAnnulus hlo f) (r • (a : Space3)))
      (fun _ _ => 1) a) j =
    derivativeL1 (fun r => (T.χ r : ℂ) * (r ^ (2 + (n : ℝ) + e) : ℝ)) j * ‖momentumWord n w f a‖ := by
  rw [radialSymbol_annular_eq T hlo hband hf n w a]
  let F : ℝ → ℂ := fun r => (T.χ r : ℂ) * (r ^ (2 + (n : ℝ) + e) : ℝ)
  let c := momentumWord n w f a
  simp only [derivativeL1]
  change (∫ r, ‖iteratedDeriv j (fun t => F t * c) r‖) = _
  simp_rw [mul_comm _ c, ← smul_eq_mul c, iteratedDeriv_fun_const_smul_field c F, norm_smul]
  rw [integral_const_mul, mul_comm]

private def rpowCoefficient (e : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rpowCoefficient e n * (e - (n : ℝ))

/-- Exact derivative of the radial power on the positive band. -/
theorem iteratedDeriv_rpow_cast_pos (e : ℝ) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv j (fun u : ℝ => (u ^ e : ℝ) : ℝ → ℂ) r =
      (rpowCoefficient e j * r ^ (e - (j : ℝ)) : ℝ) := by
  induction j generalizing r with
  | zero => simp [rpowCoefficient]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun u : ℝ => ((u ^ e : ℝ) : ℂ)) =ᶠ[𝓝 r]
        fun x => ((rpowCoefficient e j * x ^ (e - (j : ℝ)) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact ih (show 0 < x from hx)
    rw [heq.deriv_eq]
    have h := ((Real.hasDerivAt_rpow_const (p := e - (j : ℝ)) (Or.inl hr.ne')).const_mul
      (rpowCoefficient e j)).ofReal_comp.deriv
    rw [h, rpowCoefficient]
    push_cast
    rw [show e - ((j : ℝ) + 1) = e - (j : ℝ) - 1 by ring]
    ring

/-- Transfer a possibly radius-dependent angular bound on the unit sphere
to a pointwise Cartesian derivative on the annulus. -/
theorem homogeneous_jet_le_of_sphere {e : ℝ} {f : Space3 → ℂ}
    (hs : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k) (hf : Homogeneous e f) (j : ℕ) {B : ℝ}
    (hB : ∀ u k : Space3, ‖u‖ = 1 → ‖k‖ = 1 → ‖directionalJet u j f k‖ ≤ B)
    {u k : Space3} (hu : ‖u‖ = 1) (hk : k ≠ 0) :
    ‖directionalJet u j f k‖ ≤ B * ‖k‖ ^ (e - (j : ℝ)) := by
  let v := direction k
  have hv : ‖v‖ = 1 := direction_norm hk
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hkv : ‖k‖ • v = k := by simp [v, direction, smul_smul, norm_ne_zero_iff.mpr hk]
  have he := homogeneous_jet e hs hf (norm_pos_iff.mpr hk) hv₀ u j
  rw [hkv] at he
  rw [he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB u v hu hv) (Real.rpow_nonneg (norm_nonneg k) _)

/-- A fixed momentum word contributes only the initial upper-frequency
power `hi^n`. Its derivatives use exactly the annulus inverse-length scale. -/
theorem momentumWordCoeff_annulus_jet_le (n : ℕ) (w : Fin n → Axis) (j : ℕ) :
    ∃ B ≥ 0, ∀ (u k : Space3) (hi S : ℝ), ‖u‖ = 1 → k ≠ 0 → ‖k‖ ≤ hi → ‖k‖⁻¹ ≤ S →
      ‖directionalJet u j (momentumWord n w (fun _ => 1)) k‖ ≤ B * hi ^ n * S ^ j := by
  obtain ⟨B, hB, hb⟩ := momentumWordCoeff_jet_le n w j
  refine ⟨B, hB, fun u k hi S hu hk hh hs => (hb u k hu hk).trans ?_⟩
  have hkn := norm_pos_iff.mpr hk
  rw [Real.rpow_sub hkn, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ hkn.le hh n) (pow_le_pow_left₀ (by positivity) hs j)
      (by positivity) (by positivity [hkn.le.trans hh])) hB

private theorem momentumWord_cartesian_factor {n : ℕ} (w : Fin n → Axis) (T : Taper)
    (f : Space3 → ℂ) : momentumWord n w (cartesianSymbol T f (fun _ => 1)) =
      cartesianSymbol T f (momentumWord n w (fun _ => 1)) := by
  funext k
  rw [momentumWord_factor]
  simp only [cartesianSymbol, mul_one]
  ring

/-- Cartesian derivative budget of the true weighted symbol. The word's
fixed `hi^n` factor is supplied analytically. The remaining jet inputs
are exactly the taper and the unweighted physical amplitude on the band. -/
theorem cartesian_weightedJet_le {n : ℕ} (w : Fin n → Axis) (T : Taper) (f : Space3 → ℂ)
    (u : Space3) (hu : ‖u‖ = 1) {lo hi S Mt Mf : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hS : 0 ≤ S) (hMt : 0 ≤ Mt) (hband : tsupport T.χ ⊆ Icc lo hi)
    (hfreq : lo⁻¹ ≤ S) (hT : ContDiff ℝ ∞ T.χ)
    (hf : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k)
    (Bt Bw Df : ℕ → ℝ) (hBt₀ : ∀ j, 0 ≤ Bt j) (hBw₀ : ∀ j, 0 ≤ Bw j)
    (hBw : ∀ j (v k : Space3) (hi S : ℝ), ‖v‖ = 1 → k ≠ 0 → ‖k‖ ≤ hi → ‖k‖⁻¹ ≤ S →
      ‖directionalJet v j (momentumWord n w (fun _ => 1)) k‖ ≤ Bw j * hi ^ n * S ^ j)
    (hBt : ∀ j k, ‖k‖ ∈ Icc lo hi → ‖directionalJet u j (cartesianTaper T) k‖ ≤ Bt j * Mt * S ^ j)
    (hIf : ∀ j, IntegrableOn (fun k => ‖directionalJet u j f k‖)
      (tsupport (momentumWord n w (cartesianSymbol T f (fun _ => 1)))))
    (hDf : ∀ j, jetL1On u j f (tsupport (momentumWord n w (cartesianSymbol T f (fun _ => 1)))) ≤
      Df j * Mf * S ^ j) (j : ℕ) :
    jetL1 u j (momentumWord n w (cartesianSymbol T f (fun _ => 1))) ≤
      leibnizConstant Bt (leibnizConstant Bw Df) j * (Mt * (hi ^ n * Mf)) * S ^ j := by
  rw [momentumWord_cartesian_factor] at hIf hDf ⊢
  let g := momentumWord n w (fun _ => 1)
  have hmem (k : Space3) (hk : k ∈ tsupport (cartesianSymbol T f g)) : ‖k‖ ∈ Icc lo hi :=
    cartesianSymbol_support T f g hband hk
  have hne (k : Space3) (hk : k ∈ tsupport (cartesianSymbol T f g)) : k ≠ 0 :=
    norm_ne_zero_iff.mp ((hlo.trans_le (hmem k hk).1).ne')
  refine cartesianSymbol_jetL1_le u T f g hS hMt (pow_nonneg hhi n) Bt Bw Df hBt₀ hBw₀
    (fun k hk => ?_) (fun _ _ => (momentumWord_factor_smooth w).contDiffAt)
    (fun k hk => hf k (hne k hk)) (fun i k hk => hBt i k (hmem k hk)) (fun i k hk => ?_) hIf hDf j
  · exact ((Complex.ofRealCLM.contDiff.comp hT).contDiffAt.comp k
      (contDiffAt_norm ℝ (hne k hk))).div_const _
  · exact hBw i u k hi S hu (hne k hk) (hmem k hk).2 ((inv_anti₀ hlo (hmem k hk).1).trans hfreq)

private theorem iteratedDeriv_zero_off_tsupport {f : ℝ → ℂ} {r : ℝ}
    (hr : r ∉ tsupport f) (j : ℕ) : iteratedDeriv j f r = 0 := by
  have he : f =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.1 hr
  simpa using he.iteratedDeriv_eq (n := j)

private theorem iteratedDeriv_integrable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (j : ℕ) : Integrable (fun r => ‖iteratedDeriv j f r‖) := by
  have hs : HasCompactSupport (iteratedDeriv j f) := hc.mono' fun r hr => by
    by_contra hn
    exact hr (iteratedDeriv_zero_off_tsupport hn j)
  exact ((hf.continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport hs).norm

/-- The radial real power pays one inverse radius per derivative. Integrate
all remaining derivatives of the actual taper in the original radial measure. -/
theorem radialPowerWindow_derivativeL1_le (T : Taper) (e : ℝ) {lo hi M S : ℝ}
    (hlo : 0 < lo) (hband : tsupport T.χ ⊆ Icc lo hi) (hT : ContDiff ℝ ∞ T.χ)
    (hM : ∀ r ∈ tsupport T.χ, r ^ e ≤ M) (hfreq : lo⁻¹ ≤ S) (j : ℕ) :
    derivativeL1 (fun r => (T.χ r : ℂ) * (r ^ e : ℝ)) j ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ((‖rpowCoefficient e (j - i)‖ * M) * S ^ (j - i)) *
        derivativeL1 (fun r => (T.χ r : ℂ)) i := by
  let χ (r : ℝ) : ℂ := T.χ r
  let p (r : ℝ) : ℂ := (r ^ e : ℝ)
  let F (r : ℝ) := χ r * p r
  let B (i : ℕ) := (j.choose i : ℝ) * ((‖rpowCoefficient e (j - i)‖ * M) * S ^ (j - i))
  have hc : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hT
  have hsχ : tsupport χ = tsupport T.χ := by simp [tsupport, Function.support, χ]
  have hp (r : ℝ) (hr : r ∈ tsupport T.χ) : ContDiffAt ℝ ∞ p r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r
      ((contDiffAt_id (n := ∞)).rpow_const_of_ne (hlo.trans_le (hband hr).1).ne')
  have hf : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.2
    intro r
    by_cases hr : r ∈ tsupport T.χ
    · exact hc.contDiffAt.mul (hp r hr)
    · have he : χ =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) :=
        notMem_tsupport_iff_eventuallyEq.1 (by simpa only [hsχ] using hr)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [he] with x hx
      simp [F, hx]
  have hcχ : HasCompactSupport χ := by simpa only [HasCompactSupport, hsχ] using T.support
  have hcf : HasCompactSupport F := hcχ.mul_right
  have hpt (r : ℝ) (hr : r ∈ tsupport T.χ) (m : ℕ) :
      ‖iteratedDeriv m p r‖ ≤ (‖rpowCoefficient e m‖ * M) * S ^ m := by
    have hpos := hlo.trans_le (hband hr).1
    have hrinv := (inv_anti₀ hlo (hband hr).1).trans hfreq
    change ‖iteratedDeriv m (fun x : ℝ => ((x ^ e : ℝ) : ℂ)) r‖ ≤ _
    rw [iteratedDeriv_rpow_cast_pos e m hpos, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.rpow_sub hpos, Real.rpow_natCast,
      div_eq_mul_inv, ← inv_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hM r hr) (pow_le_pow_left₀ (by positivity) hrinv m) (by positivity)
        ((Real.rpow_nonneg hpos.le _).trans (hM r hr))) (norm_nonneg _)
  have hintegrable (i : ℕ) : Integrable (fun r => B i * ‖iteratedDeriv i χ r‖) :=
    (iteratedDeriv_integrable hc hcχ i).const_mul _
  change (∫ r, ‖iteratedDeriv j F r‖) ≤ ∑ i ∈ Finset.range (j + 1), B i * ∫ r, ‖iteratedDeriv i χ r‖
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hintegrable i)]
  refine integral_mono (iteratedDeriv_integrable hf hcf j)
    (integrable_finsetSum _ (fun i _ => hintegrable i)) fun r => ?_
  by_cases hr : r ∈ tsupport T.χ
  · rw [iteratedDeriv_fun_mul ((hc.of_le (by simp)).contDiffAt) ((hp r hr).of_le (by simp))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (j.choose i : ℝ) * ‖iteratedDeriv i χ r‖ * ((‖rpowCoefficient e (j - i)‖ * M) * S ^ (j - i)) :=
        mul_le_mul_of_nonneg_left (hpt r hr _) (by positivity)
      _ = B i * ‖iteratedDeriv i χ r‖ := by simp only [B]; ring
  · have hrχ : r ∉ tsupport χ := by simpa only [hsχ] using hr
    have hrF : r ∉ tsupport F := by unfold F; exact fun h => hrχ (tsupport_mul_subset_left h)
    simp only [iteratedDeriv_zero_off_tsupport hrF, iteratedDeriv_zero_off_tsupport hrχ,
      norm_zero, mul_zero, Finset.sum_const_zero, le_refl]

/-- Inner allowance for the actual annular potential family, from the
radial taper derivatives and the order-zero angular amplitude alone. -/
theorem annular_inner_budget {n : ℕ} (w : Fin n → Axis)
    (T : ℝ → Taper) (lo hi : ℝ → ℝ) (hlo : ∀ R, 0 < lo R)
    (hband : ∀ R, 1 ≤ R → tsupport (T R).χ ⊆ Icc (lo R) (hi R))
    (hT : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ) (f : ℝ → Space3 → ℂ)
    (hf : ∀ R, 1 ≤ R → ∀ k ≠ 0, ContDiffAt ℝ ∞ (f R) k)
    (e Kp Kt Ka : ℝ) (hhom : ∀ R, 64 ≤ R → Homogeneous e (f R))
    (hfreq : ∀ R, 64 ≤ R → (lo R)⁻¹ ≤ R ^ (3 / 2 : ℝ))
    (hpower : ∀ R, 64 ≤ R → ∀ r ∈ tsupport (T R).χ, r ^ (2 + (n : ℝ) + e) ≤ R ^ Kp)
    (htaper : ∀ i : ℕ, ∃ D ≥ 0, ∀ R, 64 ≤ R →
      derivativeL1 (fun r => ((T R).χ r : ℂ)) i ≤ D * R ^ (Kt + 3 * (i : ℝ) / 2))
    {A : ℝ} (hA : 0 ≤ A) (hang : ∀ R, 64 ≤ R → ∀ a : Angle,
      ‖momentumWord n w (f R) a‖ ≤ A * R ^ Ka) :
    let P := annularPotentialData T lo hi hlo hband hT f hf
    ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ a : Angle,
      derivativeL1 (radialSymbol (P.taper R)
        (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * momentumWord n w (P.physical R) (r • (a : Space3)))
        (fun (a : Angle) (r : ℝ) => P.cottonInv R (r • (a : Space3))) a) j ≤
          D * R ^ (Kp + Kt + Ka + 3 * (j : ℝ) / 2) := by
  let E := 2 + (n : ℝ) + e
  choose D hD₀ hD using htaper
  let F (j i : ℕ) : ℝ := (j.choose i : ℝ) * ‖rpowCoefficient E (j - i)‖ * D i
  intro P j
  refine ⟨(∑ i ∈ Finset.range (j + 1), F j i) * A,
    mul_nonneg (Finset.sum_nonneg fun i _ => by dsimp [F]; positivity [hD₀ i]) hA,
    fun R hR a => ?_⟩
  have hR₁ : 1 ≤ R := by linarith
  have hr : 0 < R := zero_lt_one.trans_le hR₁
  have hpw (m : ℕ) : (R ^ (3 / 2 : ℝ)) ^ m = R ^ (3 * (m : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  have hcalc := radialPowerWindow_derivativeL1_le (T R) E (hlo R) (hband R hR₁) (hT R hR₁)
    (hpower R hR) (hfreq R hR) j
  have hrad : derivativeL1 (fun r => ((T R).χ r : ℂ) * (r ^ E : ℝ)) j ≤
      (∑ i ∈ Finset.range (j + 1), F j i) * R ^ (Kp + Kt + 3 * (j : ℝ) / 2) := by
    refine hcalc.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hil : i ≤ j := by simpa using Finset.mem_range.mp hi
    calc
      _ ≤ (j.choose i : ℝ) * ((‖rpowCoefficient E (j - i)‖ * R ^ Kp) *
            (R ^ (3 / 2 : ℝ)) ^ (j - i)) * (D i * R ^ (Kt + 3 * (i : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hD i R hR) (by positivity)
      _ = F j i * R ^ (Kp + Kt + 3 * (j : ℝ) / 2) := by
        rw [hpw, show Kp + Kt + 3 * (j : ℝ) / 2 =
          Kp + 3 * ((j - i : ℕ) : ℝ) / 2 + (Kt + 3 * (i : ℝ) / 2) by
            rw [Nat.cast_sub hil]; ring]
        simp_rw [Real.rpow_add hr]
        dsimp [F]
        ring
  change derivativeL1 (radialSymbol (T R)
    (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * momentumWord n w (extendAnnulus (hlo R) (f R)) (r • (a : Space3)))
    (fun _ _ => 1) a) j ≤ _
  rw [radialSymbol_annular_derivativeL1 (T R) (hlo R) (hband R hR₁) (hhom R hR) n w a j]
  refine (mul_le_mul hrad (hang R hR a) (norm_nonneg _) ?_).trans_eq ?_
  · exact mul_nonneg (Finset.sum_nonneg fun i _ => by dsimp [F]; positivity [hD₀ i]) (by positivity)
  · rw [show Kp + Kt + Ka + 3 * (j : ℝ) / 2 = Kp + Kt + 3 * (j : ℝ) / 2 + Ka by ring]
    simp_rw [Real.rpow_add hr]
    ring

/-- The physical component's Cartesian jets in the true shell measure.
Uniform angular jets on the unit sphere propagate to the whole band. The
momentum volume is a fixed polynomial factor, independent of jet order. -/
theorem annular_raw_jetL1On_le {e : ℝ} {f : Space3 → ℂ}
    (hf : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k) (hhom : Homogeneous e f)
    (u : Space3) {s : Set Space3} (hs : IsCompact s)
    {M S B : ℝ} (hM : ∀ k ∈ s, ‖k‖ ^ e ≤ M) (hfreq : ∀ k ∈ s, k ≠ 0 ∧ ‖k‖⁻¹ ≤ S)
    (j : ℕ) (hB₀ : 0 ≤ B)
    (hB : ∀ k : Space3, ‖k‖ = 1 → ‖directionalJet u j f k‖ ≤ B) :
    IntegrableOn (fun k => ‖directionalJet u j f k‖) s ∧
    jetL1On u j f s ≤ (volume s).toReal * (B * M * S ^ j) := by
  have hcont : ContinuousOn (fun k => ‖directionalJet u j f k‖) s :=
    fun k hk => ((directionalJet_smoothAt u j (hf k (hfreq k hk).1)).continuousAt.norm).continuousWithinAt
  have hI : IntegrableOn (fun k => ‖directionalJet u j f k‖) s volume := hcont.integrableOn_compact hs
  refine ⟨hI, ?_⟩
  have hh : ∀ k ∈ s, ‖directionalJet u j f k‖ ≤ B * M * S ^ j := by
    intro k hk
    obtain ⟨hk₀, hkS⟩ := hfreq k hk
    have hkn := norm_pos_iff.mpr hk₀
    have hv := direction_norm hk₀
    have hv₀ : direction k ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    have hkv : ‖k‖ • direction k = k := by simp [direction, smul_smul, norm_ne_zero_iff.mpr hk₀]
    have he := homogeneous_jet e hf hhom hkn hv₀ u j
    rw [hkv] at he
    rw [he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hkn.le _),
      Real.rpow_sub hkn, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, mul_comm _ ‖directionalJet u j f (direction k)‖,
      ← mul_assoc]
    refine mul_le_mul (mul_le_mul (hB _ hv) (hM k hk) (by positivity) hB₀)
      (pow_le_pow_left₀ (by positivity) hkS j) (by positivity) (by positivity [(Real.rpow_nonneg hkn.le e).trans (hM k hk)])
  have : IsFiniteMeasure (volume.restrict s) := ⟨by
    simpa using (hs.measure_lt_top (μ := (volume : Measure Space3)))⟩
  have hI' : Integrable (fun _ : Space3 => B * M * S ^ j) (volume.restrict s) := integrable_const _
  change (∫ k in s, ‖directionalJet u j f k‖) ≤ _
  refine (integral_mono_ae hI hI' ?_).trans_eq ?_
  · exact (ae_restrict_iff' hs.isClosed.measurableSet).2 (Eventually.of_forall hh)
  · simp [integral_const, Measure.real, mul_assoc]

/-- Uniform exterior pre-transport budget for one physical component.
The angular rate can be added to the inverse-band rate. The fixed word uses
the upper-band power `n`, and Lebesgue momentum volume uses the power three. -/
theorem annular_outer_jet_budget {n : ℕ} (w : Fin n → Axis)
    (T : ℝ → Taper) (lo hi : ℝ → ℝ) (hlo : ∀ R, 0 < lo R)
    (hhi : ∀ R, 1 ≤ R → 0 ≤ hi R)
    (hband : ∀ R, 1 ≤ R → tsupport (T R).χ ⊆ Icc (lo R) (hi R))
    (hT : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ) (f : ℝ → Space3 → ℂ)
    (hf : ∀ R, 1 ≤ R → ∀ k ≠ 0, ContDiffAt ℝ ∞ (f R) k)
    (e Kp Ka Kt Ku rate aRate : ℝ) (haRate : 0 ≤ aRate)
    (hhom : ∀ R, 1 ≤ R → Homogeneous e (f R))
    (hfreq : ∀ R, 1 ≤ R → (lo R)⁻¹ ≤ R ^ (rate - aRate))
    (hupper : ∀ R, 1 ≤ R → hi R ≤ R ^ Ku)
    (hpower : ∀ R, 1 ≤ R → ∀ r ∈ Icc (lo R) (hi R), r ^ e ≤ R ^ Kp)
    (htaper : ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ u k : Space3,
      ‖u‖ = 1 → ‖k‖ ∈ Icc (lo R) (hi R) →
      ‖directionalJet u j (cartesianTaper (T R)) k‖ ≤ D * R ^ (Kt + rate * (j : ℝ)))
    (hang : ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ u k : Space3, ‖u‖ = 1 → ‖k‖ = 1 →
      ‖directionalJet u j (f R) k‖ ≤ D * R ^ (Ka + aRate * (j : ℝ))) :
    ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ u : Space3, ‖u‖ = 1 →
      jetL1 u j (momentumWord n w (cartesianSymbol (T R) (f R) (fun _ => 1))) ≤
        D * R ^ (Kt + Kp + Ka + ((n : ℝ) + 3) * Ku + rate * (j : ℝ)) := by
  choose Bt hBt₀ hBt using htaper
  choose Ba hBa₀ hBa using hang
  choose Bw hBw₀ hBw using momentumWordCoeff_annulus_jet_le n w
  let V := Real.pi * 4 / 3
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let Df : ℕ → ℝ := fun j => V * Ba j
  have hDf₀ : ∀ j, 0 ≤ Df j := fun j => mul_nonneg hV (hBa₀ j)
  let D := leibnizConstant Bt (leibnizConstant Bw Df)
  refine fun j => ⟨D j, leibnizConstant_nonneg hBt₀ (fun i => leibnizConstant_nonneg hBw₀ hDf₀ i) j,
    fun R hR u hu => ?_⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  let S := R ^ rate
  let A := momentumWord n w (cartesianSymbol (T R) (f R) (fun _ => 1))
  let s := tsupport A
  have hsmem (k : Space3) (hk : k ∈ s) : ‖k‖ ∈ Icc (lo R) (hi R) :=
    cartesianSymbol_support (T R) (f R) (fun _ => 1) (hband R hR)
      (momentumWord_support w _ hk)
  have hsub : s ⊆ Metric.closedBall (0 : Space3) (hi R) := fun k hk => by
    simpa using (hsmem k hk).2
  have hs : IsCompact s := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hsub
  have hvol : (volume s).toReal ≤ V * (hi R) ^ 3 := by
    have h := ENNReal.toReal_mono (measure_closedBall_lt_top.ne :
      volume (Metric.closedBall (0 : Space3) (hi R)) ≠ ⊤) (measure_mono hsub)
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (hhi R hR), ENNReal.toReal_ofReal hV, mul_comm] at h
    exact h
  have hpw (i : ℕ) (q : ℝ) : (R ^ q) ^ i = R ^ (q * (i : ℝ)) := by
    rw [Real.rpow_mul_natCast hr.le]
  have hraw (i : ℕ) := annular_raw_jetL1On_le (hf R hR) (hhom R hR) u hs
    (fun k hk => hpower R hR _ (hsmem k hk))
    (fun k hk => ⟨norm_ne_zero_iff.mp ((hlo R).trans_le (hsmem k hk).1).ne',
      (inv_anti₀ (hlo R) (hsmem k hk).1).trans (hfreq R hR)⟩) i
    (by positivity [hBa₀ i] : 0 ≤ Ba i * R ^ (Ka + aRate * (i : ℝ))) (fun k hk => hBa i R hR u k hu hk)
  have hJ (i : ℕ) : jetL1On u i (f R) s ≤ Df i * R ^ (Kp + Ka + 3 * Ku) * S ^ i := by
    refine (hraw i).2.trans ?_
    calc
      _ ≤ V * (R ^ Ku) ^ 3 * (Ba i * R ^ (Ka + aRate * (i : ℝ)) * R ^ Kp *
          (R ^ (rate - aRate)) ^ i) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity [hBa₀ i])
        exact hvol.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hhi R hR) (hupper R hR) _) hV)
      _ = V * (R ^ Ku) ^ 3 * (Ba i * R ^ Kp *
            (R ^ (Ka + aRate * (i : ℝ)) * (R ^ (rate - aRate)) ^ i)) := by ring
      _ = _ := by
        have hpow : R ^ (Ka + aRate * (i : ℝ)) * (R ^ (rate - aRate)) ^ i = R ^ Ka * S ^ i := by
          dsimp [S]
          rw [hpw, hpw, ← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 1
          ring
        rw [hpow, hpw, show Kp + Ka + 3 * Ku = Kp + Ka + Ku * 3 by ring]
        dsimp [Df]
        simp_rw [Real.rpow_add hr]
        ring
  have hfreq' := (hfreq R hR).trans (Real.rpow_le_rpow_of_exponent_le hR (by linarith : rate - aRate ≤ rate))
  have hout := cartesian_weightedJet_le w (T R) (f R) u hu (hlo R) (hhi R hR)
    (by positivity : 0 ≤ S) (by positivity : 0 ≤ R ^ Kt) (hband R hR) hfreq' (hT R hR) (hf R hR)
    Bt Bw Df hBt₀ hBw₀ hBw (fun i k hk => by
      dsimp [S]; rw [hpw, mul_assoc, ← Real.rpow_add hr]; exact hBt i R hR u k hu hk)
    (fun i => (hraw i).1) hJ j
  refine hout.trans ?_
  have hD : 0 ≤ D j := leibnizConstant_nonneg hBt₀ (fun i => leibnizConstant_nonneg hBw₀ hDf₀ i) j
  change D j * (R ^ Kt * (hi R ^ n * R ^ (Kp + Ka + 3 * Ku))) * S ^ j ≤ _
  calc
    _ ≤ D j * (R ^ Kt * ((R ^ Ku) ^ n * R ^ (Kp + Ka + 3 * Ku))) * S ^ j := by
      gcongr <;> first | exact hhi R hR | exact hupper R hR
    _ = _ := by
      dsimp [S]
      rw [hpw, hpw, show Kt + Kp + Ka + ((n : ℝ) + 3) * Ku + rate * (j : ℝ) =
        Kt + (Ku * (n : ℝ) + (Kp + Ka + 3 * Ku)) + rate * (j : ℝ) by ring]
      simp_rw [Real.rpow_add hr]
      ring

/-- Unit-sphere jet estimates for a family of Cartesian components. The
order-zero power is independent of the derivative order. -/
def UnitJetBounds (K β : ℝ) (f : ℝ → Space3 → ℂ) : Prop :=
  ∀ j : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ u k : Space3, ‖u‖ = 1 → ‖k‖ = 1 →
    ‖directionalJet u j (f R) k‖ ≤ D * R ^ (K + β * (j : ℝ))

theorem UnitJetBounds.fixed_mul {K β : ℝ} (hβ : 0 ≤ β) {m : Space3 → ℂ} {f : ℝ → Space3 → ℂ}
    (hm : ∀ k ≠ 0, ContDiffAt ℝ ∞ m k) (hf : ∀ R, 1 ≤ R → ∀ k ≠ 0, ContDiffAt ℝ ∞ (f R) k)
    (hM : UnitJetBounds 0 0 (fun _ => m)) (hF : UnitJetBounds K β f) :
    UnitJetBounds K β (fun R k => m k * f R k) := by
  choose B hB₀ hB using hM
  choose D hD₀ hD using hF
  refine fun j => ⟨leibnizConstant B D j, leibnizConstant_nonneg hB₀ hD₀ j, fun R hR u k hu hk => ?_⟩
  have hkn := norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero)
  rw [directionalJet_mul u k j (hm k hkn) (hf R hR k hkn)]
  refine (norm_sum_le _ _).trans ?_
  unfold leibnizConstant
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hb : ‖directionalJet u i m k‖ ≤ B i := by simpa using hB i R hR u k hu hk
  have hF' : ‖directionalJet u (j - i) (f R) k‖ ≤ D (j - i) * R ^ (K + β * (j : ℝ)) := by
    apply (hD (j - i) R hR u k hu hk).trans
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR ?_) (hD₀ _)
    have hle : ((j - i : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j i
    linarith [mul_le_mul_of_nonneg_left hle hβ]
  simp only [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (j.choose i : ℝ) * B i * (D (j - i) * R ^ (K + β * (j : ℝ))) := by
      gcongr
      positivity [hB₀ i]
    _ = _ := by ring

theorem UnitJetBounds.sub {K β : ℝ} {f g : ℝ → Space3 → ℂ}
    (hf : ∀ R, 1 ≤ R → ∀ k ≠ 0, ContDiffAt ℝ ∞ (f R) k)
    (hg : ∀ R, 1 ≤ R → ∀ k ≠ 0, ContDiffAt ℝ ∞ (g R) k)
    (hF : UnitJetBounds K β f) (hG : UnitJetBounds K β g) :
    UnitJetBounds K β (fun R k => f R k - g R k) := by
  choose B hB₀ hB using hF
  choose D hD₀ hD using hG
  refine fun j => ⟨B j + D j, add_nonneg (hB₀ j) (hD₀ j), fun R hR u k hu hk => ?_⟩
  have hkn := norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero)
  have hs : ContDiffAt ℝ ∞ (fun z => (f R) z - (g R) z) k := (hf R hR k hkn).sub (hg R hR k hkn)
  rw [directionalJet_eq_iteratedDeriv u k j hs]
  have hline : ContDiffAt ℝ ∞ (fun t : ℝ => k + t • u) 0 := by fun_prop
  have hl (p : Space3 → ℂ) (hp : ContDiffAt ℝ ∞ p k) :
      ContDiffAt ℝ (j : ℕ∞ω) (fun t : ℝ => p (k + t • u)) 0 :=
    ((show ContDiffAt ℝ ∞ (p ∘ fun t : ℝ => k + t • u) 0 from
      (show ContDiffAt ℝ ∞ p (k + (0 : ℝ) • u) from by simpa using hp).comp 0 hline).of_le (by simp))
  rw [show (fun t : ℝ => f R (k + t • u) - g R (k + t • u)) =
    (fun t : ℝ => f R (k + t • u)) - (fun t : ℝ => g R (k + t • u)) from rfl,
    iteratedDeriv_sub (hl _ (hf R hR k hkn)) (hl _ (hg R hR k hkn)),
    ← directionalJet_eq_iteratedDeriv u k j (hf R hR k hkn),
    ← directionalJet_eq_iteratedDeriv u k j (hg R hR k hkn), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hB j R hR u k hu hk) (hD j R hR u k hu hk))

/-- The inverse Cotton entries and the two Cauchy weights have fixed unit
sphere jets. Therefore they leave the physical angular growth rate unchanged. -/
theorem potentialSymbol_unitJetBounds {h : ℝ} (hh : 0 < h) (b : Bool) {K β : ℝ} (hβ : 0 ≤ β)
    (A : ℝ → Amp)
    (hA : ∀ R, 1 ≤ R → ∀ k ≠ 0, ∀ a, ContDiffAt ℝ ∞ (fun x => A R x a) k)
    (hJ : ∀ a, UnitJetBounds K β (fun R k => A R k a)) (a : Component) :
    UnitJetBounds K β (fun R k => potentialSymbol h b (A R) k a) := by
  have hs : UnitJetBounds 0 0 (fun _ k => (slotWeight h b k : ℂ)) := by
    intro j
    obtain ⟨B, hB₀, hB⟩ := slotWeight_jet_le hh b j
    exact ⟨B, hB₀, fun _ _ u k hu hk => by simpa [hk] using hB u k hu (norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero))⟩
  have hi (l : Axis) : UnitJetBounds 0 0 (fun _ => inverseCottonCoeff l) := by
    intro j
    obtain ⟨B, hB₀, hB⟩ := inverseCottonCoeff_jet_le l j
    exact ⟨B, hB₀, fun _ _ u k hu hk => by simpa [hk] using hB u k hu (norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero))⟩
  rcases a with ⟨i, j⟩ | a
  · change UnitJetBounds K β (fun R x => (slotWeight h b x : ℂ) * inverseCotton x (A R x) (tt i j))
    refine UnitJetBounds.fixed_mul hβ (fun _ => slotWeight_contDiffAt hh b) (fun R hR k hk => ?_) hs ?_
    · simp_rw [inverseCotton_tt_coeff]
      have hp (l m : Axis) := fun (R : ℝ) (hR : 1 ≤ R) (k : Space3) (hk : k ≠ 0) =>
        (inverseCottonCoeff_smooth l hk).mul (hA R hR k hk (tt m j))
      fin_cases i
      · exact (hp 1 2 R hR k hk).sub (hp 2 1 R hR k hk)
      · exact (hp 2 0 R hR k hk).sub (hp 0 2 R hR k hk)
      · exact (hp 0 1 R hR k hk).sub (hp 1 0 R hR k hk)
    · simp_rw [inverseCotton_tt_coeff]
      have hp (l m : Axis) (R : ℝ) (hR : 1 ≤ R) (k : Space3) (hk : k ≠ 0) :=
        (inverseCottonCoeff_smooth l hk).mul (hA R hR k hk (tt m j))
      have hprod (l m : Axis) := UnitJetBounds.fixed_mul hβ (fun _ => inverseCottonCoeff_smooth l)
        (fun R hR k hk => hA R hR k hk (tt m j)) (hi l) (hJ (tt m j))
      fin_cases i
      · exact UnitJetBounds.sub (hp 1 2) (hp 2 1) (hprod 1 2) (hprod 2 1)
      · exact UnitJetBounds.sub (hp 2 0) (hp 0 2) (hprod 2 0) (hprod 0 2)
      · exact UnitJetBounds.sub (hp 0 1) (hp 1 0) (hprod 0 1) (hprod 1 0)
  · cases a
    exact UnitJetBounds.fixed_mul hβ (fun _ => slotWeight_contDiffAt hh b)
      (fun R hR k hk => hA R hR k hk sc) hs (hJ sc)

/-- The order-zero power costs follow just from upper and inverse band
endpoints, for either sign of the fixed radial degree. -/
theorem band_rpow_le {R r L U e : ℝ} (hR : 1 ≤ R) (hr : 0 < r)
    (hl : r⁻¹ ≤ R ^ L) (hu : r ≤ R ^ U) : r ^ e ≤ R ^ (max (U * e) (L * (-e))) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  by_cases he : 0 ≤ e
  · calc
      _ ≤ (R ^ U) ^ e := Real.rpow_le_rpow hr.le hu he
      _ = R ^ (U * e) := (Real.rpow_mul hR₀.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (le_max_left _ _)
  · have he' : 0 ≤ -e := neg_nonneg.mpr (lt_of_not_ge he).le
    calc
      _ = r⁻¹ ^ (-e) := by rw [← Real.rpow_neg_eq_inv_rpow, neg_neg]
      _ ≤ (R ^ L) ^ (-e) := Real.rpow_le_rpow (by positivity) hl he'
      _ = R ^ (L * (-e)) := (Real.rpow_mul hR₀.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (le_max_right _ _)

/-- Each fixed Cartesian momentum insertion is contractive on the unit
sphere, so the inner estimate uses the unweighted angular order zero. -/
theorem momentumWord_norm_le_on_sphere {f : Space3 → ℂ} (n : ℕ) (w : Fin n → Axis)
    {k : Space3} (hk : ‖k‖ = 1) : ‖momentumWord n w f k‖ ≤ ‖f k‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hi : |inner ℝ (axis (w 0)) k| ≤ 1 := by
      simpa [axis, PiLp.norm_single, hk] using abs_real_inner_le_norm (axis (w 0)) k
    simp only [momentumWord, momentumSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans (by simpa using ih (Fin.tail w))

end QG.Scalar.Evaporation.TerminalCauchySymbolBounds
