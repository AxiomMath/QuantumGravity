import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinear
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Spectral.Interpolate

/-! Graph control of the exact comoving nonlinear-minus-ordinary Weyl column. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Laboratory

open private affinePart affine_action riesz from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

variable {H : Hilbert} {c : Constants}

private theorem halfGraph_add {E : Spectrum H} {u v : H.E} {C D : ℝ}
    (hu : E.graphBound (1/2) u C) (hv : E.graphBound (1/2) v D) :
    E.graphBound (1/2) (u + v) (C + D) := by
  obtain ⟨y, hy, hC⟩ := hu
  obtain ⟨z, hz, hD⟩ := hv
  exact ⟨y + z, graphMem.mpr ((E.power (1/2)).graph.add_mem (graphMem.mp hy) (graphMem.mp hz)),
    (norm_add_le _ _).trans (add_le_add hC hD)⟩

private theorem halfGraph_smul {E : Spectrum H} {v : H.E} {C : ℝ}
    (a : ℂ) (hv : E.graphBound (1/2) v C) :
    E.graphBound (1/2) (a • v) (‖a‖ * C) := by
  obtain ⟨y, hy, hC⟩ := hv
  refine ⟨a • y, graphMem.mpr ((E.power (1/2)).graph.smul_mem a (graphMem.mp hy)), ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hC (norm_nonneg a)

theorem areaWick_unitary_halfGraph_of_one {E : Spectrum H} (hE : E.nonnegative)
    (U : Unitary H H) {C : ℝ} (hC : 1 ≤ C)
    (hOne : ∀ v y : H.E, Graph (E.power 1) v y → E.graphBound 1 (U v) (C * ‖y‖))
    {v y : H.E} (hy : Graph (E.power (1/2)) v y) :
    E.graphBound (1/2) (U v) (C * ‖y‖) := by
  let T := unitaryOp U
  have hT : ‖T‖ ≤ C := by
    apply T.opNorm_le_bound (zero_le_one.trans hC)
    intro z
    change ‖U z‖ ≤ C * ‖z‖
    rw [U.norm_map]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  have hHalf := powerGraphBoundInterpolate E E hE hE
    (p := 1) (q := 1) zero_le_one zero_le_one T (zero_le_one.trans hC) hT hOne
    (1/2) (by constructor <;> norm_num) v y (by simpa only [one_mul] using hy)
  change E.graphBound (1 * (1/2)) (U v) (C * ‖y‖) at hHalf
  simpa only [one_mul] using hHalf

private theorem wick_action_halfGraph {E : Spectrum H} {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {K : ℕ → ℝ} (hP : P.GraphControl S B E K) (hE : E.nonnegative)
    (t : ℝ) {v y : H.E} (hy : Graph (E.power (1/2)) v y) :
    E.graphBound (1/2) (P.action S B t v) (Real.exp (K 1 * |t|) * ‖y‖) :=
  areaWick_unitary_halfGraph_of_one hE (P.action S B t)
    (Real.one_le_exp (mul_nonneg (hP.nonneg 1) (abs_nonneg t)))
    (fun v y hy => by
      simpa only [Nat.cast_one] using
        hP.action_bound hE 1 t (v := v) (y := y) (by simpa only [Nat.cast_one] using hy))
    hy

/-- A half-order insertion on the input controls the signed action difference
in the same graph. The propagation constant uses order one, and the
insertion can be supplied directly by the weighted vacuum coefficient. -/
theorem areaWick_action_sub_halfGraph {E : Spectrum H} {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {K : ℕ → ℝ} (hP : P.GraphControl S B E K) (hE : E.nonnegative)
    (t : ℝ) {v u : H.E} {A : ℝ} (hu : Graph (P.stoneSpectrum S B).operator v u)
    (hA : E.graphBound (1/2) u A) :
    E.graphBound (1/2) (P.action S B t v - v)
      (|t| * Real.exp (K 1 * |t|) * A) := by
  obtain ⟨z, hz, hzN⟩ := hA
  apply graphBound_of_displacementPowerCuts E hE (by norm_num : (0 : ℝ) ≤ 1/2)
  intro n _
  let D := displacementPowerCut E (1/2) n
  let date (s : ℝ) := t*s
  let w (s : ℝ) := D (P.action S B (date s) v)
  let dw (s : ℝ) := D (t • (Complex.I • P.action S B (date s) u))
  have hDate (s : ℝ) : HasDerivAt date t s := by simpa [date] using (hasDerivAt_id s).const_mul t
  have hDer (s : ℝ) : HasDerivAt w (dw s) s :=
    Cutoffs.fixedDerivative D ((stoneAlong (P.stone_action S B) hu (date s)).2.scomp s (hDate s))
  have hNorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖dw s‖ ≤ |t| * Real.exp (K 1 * |t|) * A := by
    obtain ⟨z', hz', hz'N⟩ := wick_action_halfGraph hP hE (date s) hz
    have hTime : |date s| ≤ |t| := by
      change |t*s| ≤ |t|
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hs.2
    dsimp only [dw]
    rw [map_real_smul D D.continuous, map_smul, norm_smul, norm_smul,
      Complex.norm_I, one_mul, Real.norm_eq_abs]
    have hCut := displacementPowerCut_norm_le E hE (by norm_num : (0 : ℝ) ≤ 1/2) n hz'
    calc
      _ ≤ |t| * (Real.exp (K 1 * |date s|) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hCut.trans hz'N) (abs_nonneg _)
      _ ≤ |t| * (Real.exp (K 1 * |t|) * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTime (hP.nonneg 1)))
          hzN (norm_nonneg _) (Real.exp_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have hL := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := w) (f' := dw)
    (fun s _ => (hDer s).hasDerivWithinAt) (fun s hs => hNorm s ⟨hs.1, hs.2.le⟩)
  simpa only [w, date, mul_zero, mul_one, P.action_zero, ← map_sub] using hL

/-- A scalar phase times one controlled Wick action, with the same signed
subtraction on an arbitrary input in the half-order graph. -/
theorem areaWick_phase_action_sub_halfGraph {E : Spectrum H} {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {K : ℕ → ℝ} (hP : P.GraphControl S B E K) (hE : E.nonnegative)
    (t r : ℝ) {v u : H.E} {A D R : ℝ} (hu : Graph (P.stoneSpectrum S B).operator v u)
    (hA : E.graphBound (1/2) u A) (hD : E.graphBound (1/2) v D) (hR : |r| ≤ R) :
    E.graphBound (1/2) (wave t r • P.action S B t v - v)
      (|t| * (Real.exp (K 1 * |t|) * A + R * D)) := by
  let γ := wave t r
  have hγ : ‖γ‖ = 1 := waveNorm t r
  have hγ' : ‖γ - 1‖ ≤ |t| * R := by
    have h := wave_sub_bound t r 0
    simp only [wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hD.choose_spec.2
  have hA' := halfGraph_smul γ (areaWick_action_sub_halfGraph hP hE t hu hA)
  have hD' := halfGraph_smul (γ - 1) hD
  obtain ⟨z, hz, hzN⟩ := halfGraph_add hA' hD'
  have hSum : γ • (P.action S B t v - v) + (γ - 1) • v =
      γ • P.action S B t v - v := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hSum] at hz
  refine ⟨z, hz, ?_⟩
  rw [hγ, one_mul] at hzN
  exact (hzN.trans (add_le_add_right (mul_le_mul_of_nonneg_right hγ' hD₀) _)).trans_eq
    (by ring)

/-- The shift of the actual dilated label, with the full Wick form pulled
back by the literal unitary dilation. -/
def areaComovingWickForm (A : Shear c) {L : ℝ} (hL : 0 < L) (f : Amp) : WickForm :=
  (A.form (shift (dilate L f))).pullback (dilationFrame hL)

/-- The centered linear factor of the same pulled-back Wick form. -/
def areaWickLinearPart (P : WickForm) : WickForm :=
  affinePart P.L 0

/-- The comoving difference of the nonlinear Weyl and ordinary Weyl on the
same vacuum, before extracting its scalar and centered factors. -/
def areaComovingWeylDefect (A : Shear c) (S : Sectors H) (B : WhiteBasis) (L : ℝ)
    (f : Amp) : H.E :=
  (S.scaling L).symm (A.W S B (dilate L f) S.vac - S.displacement (dilate L f) S.vac)

private theorem action_split_centered (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) (t : ℝ) (v : H.E) :
    P.action S B t v = wave t P.r • (areaWickLinearPart P).action S B t
      (P.quadraticPart.action S B t v) := by
  rw [P.action_split]
  unfold areaWickLinearPart
  rw [affine_action, show wave t 0 = 1 by simp [wave], one_smul]
  rfl

/-- The comoving ordinary factor is exactly the displacement of the original
label. The quadratic and linear factors act on the original cut vacuum. -/
theorem areaComovingWeylDefect_split (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    let P := areaComovingWickForm A hL f
    let t := -1 / c.hbar
    areaComovingWeylDefect A S B L f =
      S.displacement f (wave t P.r • (areaWickLinearPart P).action S B t
        (P.quadraticPart.action S B t S.vac) - S.vac) := by
  intro P t
  have hVac := S.scaling_vac hL
  have hVac' : (S.scaling L).symm S.vac = S.vac := by
    simpa only [hVac] using (S.scaling L).symm_apply_apply S.vac
  have h (v : H.E) : (S.scaling L).symm (S.displacement (dilate L f) v) =
      S.displacement f ((S.scaling L).symm v) := by
    apply (S.scaling L).injective
    rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_displacement hL hf,
      LinearIsometryEquiv.apply_symm_apply]
  have hWick : (S.scaling L).symm ((A.form (shift (dilate L f))).action S B t S.vac) =
      P.action S B t S.vac := by
    simpa only [hVac, P, areaComovingWickForm] using WickForm.action_pullback_dilation S B hL
      (A.form (shift (dilate L f))) t S.vac
  calc
    areaComovingWeylDefect A S B L f = S.displacement f (P.action S B t S.vac - S.vac) := by
      unfold areaComovingWeylDefect
      rw [map_sub, A.W_apply, Shear.twist, h, h, hVac', ← map_sub]
      rw [hWick]
    _ = _ := congrArg (fun v => S.displacement f (v - S.vac)) (action_split_centered S B P t S.vac)

/-- The graph budget combines the two centered vacuum insertions and the
scalar phase price before transporting through the unchanged displacement. -/
theorem areaComovingWeylDefect_halfGraph (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) {E : Spectrum H} (hE : E.nonnegative)
    {KQ KL : ℕ → ℝ} {aQ aL aR C : ℝ} (hC : 1 ≤ C) (hR : |(areaComovingWickForm A hL f).r| ≤ aR)
    (hDisp : ∀ v y : H.E, Graph (E.power (1/2)) v y →
      E.graphBound (1/2) (S.displacement f v) (C * ‖y‖))
    (hVac : Graph (E.power (1/2)) S.vac S.vac) :
    let P := areaComovingWickForm A hL f
    let Q := P.quadraticPart
    let F := areaWickLinearPart P
    Q.GraphControl S B E KQ →
    F.GraphControl S B E KL →
    (∃ y, Graph (Q.stoneSpectrum S B).operator S.vac y ∧ E.graphBound (1/2) y aQ) →
    (∃ y, Graph (F.stoneSpectrum S B).operator S.vac y ∧ E.graphBound (1/2) y aL) →
    let t := -1 / c.hbar
    E.graphBound (1/2) (areaComovingWeylDefect A S B L f)
      (C * |t| * (Real.exp ((KQ 1 + KL 1) * |t|) * aQ +
        Real.exp (KL 1 * |t|) * aL + aR)) := by
  intro P Q F hQ hF hQv hFv t
  obtain ⟨q, hq, hqGraph⟩ := hQv
  obtain ⟨l, hl, hlGraph⟩ := hFv
  have hq' := areaWick_action_sub_halfGraph hQ hE t hq hqGraph
  have hl' := areaWick_action_sub_halfGraph hF hE t hl hlGraph
  obtain ⟨y, hy, hyN⟩ := hq'
  obtain ⟨z, hz, hzN⟩ := wick_action_halfGraph hF hE t hy
  let γ := wave t P.r
  have hγ : ‖γ‖ = 1 := waveNorm t P.r
  have hγ' : ‖γ - 1‖ ≤ |t| * aR := by
    have h := wave_sub_bound t P.r 0
    simp only [wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  let Z := γ • (F.action S B t (Q.action S B t S.vac)) - S.vac
  have hZ : Z = γ • (F.action S B t (Q.action S B t S.vac - S.vac)) +
      γ • (F.action S B t S.vac - S.vac) + (γ - 1) • S.vac := by
    unfold Z
    rw [map_sub, smul_sub, smul_sub, sub_smul, one_smul]
    abel
  have ha := halfGraph_smul γ (show E.graphBound (1/2)
      (F.action S B t (Q.action S B t S.vac - S.vac))
      (Real.exp (KL 1 * |t|) * (|t| * Real.exp (KQ 1 * |t|) * aQ)) from
      ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left hyN (Real.exp_nonneg _))⟩)
  have hb := halfGraph_smul γ hl'
  have hc := halfGraph_smul (γ - 1) (show E.graphBound (1/2) S.vac 1 from
    ⟨S.vac, hVac, S.vac_norm.le⟩)
  obtain ⟨w, hw, hwN⟩ := halfGraph_add (halfGraph_add ha hb) hc
  rw [← hZ] at hw
  rw [areaComovingWeylDefect_split A S B hL hf]
  obtain ⟨j, hj, hjN⟩ := hDisp Z w hw
  refine ⟨j, hj, hjN.trans ?_⟩
  rw [hγ, one_mul, one_mul, mul_one] at hwN
  have hPrice := hwN.trans (add_le_add_right hγ' _)
  refine (mul_le_mul_of_nonneg_left hPrice (zero_le_one.trans hC)).trans_eq ?_
  rw [add_mul, Real.exp_add]
  ring

/-- The integer control supplies a half-order insertion on an input in the
second graph domain. -/
theorem areaWick_insert_halfGraph_of_two {E : Spectrum H} {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {K : ℕ → ℝ} (hP : P.GraphControl S B E K) (hE : E.nonnegative)
    {v z : H.E} (hz : Graph (E.power 2) v z) :
    ∃ y, Graph (P.stoneSpectrum S B).operator v y ∧ E.graphBound (1/2) y (K 1 * ‖z‖) := by
  obtain ⟨T, _, _, _, _, _, hT, _⟩ := hP 0
  obtain ⟨q, hq, _⟩ := powerMono hE (by norm_num : (1 : ℝ) ≤ 2) hz
  have hY : Graph (P.stoneSpectrum S B).operator v (T q) := by
    rw [(graphInverse_iff hE 1 v q).mp (by simpa only [Nat.cast_one] using hq)]
    exact hT q
  obtain ⟨u, hu, huN⟩ := hP.insert_bound hE 1 (by simpa using hz) hY
  obtain ⟨w, hw, hwN⟩ := powerMono hE (by norm_num : (1/2 : ℝ) ≤ 1)
    (show Graph (E.power 1) (T q) u by simpa only [Nat.cast_one] using hu)
  exact ⟨T q, hY, w, hw, hwN.trans huN⟩

/-- The one-Wick comparison for a displaced input with an integer graph
bound, transported through an outer unitary on the half-order graph. -/
theorem areaWick_displaced_phase_action_sub_halfGraph_of_two
    {E : Spectrum H} {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {K : ℕ → ℝ} (hP : P.GraphControl S B E K) (hE : E.nonnegative)
    (U : Unitary H H) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ v y : H.E, Graph (E.power (1/2)) v y →
      E.graphBound (1/2) (U v) (C * ‖y‖))
    (t r : ℝ) {v z : H.E} {D R : ℝ} (hz : Graph (E.power 2) v z)
    (hD : ‖z‖ ≤ D) (hR : |r| ≤ R) :
    E.graphBound (1/2) (U (wave t r • P.action S B t v - v))
      (C * |t| * (Real.exp (K 1 * |t|) * K 1 + R) * D) := by
  obtain ⟨u, hu, hu'⟩ := areaWick_insert_halfGraph_of_two hP hE hz
  obtain ⟨x, hx, hxN⟩ := powerMono hE (by norm_num : (1/2 : ℝ) ≤ 2) hz
  obtain ⟨w, hw, hwN⟩ := areaWick_phase_action_sub_halfGraph hP hE t r hu
    hu' ⟨x, hx, hxN⟩ hR
  obtain ⟨j, hj, hjN⟩ := hU _ _ hw
  have hK : 0 ≤ Real.exp (K 1 * |t|) * K 1 + R :=
    add_nonneg (mul_nonneg (Real.exp_nonneg _) (hP.nonneg 1)) ((abs_nonneg _).trans hR)
  refine ⟨j, hj, hjN.trans ?_⟩
  calc
    C * ‖w‖ ≤ C * (|t| * (Real.exp (K 1 * |t|) * (K 1 * ‖z‖) + R * ‖z‖)) :=
      mul_le_mul_of_nonneg_left hwN hC
    _ = C * |t| * (Real.exp (K 1 * |t|) * K 1 + R) * ‖z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg hC (abs_nonneg _)) hK)

/-- Specialize the order-two insertion to the original normalized vacuum. -/
theorem areaWick_vacuum_insert_halfGraph {E : Spectrum H} {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {K : ℕ → ℝ} (hP : P.GraphControl S B E K) (hE : E.nonnegative)
    (hVac : Graph (E.power 2) S.vac S.vac) :
    ∃ y, Graph (P.stoneSpectrum S B).operator S.vac y ∧ E.graphBound (1/2) y (K 1) := by
  simpa only [S.vac_norm, mul_one] using areaWick_insert_halfGraph_of_two hP hE hVac

end QG.Scalar.Laboratory
