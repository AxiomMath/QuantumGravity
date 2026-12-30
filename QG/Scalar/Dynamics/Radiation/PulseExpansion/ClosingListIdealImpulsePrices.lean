import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulse

/-! Uniform prices on the exact comoving shear and free letters. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Fields
open private first_kick_annular_price from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickGraph
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private freePrice_add freePrice_finset from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private innerPulseComoving_apply from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c}

/-- One common subpower coefficient for the graph and difference estimates,
with explicit annulus endpoints and the scaled size of the laboratory edge. -/
theorem idealImpulse_quadratic_prices (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (k : ℕ) :
    ∃ C : ℝ → ℝ, (∀ L, 0 ≤ C L) ∧ subpower atTop id C 0 ∧
      ∀ {L : ℝ} (hL : 0 < L) {g : Amp}, Amplitude g →
      (∀ q, ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L) → g q = 0) → ‖shift g‖ ≤ L * N →
      ∀ (b : ℝ) {u : x.H.E} {R D : ℝ},
      (∀ m ≤ max 1 k, x.F.energy.graphBound m u (R ^ m * D)) →
      let w := (idealImpulseQuadratic A hL g).action S B b u
      let G := Real.exp (C L * |b|) * (1 + C L)
      ‖w - u‖ ≤ G * |b| * R * D ∧
      ∀ m ≤ k, x.F.energy.graphBound m w (G * R ^ m * D) := by
  let τ := -1 / c.hbar
  obtain ⟨K, hK, hControl⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  let hlog L := rareReturn_annularLog δ L
  let r L := δ / (2 * hlog L)
  let R₀ L := 2 * (1 + M) * hlog L
  let cost L (m : ℕ) := K m * ((1 + R₀ L) ^ (m + 1) * (1 + (r L)^(-1/2 : ℝ))) ^ 2 *
    Real.sqrt ((4 * Real.pi / 3) * (R₀ L + 1)^3) * R₀ L / Real.sqrt ((r L)^3)
  let C L := ∑ m ∈ Finset.range (k + 1), cost L m * (|τ| * N)
  have hLog (L : ℝ) : 0 < hlog L := zero_lt_one.trans_le (le_max_left _ _)
  have hCost (L : ℝ) (m : ℕ) : 0 ≤ cost L m := by
    dsimp only [cost, r, R₀]
    positivity [hLog L, hK m]
  have hC : ∀ L, 0 ≤ C L := fun L =>
    Finset.sum_nonneg fun m _ => by positivity [hCost L m]
  have hGrowth : subpower atTop id C 0 :=
    freePrice_finset _ fun m _ => first_kick_annular_price K m hδ hM (|τ| * N)
  refine ⟨C, hC, hGrowth, ?_⟩
  intro L hL g hg hEdge hSize b u R D hGraph w G
  let kg m := cost L m / L * ‖shift ((τ : ℂ) • g)‖
  have hSupp : ∀ᵐ q ∂volume, ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L) →
      frameRep (shift (τ • g)) q = 0 := by
    apply shift_support (line_valid hg τ)
    intro q hq
    simp only [Pi.smul_apply, hEdge q hq, smul_zero]
  have hQ : (idealImpulseQuadratic A hL g).GraphControl S B (S.fock c.hbar).energy kg := by
    have hCosts : kg = fun m => K m * ((1 + R₀ L) ^ (m + 1) * (1 + (r L)^(-1/2 : ℝ))) ^ 2 *
        Real.sqrt ((4 * Real.pi / 3) * (R₀ L + 1)^3) * R₀ L / (L * Real.sqrt ((r L)^3)) *
        ‖shift ((τ : ℂ) • g)‖ := by
      funext m
      dsimp only [kg, cost]
      rw [div_div, mul_comm (Real.sqrt ((r L)^3)) L]
    rw [hCosts]
    exact hControl hL (shift (τ • g)) B hSupp
  have hKg (m : ℕ) (hm : m ≤ k) : kg m ≤ C L := by
    dsimp only [kg]
    rw [shift_smul τ hg, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ cost L m / L * (|τ| * (L * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSize (abs_nonneg _))
          (div_nonneg (hCost L m) hL.le)
      _ = cost L m * (|τ| * N) := by field_simp
      _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ => cost L i * (|τ| * N))
        (fun i _ => mul_nonneg (hCost L i) (mul_nonneg (abs_nonneg _) hN))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hExp (m : ℕ) (hm : m ≤ k) :
      Real.exp (kg m * |b|) ≤ Real.exp (C L * |b|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hKg m hm) (abs_nonneg _))
  have hExpG (m : ℕ) (hm : m ≤ k) : Real.exp (kg m * |b|) ≤ G := by
    exact (hExp m hm).trans (le_mul_of_one_le_right (Real.exp_nonneg _) (by linarith [hC L]))
  have hNormG : Real.exp (kg 0 * |b|) * kg 0 ≤ G := by
    refine mul_le_mul (hExp 0 (Nat.zero_le k)) ?_ (hQ.nonneg 0) (Real.exp_nonneg _)
    exact (hKg 0 (Nat.zero_le k)).trans (by linarith)
  have hG₀ : 0 ≤ G := by dsimp only [G]; positivity [hC L]
  have hEnergy := (S.energyScale c.quantum).nonnegative
  constructor
  · obtain ⟨z, hz, hzn⟩ := hGraph 1 (le_max_left _ _)
    rw [hF] at hz
    obtain ⟨y, hy, hyN⟩ := hQ.action_sub_bound hEnergy 0 b
      (by simpa only [zero_add] using hz)
    rw [Nat.cast_zero, powerZero] at hy
    change w - u = y at hy
    rw [hy]
    calc
      _ ≤ |b| * Real.exp (kg 0 * |b|) * kg 0 * ‖z‖ := hyN
      _ ≤ |b| * G * ‖z‖ := by
        rw [mul_assoc |b|]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNormG (abs_nonneg _)) (norm_nonneg _)
      _ ≤ |b| * G * (R ^ 1 * D) :=
        mul_le_mul_of_nonneg_left hzn (mul_nonneg (abs_nonneg _) hG₀)
      _ = _ := by rw [pow_one]; ring
  · intro m hm
    obtain ⟨z, hz, hzn⟩ := hGraph m (hm.trans (le_max_right _ _))
    rw [hF] at hz ⊢
    obtain ⟨y, hy, hyN⟩ := hQ.action_bound hEnergy m b hz
    refine ⟨y, hy, hyN.trans ?_⟩
    calc
      _ ≤ G * ‖z‖ := mul_le_mul_of_nonneg_right (hExpG m hm) (norm_nonneg _)
      _ ≤ G * (R ^ m * D) := mul_le_mul_of_nonneg_left hzn hG₀
      _ = _ := by simp only [mul_assoc]

private theorem innerPulseImpulseEdge_support {T L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) {δ M : ℝ}
    (hfSupp : ∀ q, ‖q‖ ∉ Icc δ M → f q = 0)
    {j : ℕ} (hj : j = 2 ∨ j = 8) :
    let g := innerPulseImpulseEdge T f L j
    (∀ q, ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L) → g q = 0) ∧
      ‖shift g‖ ≤ L * (2 * normAmp f) := by
  obtain ⟨_, hq, hOpen, hClose, hOpenN, hCloseN⟩ :=
    closing_nonlinear_lab_inputs hf hfSupp T hL
  rcases hj with rfl | rfl
  · exact ⟨hOpen, hOpenN⟩
  · refine ⟨fun q hq' => ?_, ?_⟩
    · simp only [innerPulseImpulseEdge, Pi.neg_apply, hClose q hq', neg_zero]
    · simpa only [innerPulseImpulseEdge, shift_neg hq, norm_neg] using hCloseN

private theorem innerPulseImpulse_zero (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (V : Fin 2 → ℝ → Unitary x.H x.H) (T : ℝ) (f : Amp) (L : ℝ)
    {j : ℕ} (hj : j = 2 ∨ j = 8) (u : x.H.E) :
    innerPulseLetter x A S B V T f L 0 j u = u := by
  rcases hj with rfl | rfl <;>
    simp only [innerPulseLetter, innerPulseComoving_apply, rareReturnOutgoingClosingLast,
      mul_zero, zero_smul, freeFlight_zero_amp, neg_zero, A.W_zero,
      LinearIsometryEquiv.symm_apply_apply]

/-- The two physical impulse slots share a subpower price. With the exact
exit label and oriented angle the model error is zero. The only smallness
condition for this price is on the explicit strength times graph coefficient. -/
theorem innerPulseImpulse_prices (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Amplitude f) {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hfSupp : ∀ q, ‖q‖ ∉ Icc δ M → f q = 0) (k : ℕ) :
    ∃ C G : ℝ → ℝ, (∀ L, 0 ≤ C L) ∧ (∀ L, 1 ≤ G L) ∧
      subpower atTop id C 0 ∧ subpower atTop id G 0 ∧
      ∀ (V : Fin 2 → ℝ → Unitary x.H x.H) (T : ℝ)
        {L : ℝ} (hL : 0 < L) (b : ℝ), C L * |b| ≤ 1 →
      ∀ (labels : ℕ → Amp) (angle : ℕ → ℝ) {j : ℕ}, (j = 2 ∨ j = 8) →
      Amplitude (labels j) →
      labels (j + 1) = idealImpulseExit A L (labels j)
        ((b : ℂ) • innerPulseImpulseEdge T f L j) →
      angle j = idealImpulseAngle A L (labels j)
        ((b : ℂ) • innerPulseImpulseEdge T f L j) →
      ∀ {u : x.H.E} {R D : ℝ},
      (∀ m ≤ max 1 k, x.F.energy.graphBound m u (R ^ m * D)) →
      let w := idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle j u
      w = (idealImpulseQuadratic A hL (innerPulseImpulseEdge T f L j)).action S B b u ∧
      ‖w - innerPulseLetter x A S B V T f L 0 j u‖ ≤ G L * |b| * R * D ∧
      ∀ m ≤ k, x.F.energy.graphBound m w (G L * R ^ m * D) := by
  obtain ⟨C, hC, hCGrowth, hPrice⟩ :=
    idealImpulse_quadratic_prices A S B hF hδ hM
      (show 0 ≤ 2 * normAmp f by unfold normAmp; positivity) k
  let G L := Real.exp 1 * (1 + C L)
  have hG : ∀ L, 1 ≤ G L := fun L =>
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (by linarith [hC L])
  have hGgrowth : subpower atTop id G 0 :=
    radialSubpower_mul (radialSubpower_const (Real.exp 1))
      (freePrice_add (radialSubpower_const 1) hCGrowth)
  refine ⟨C, G, hC, hG, hCGrowth, hGgrowth, ?_⟩
  intro V T L hL b hb labels angle j hj ha hExit hAngle u R D hGraph w
  have hw := innerPulseImpulse_exact A S B hF V T hf hL b labels angle hj ha u hExit hAngle
  have hg := innerPulseImpulseEdge_valid (T := T) hL hf hj
  obtain ⟨hSupport, hSize⟩ := innerPulseImpulseEdge_support (T := T) hL hf hfSupp hj
  obtain ⟨hDiff, hBound⟩ := hPrice hL hg hSupport hSize b hGraph
  have hGcomp : Real.exp (C L * |b|) * (1 + C L) ≤ G L :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (by linarith [hC L])
  have hRD : 0 ≤ R * D := by
    obtain ⟨z₁, _, hz₁⟩ := hGraph 1 (le_max_left _ _)
    exact (norm_nonneg z₁).trans (by simpa only [pow_one] using hz₁)
  change w = _ at hw
  refine ⟨hw, ?_, ?_⟩
  · rw [hw, innerPulseImpulse_zero A S B V T f L hj]
    exact hDiff.trans (by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hGcomp (mul_nonneg (abs_nonneg _) hRD))
  · intro m hm
    rw [hw]
    obtain ⟨y, hy, hyn⟩ := hBound m hm
    obtain ⟨zₘ, _, hzₘ⟩ := hGraph m (hm.trans (le_max_right _ _))
    have hRmD : 0 ≤ R ^ m * D := (norm_nonneg zₘ).trans hzₘ
    exact ⟨y, hy, hyn.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hGcomp hRmD)⟩

/-- The free letter has zero difference from its model and preserves every
incident energy price at its original order. -/
theorem innerPulseWait_prices (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (T : ℝ) (f : Amp) (L b : ℝ) (labels : ℕ → Amp) (angle : ℕ → ℝ)
    (ha : Amplitude (labels 5)) (hExit : labels 6 = freeFlight T (labels 5))
    (hAngle : angle 5 = 0) {u : x.H.E} {p D : ℝ} (hGraph : x.F.energy.graphBound p u D) :
    let w := idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle 5 u
    w = innerPulseLetter x A S B V T f L 0 5 u ∧ x.F.energy.graphBound p w D := by
  intro w
  have hw : w = x.F.free T u :=
    innerPulseWait_exact A S B hF V T f L b labels angle ha hExit hAngle u
  rw [hw]
  constructor
  · exact (translations_time x.F T u).symm
  · obtain ⟨z, hz, hn⟩ := hGraph
    obtain ⟨hy, hyN⟩ := response_free_energyGraph p T hz
    exact ⟨_, hy, hyN.le.trans hn⟩

end QG.Scalar.Dynamics.Radiation
