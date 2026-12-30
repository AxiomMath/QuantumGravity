import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyCoefficients
import Mathlib.MeasureTheory.Function.Holder

/-! Apply the quadratic conjugation estimate to the literal joint
momentum-plus-count cap on the original phase chart. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal
open QG.ScalarModel (Space3 Amp Constants)
open QG.Boson

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalQuadraticGraph
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open QG.Scalar.Evaporation.TerminalSymplecticPath
open private chartEmbedding chartEmbedding_apply ambientSkew ambientSkew_norms
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePhysicalCappedTransport

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000

private abbrev PhysicalMap := RealFrameAmbient →L[ℝ] RealFrameAmbient

private def scalarMultiplier {f : Space3 → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ p, ‖f p‖ ≤ C) : RealFrameAmbient →L[ℂ] RealFrameAmbient :=
  let h : MemLp (fun p => (f p : ℂ)) ∞ (volume : Measure Space3) :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa only [Complex.norm_real] using hC p)
  ((ContinuousLinearMap.lsmul ℂ ℂ (E := RealFrameFibre)).holderL volume ∞ 2 2)
    (h.toLp (fun p => (f p : ℂ)))

private theorem scalarMultiplier_ae {f : Space3 → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ p, ‖f p‖ ≤ C) (v : RealFrameAmbient) :
    ⇑(scalarMultiplier hf hC v) =ᵐ[volume] fun p => (f p : ℂ) • v p := by
  let h : MemLp (fun p => (f p : ℂ)) ∞ (volume : Measure Space3) :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa only [Complex.norm_real] using hC p)
  exact ((ContinuousLinearMap.lsmul ℂ ℂ (E := RealFrameFibre)).coeFn_holder (h.toLp _) v).trans
    (h.coeFn_toLp.mono fun p hp => by
      change h.toLp (fun p => (f p : ℂ)) p • v p = _
      rw [hp])

private def Multiplies (A : PhysicalMap) (f : Space3 → ℝ) : Prop :=
  ∀ v : RealFrameAmbient, ⇑(A v) =ᵐ[volume] fun p => (f p : ℂ) • v p

private theorem multiplies_mul {A B : PhysicalMap} {a b : Space3 → ℝ}
    (hA : Multiplies A a) (hB : Multiplies B b) :
    Multiplies (A * B) (fun p => a p * b p) := by
  intro v
  change ⇑(A (B v)) =ᵐ[volume] _
  filter_upwards [hA (B v), hB v] with p ha hb
  rw [ha, hb, smul_smul, Complex.ofReal_mul]

private theorem multiplies_adjoint {A : PhysicalMap} {a : Space3 → ℝ}
    (hA : Multiplies A a) : A.adjoint = A := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [adjoint_inner_right, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  congr 1
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA u, hA v] with p hu hv
  have ha : (starRingEnd ℂ) (a p : ℂ) = (a p : ℂ) := Complex.conj_ofReal _
  rw [hu, hv, inner_smul_left, inner_smul_right, ha]

private theorem multiplies_norm {A : PhysicalMap} {a : Space3 → ℝ} {C : ℝ}
    (hA : Multiplies A a) (hC : 0 ≤ C) (hB : ∀ p, ‖a p‖ ≤ C) :
    ‖A‖ ≤ C := by
  refine opNorm_le_bound A hC fun v => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := v)
  filter_upwards [hA v] with p hp
  rw [hp, norm_smul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _)

private theorem multiplies_one {A : PhysicalMap} (hA : Multiplies A (fun _ => 1)) : A = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  change ⇑(A v) =ᵐ[volume] ⇑v
  simpa only [Complex.ofReal_one, one_smul] using hA v

private def jointCapSymbol (h D : ℝ) (p : Space3) : ℝ := min D (1 + h * ‖p‖)

private theorem jointCapSymbol_bounds {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) (p : Space3) :
    1 ≤ jointCapSymbol h D p ∧ jointCapSymbol h D p ≤ D :=
  ⟨le_min hD (le_add_of_nonneg_right (by positivity)), min_le_left ..⟩

private theorem jointCapSymbol_measurable (h D : ℝ) : Measurable (jointCapSymbol h D) :=
  (continuous_const.min (continuous_const.add (continuous_const.mul continuous_norm))).measurable

private theorem jointCapSymbol_norm {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) (p : Space3) :
    ‖jointCapSymbol h D p‖ ≤ D := by
  obtain ⟨hlo, hhi⟩ := jointCapSymbol_bounds hh hD p
  exact (Real.norm_of_nonneg (zero_le_one.trans hlo)).trans_le hhi

/-- The actual one-particle cap of `h * ‖p‖ + 1`, including the number price. -/
def oneDateJointEnergyCap {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) : PhysicalMap :=
  (scalarMultiplier (jointCapSymbol_measurable h D) (jointCapSymbol_norm hh hD)).restrictScalars ℝ

theorem oneDateJointEnergyCap_ae {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) (v : RealFrameAmbient) :
    ⇑(oneDateJointEnergyCap hh hD v) =ᵐ[volume] fun p => ((min D (1 + h * ‖p‖) : ℝ) : ℂ) • v p := by
  exact scalarMultiplier_ae (jointCapSymbol_measurable h D) (jointCapSymbol_norm hh hD) v

private def baseCapSymbol (D : ℝ) (p : Space3) := min D (1 + ‖p‖)

private theorem baseCap_pos {D : ℝ} (hD : 1 ≤ D) (p : Space3) : 1 ≤ baseCapSymbol D p :=
  le_min hD (le_add_of_nonneg_right (norm_nonneg _))

private theorem baseCapSymbol_pow (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (p : Space3) :
    min (D ^ j) ((1 + ‖p‖) ^ j) = (baseCapSymbol D p) ^ j := by
  rcases le_total D (1 + ‖p‖) with hp | hp
  · rw [baseCapSymbol, min_eq_left hp,
      min_eq_left (pow_le_pow_left₀ (zero_le_one.trans hD) hp _)]
  · rw [baseCapSymbol, min_eq_right hp,
      min_eq_right (pow_le_pow_left₀ (by positivity) hp _)]

private def powerCap (j : ℕ) {D : ℝ} (hD : 1 ≤ D) : PhysicalMap :=
  (oneDateAmbientPhysicalCap j (show 1 ≤ D ^ j from one_le_pow₀ hD)).restrictScalars ℝ

private theorem powerCap_ae (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Multiplies (powerCap j hD) (fun p => (baseCapSymbol D p) ^ j) := by
  intro v
  change ⇑(oneDateAmbientPhysicalCap j (one_le_pow₀ hD (n := j)) v) =ᵐ[volume] _
  simpa only [baseCapSymbol_pow j hD] using oneDateAmbientPhysicalCap_ae j (one_le_pow₀ hD (n := j)) v

private theorem inversePowerSymbol_measurable (j : ℕ) (D : ℝ) :
    Measurable (fun p => ((baseCapSymbol D p) ^ j)⁻¹) :=
  ((continuous_const.min (continuous_const.add continuous_norm)).pow j).measurable.inv

private theorem inversePowerSymbol_norm (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (p : Space3) :
    ‖((baseCapSymbol D p)^j)⁻¹‖ ≤ 1 := by
  have h : 1 ≤ (baseCapSymbol D p)^j := one_le_pow₀ (baseCap_pos hD p)
  rw [norm_inv, Real.norm_of_nonneg (zero_le_one.trans h)]
  exact inv_le_one_of_one_le₀ h

private def inversePowerCap (j : ℕ) {D : ℝ} (hD : 1 ≤ D) : PhysicalMap :=
  (scalarMultiplier (inversePowerSymbol_measurable j D) (inversePowerSymbol_norm j hD)).restrictScalars ℝ

private theorem inversePowerCap_ae (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Multiplies (inversePowerCap j hD) (fun p => ((baseCapSymbol D p) ^ j)⁻¹) := by
  intro v
  exact scalarMultiplier_ae (inversePowerSymbol_measurable j D) (inversePowerSymbol_norm j hD) v

private theorem jointCap_ratio {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) (p : Space3) :
    jointCapSymbol h D p ≤ max 1 h * baseCapSymbol D p := by
  let k := max (1 : ℝ) h
  have hk : 1 ≤ k := le_max_left _ _
  have h₀ : 0 ≤ 1 + ‖p‖ := by positivity
  have h₁ : 1 + h * ‖p‖ ≤ k * (1 + ‖p‖) := by
    rw [mul_add, mul_one]
    exact add_le_add hk (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rcases le_total D (1 + ‖p‖) with hp | hp
  · rw [baseCapSymbol, min_eq_left hp]
    exact (jointCapSymbol_bounds hh hD p).2.trans (le_mul_of_one_le_left (zero_le_one.trans hD) hk)
  · rw [baseCapSymbol, min_eq_right hp]
    exact (min_le_right ..).trans h₁

private theorem powerCap_ratios {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) (j : ℕ) :
    let H := oneDateJointEnergyCap hh hD
    let P := powerCap j hD
    let W := powerCap (j+1) hD
    let R := inversePowerCap (j+1) hD
    R * W = 1 ∧ W * R = 1 ∧ ‖R‖ ≤ 1 ∧ ‖R * P‖ ≤ 1 ∧
      ‖H * R‖ ≤ max 1 h ∧ ‖P * H * R‖ ≤ max 1 h := by
  intro H P W R
  have hH : Multiplies H (jointCapSymbol h D) := oneDateJointEnergyCap_ae hh hD
  have hP : Multiplies P (fun p => (baseCapSymbol D p)^j) := powerCap_ae j hD
  have hW : Multiplies W (fun p => (baseCapSymbol D p)^(j+1)) := powerCap_ae (j+1) hD
  have hR : Multiplies R (fun p => ((baseCapSymbol D p)^(j+1))⁻¹) := inversePowerCap_ae (j+1) hD
  have hp (p : Space3) (n : ℕ) : 1 ≤ (baseCapSymbol D p)^n := one_le_pow₀ (baseCap_pos hD p)
  have hpos (p : Space3) (n : ℕ) : 0 < (baseCapSymbol D p)^n := zero_lt_one.trans_le (hp p n)
  have hk : 0 ≤ max 1 h := zero_le_one.trans (le_max_left _ _)
  have hEnergy (p : Space3) : 0 ≤ jointCapSymbol h D p := zero_le_one.trans (jointCapSymbol_bounds hh hD p).1
  refine ⟨multiplies_one ?_, multiplies_one ?_,
    multiplies_norm hR zero_le_one ?_, multiplies_norm (multiplies_mul hR hP) zero_le_one ?_,
    multiplies_norm (multiplies_mul hH hR) hk ?_,
    multiplies_norm (multiplies_mul (multiplies_mul hP hH) hR) hk ?_⟩
  · simpa only [inv_mul_cancel₀ (hpos _ _).ne'] using multiplies_mul hR hW
  · simpa only [mul_inv_cancel₀ (hpos _ _).ne'] using multiplies_mul hW hR
  · intro p
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos p _).le)]
    exact inv_le_one_of_one_le₀ (hp p _)
  · intro p
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hpos p _).le) (hpos p _).le),
      mul_comm, ← div_eq_mul_inv, div_le_iff₀ (hpos p _), one_mul, pow_succ]
    exact le_mul_of_one_le_right (hpos p j).le (baseCap_pos hD p)
  · intro p
    rw [Real.norm_of_nonneg (mul_nonneg (hEnergy p) (inv_nonneg.mpr (hpos p _).le)),
      ← div_eq_mul_inv, div_le_iff₀ (hpos p _), pow_succ]
    exact (jointCap_ratio hh hD p).trans
      (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (zero_le_one.trans (baseCap_pos hD p)) (hp p j)) hk)
  · intro p
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hpos p _).le (hEnergy p))
      (inv_nonneg.mpr (hpos p _).le)), ← div_eq_mul_inv, div_le_iff₀ (hpos p _), pow_succ]
    exact (mul_le_mul_of_nonneg_left (jointCap_ratio hh hD p) (hpos p j).le).trans_eq (by ring)

private theorem powerCap_skew (j : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    (↑ambientSkew : PhysicalMap) * powerCap j hD = powerCap j hD * ↑ambientSkew := by
  apply ContinuousLinearMap.ext
  intro v
  change (-Complex.I) • oneDateAmbientPhysicalCap j (one_le_pow₀ hD (n := j)) v =
    oneDateAmbientPhysicalCap j (one_le_pow₀ hD (n := j)) ((-Complex.I) • v)
  rw [map_smul]

section Chart

variable {ι : Type*} {g : ι → Amp} (P : PhaseChart g)

/-- Extend the phase defect by zero on the orthogonal spectator space. -/
def oneDateAmbientPhaseDefect (M : Phase P.n →L[ℝ] Phase P.n) : PhysicalMap :=
  (chartEmbedding P).comp ((M - 1).comp (chartEmbedding P).adjoint)

/-- The number-preserving and pairing parts of the capped phase-space
energy defect with both physical weights. -/
theorem oneDateJointEnergyCoefficients_chart
    (M : Phase P.n →L[ℝ] Phase P.n) {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D)
    (j : ℕ) {ε : ℝ}
    (hM : let W := oneDatePhasePhysicalCap P (j+1) (one_le_pow₀ hD (n := j+1))
      ‖W.comp ((M - 1).comp W.adjoint)‖ ≤ ε) :
    let H := oneDateJointEnergyCap hh hD
    let B := powerCap j hD
    let J := (↑ambientSkew : PhysicalMap)
    let δ := oneDateAmbientPhaseDefect P M
    let K := (1 + δ).adjoint * H * (1 + δ) - H
    ‖B * oneDatePhaseEven J K * B‖ ≤ max 1 h * (2 * ε + ε^2) ∧
      ‖B * oneDatePhaseOdd J K * B‖ ≤ max 1 h * (2 * ε + ε^2) := by
  intro H B J δ K
  let W := powerCap (j+1) hD
  let R := inversePowerCap (j+1) hD
  have hW : W.adjoint = W := multiplies_adjoint (powerCap_ae (j+1) hD)
  have hB : B.adjoint = B := multiplies_adjoint (powerCap_ae j hD)
  have hH : H.adjoint = H := multiplies_adjoint (oneDateJointEnergyCap_ae hh hD)
  have hw : oneDatePhasePhysicalCap P (j+1) (one_le_pow₀ hD (n := j+1)) =
      W.comp (chartEmbedding P) := rfl
  have hδ : ‖W * δ * W‖ ≤ ε := by
    dsimp only at hM
    rw [hw, adjoint_comp, hW] at hM
    simpa only [δ, oneDateAmbientPhaseDefect, mul_def, comp_assoc] using hM
  obtain ⟨hRW, hWR, hRn, hRB, hHR, hBHR⟩ := powerCap_ratios hh hD j
  exact (oneDateCappedEnergyConjugation_bound J H B W R δ ambientSkew_norms.1
    (powerCap_skew j hD) hH hB hRW hWR hRn hRB hHR hBHR hδ).2

end Chart


end QG.Scalar.Laboratory
