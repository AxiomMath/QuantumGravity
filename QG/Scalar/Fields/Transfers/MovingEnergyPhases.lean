import QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial
import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Boson.Cylinder

/-! Weighted control of the oscillatory spectral multipliers in the moving frame. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {H : Hilbert}

private def displacedPhaseLabel (w : Space3 → ℝ) (ε t : ℝ) (f : Amp) : Amp :=
  ε⁻¹ • (sharpMomentumPhase w (t * ε^2) f - f)

private theorem displacedPhaseLabel_weight {w : Space3 → ℝ} (hw : Measurable w)
    {ε t : ℝ} (hε : 0 < ε) {f : Amp} {q : Space3 → ℝ} (hf : Amplitude (weightAmp q f))
    (hg : Amplitude (weightAmp w (weightAmp q f))) :
    Amplitude (weightAmp q (displacedPhaseLabel w ε t f)) ∧
      normAmp (weightAmp q (displacedPhaseLabel w ε t f)) ≤
        (ε * |t|) * normAmp (weightAmp w (weightAmp q f)) := by
  let g := weightAmp q f
  let d := weightAmp w g
  have he : weightAmp q (displacedPhaseLabel w ε t f) =
      ε⁻¹ • (sharpMomentumPhase w (t*ε^2) g - g) := by
    funext k i
    simp only [weightAmp, displacedPhaseLabel, sharpMomentumPhase, g, Pi.smul_apply,
      Pi.sub_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [he]
  have hab : Amplitude (ε⁻¹ • (sharpMomentumPhase w (t*ε^2) g - g)) :=
    line_valid (amplitude_sub (sharpMomentumPhase_valid hw _ hf) hf) _
  have hd : Amplitude ((ε * |t|) • d) := line_valid hg _
  refine ⟨hab, (normAmp_le_of_component_le hab hd (fun k i => ?_)).trans_eq ?_⟩
  · change ‖(ε⁻¹ : ℝ) • (wave (t*ε^2) (w k) * g k i - g k i)‖ ≤
      ‖(ε * |t|) • ((w k : ℂ) * g k i)‖
    rw [← sub_one_mul]
    simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
      abs_abs, Complex.norm_real]
    have hq := Boson.wave_sub_bound (t * ε^2) (w k) 0
    rw [show wave (t * ε^2) 0 = 1 by simp [wave], sub_zero, abs_mul,
      abs_of_nonneg (sq_nonneg ε)] at hq
    calc
      _ ≤ ε⁻¹ * ((|t| * ε^2 * |w k|) * ‖g k i‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (inv_nonneg.mpr hε.le)
      _ = _ := by field_simp
  · rw [normAmp_real_smul _ hg, abs_of_nonneg (mul_nonneg hε.le (abs_nonneg _))]

private theorem displacedPhaseLabel_covariance (S : Sectors H) {A : Spectrum H}
    {w : Space3 → ℝ} (hw : Measurable w)
    (hCov : ∀ t {f : Amp}, Amplitude f → ∀ v,
      A.bounded (wave t) (S.displacement f v) =
        S.displacement (sharpMomentumPhase w t f) (A.bounded (wave t) v))
    (ε t : ℝ) {f : Amp} (hf : Amplitude f) (v : H.E) :
    let D := S.displacement (ε⁻¹ • f)
    D.symm (A.bounded (wave (t * ε^2)) (D v)) =
      ordinaryPhase (-(ε⁻¹ • f)) (sharpMomentumPhase w (t*ε^2) (ε⁻¹ • f)) •
        S.displacement (displacedPhaseLabel w ε t f) (A.bounded (wave (t*ε^2)) v) := by
  dsimp only
  rw [S.displacement_symm (line_valid hf _)]
  rw [hCov _ (line_valid hf _),
    S.displacement_mul (amplitude_neg (line_valid hf _))
      (sharpMomentumPhase_valid hw _ (line_valid hf _))]
  have ha : -(ε⁻¹ • f) + sharpMomentumPhase w (t*ε^2) (ε⁻¹ • f) =
      displacedPhaseLabel w ε t f := by
    funext k i
    simp only [displacedPhaseLabel, sharpMomentumPhase, Pi.smul_apply, Pi.add_apply,
      Pi.neg_apply, Pi.sub_apply, Complex.real_smul]
    ring
  rw [ha]

set_option maxHeartbeats 1800000 in
/-- A diagonal phase covariant with a measurable momentum multiplier
preserves every shifted free-energy graph in the moving coherent frame.
The graph cost uses only weighted amplitudes of that multiplier. -/
theorem moving_coherent_diagonal_phase_graph {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) (A : Spectrum H) {w : Space3 → ℝ} (hw : Measurable w)
    (hCov : ∀ t {g : Amp}, Amplitude g → ∀ v,
      A.bounded (wave t) (S.displacement g v) =
        S.displacement (sharpMomentumPhase w t g) (A.bounded (wave t) v))
    (hGraph : ∀ t {v z : H.E}, Graph ((S.fock h).energy.power m) v z →
      Graph ((S.fock h).energy.power m) (A.bounded (wave t) v) (A.bounded (wave t) z))
    {f : Amp} (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    (hfw : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp w (weightAmp
        (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))) :

    ∃ K > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℝ, ∀ {v z : H.E},
      let E := (S.fock h).energy
      let D := S.displacement (ε⁻¹ • f)
      Graph (E.power m) v z →
        E.graphBound m (D.symm (A.bounded (Recognition.wave (t * ε^2)) (D v)))
          (K^m * (1 + |t|)^(2*m) * ‖z‖) := by
  let ω (k : Space3) := h * ‖k‖
  let W (p : ℕ) (j : Option ℕ) (g : Amp) :=
    weightAmp (fun k => ω k ^ p * (j.elim (fun _ => 1) labelWeight) k) g
  have h0 (g : Amp) : W 0 none g = g := by
    funext k i
    simp [W, weightAmp]
  have h01 (g : Amp) : W 0 (some 1) g = weightAmp (labelWeight 1) g := by
    funext k i
    simp [W, weightAmp]
  have h10 (g : Amp) : W 1 none g = weightAmp ω g := by
    funext k i
    simp [W, weightAmp]
  have h1j (g : Amp) (j : ℕ) : W 1 (some j) g = weightAmp (labelWeight j) (weightAmp ω g) := by
    funext k i
    simp [W, weightAmp, mul_comm (↑(ω k) : ℂ), mul_assoc]
  have h11 (g : Amp) : W 1 (some 1) g = weightAmp ω (weightAmp (labelWeight 1) g) := by
    funext k i
    simp [W, weightAmp, mul_assoc]
  have hI (g : Amp) (j : ℕ) :
      weightAmp (labelWeight j) (Complex.I • weightAmp ω g) = Complex.I • W 1 (some j) g := by
    rw [h1j]
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  let B₀ := normAmp (weightAmp w (W 0 none f))
  let B₁ := normAmp (weightAmp w (W 1 none f))
  let B := ∑ j ∈ Finset.range m, normAmp (weightAmp w (W 1 (some (j+1)) f))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  have hB₁ : 0 ≤ B₁ := Real.sqrt_nonneg _
  obtain ⟨C,hC,hPoly⟩ := moving_displacement_power_polynomial S hh m
  refine ⟨3 + C*B + B₀*B₁, ?_, ?_⟩
  · have h₁ := mul_nonneg hC.le hB
    have h₂ := mul_nonneg hB₀ hB₁
    linarith
  intro ε hε t v z
  dsimp only
  intro hz
  let g := displacedPhaseLabel w ε t f
  have hG (p : ℕ) (j : Option ℕ) :
      Amplitude (W p j g) ∧ normAmp (W p j g) ≤ |t| * normAmp (weightAmp w (W p j f)) := by
    have h := displacedPhaseLabel_weight (t := t) hw hε.1 (hf p j) (hfw p j)
    exact ⟨h.1, h.2.trans (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_of_le_one_left (abs_nonneg _) hε.2)⟩
  have hg : Amplitude g := h0 g ▸ (hG 0 none).1
  have hg₁ := h01 g ▸ (hG 0 (some 1)).1
  have hgω := h10 g ▸ (hG 1 none).1
  have hgω₁ := h11 g ▸ (hG 1 (some 1)).1
  have hN₀ : normAmp g ≤ |t| * B₀ := h0 g ▸ (hG 0 none).2
  have hN₁ : normAmp (weightAmp ω g) ≤ |t| * B₁ := h10 g ▸ (hG 1 none).2
  have hWeighted (j : ℕ) (hj : j < m) :
      Amplitude (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ∧
      normAmp (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ≤ |t| * B := by
    rw [hI]
    have ha := (hG 1 (some (j+1))).1
    refine ⟨amplitude_smul Complex.I ha, ?_⟩
    rw [← ampLp_norm (amplitude_smul Complex.I ha), ampLp_smul _ ha,
      norm_smul, Complex.norm_I, one_mul, ampLp_norm ha]
    have hsum : normAmp (weightAmp w (W 1 (some (j+1)) f)) ≤ B :=
      Finset.single_le_sum (f := fun i => normAmp (weightAmp w (W 1 (some (i+1)) f)))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr hj)
    exact (hG 1 (some (j+1))).2.trans (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
  let a := (pairAmp g (weightAmp ω g)).re
  have ha : |a| ≤ |t|^2 * (B₀*B₁) := by
    calc
      _ ≤ normAmp g * normAmp (weightAmp ω g) := (Complex.abs_re_le_norm _).trans (pair_bound hg hgω)
      _ ≤ (|t| * B₀) * (|t| * B₁) :=
        mul_le_mul hN₀ hN₁ (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  let E := (S.fock h).energy
  let U := A.bounded (wave (t*ε^2))
  have hz' : Graph (E.power m) (U v) (U z) := hGraph _ hz
  obtain ⟨y,hy,hyN⟩ := hPoly hg hg₁ hgω hgω₁ (|t| * B)
    (mul_nonneg (abs_nonneg _) hB) hWeighted hz'
  let K := 3 + C*B + B₀*B₁
  have hK : 3 + C * (|t| * B) + |a| ≤ K * (1 + |t|)^2 := by
    have ht := abs_nonneg t
    have hp₀ : 1 ≤ (1 + |t|)^2 := by nlinarith
    have hp₁ : |t| ≤ (1 + |t|)^2 := by nlinarith
    have hp₂ : |t|^2 ≤ (1 + |t|)^2 := by nlinarith
    dsimp only [K]
    rw [add_mul, add_mul, show C * (|t| * B) = (C*B)*|t| by ring]
    exact add_le_add (add_le_add (by linarith only [hp₀])
      (mul_le_mul_of_nonneg_left hp₁ (mul_nonneg hC.le hB)))
      (ha.trans (by rw [mul_comm (|t|^2)]; exact mul_le_mul_of_nonneg_left hp₂ (by positivity)))
  have hNorm : ‖y‖ ≤ K^m * (1 + |t|)^(2*m) * ‖z‖ := by
    have hU : ‖U z‖ ≤ ‖z‖ := by
      change ‖A.bounded (wave (t*ε^2)) z‖ ≤ _
      exact ((unitaryPhase A (waveBB _) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])).norm_map z).le
    refine hyN.trans ?_
    rw [pow_mul, ← mul_pow]
    have hbase : 0 ≤ 3 + C * (|t| * B) + |a| :=
      add_nonneg (add_nonneg (by norm_num) (mul_nonneg hC.le (mul_nonneg (abs_nonneg _) hB)))
        (abs_nonneg _)
    have hbase' := hbase.trans hK
    exact mul_le_mul (pow_le_pow_left₀ hbase hK _) hU (norm_nonneg _) (pow_nonneg hbase' _)
  let p := ordinaryPhase (-(ε⁻¹ • f)) (sharpMomentumPhase w (t*ε^2) (ε⁻¹ • f))
  have hp : ‖p‖ = 1 := by simp [p, ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  change E.graphBound m ((S.displacement (ε⁻¹ • f)).symm (A.bounded _ (S.displacement (ε⁻¹ • f) v))) _
  rw [displacedPhaseLabel_covariance S hw hCov ε t (h0 f ▸ hf 0 none)]
  refine ⟨p • y, ?_, ?_⟩
  · simpa only [p, g, U] using
      graphMem.mpr ((E.power m).graph.smul_mem p (graphMem.mp hy))
  · simpa only [norm_smul, hp, one_mul] using hNorm

/-- The physical free-energy phases are the diagonal phase with multiplier
`ħ|k|`. This specializes the polynomial graph bound to the free carrier. -/
theorem moving_coherent_energy_phase_graph {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f)) :
    ∃ K > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℝ, ∀ {v z : H.E},
      let E := (S.fock h).energy
      let D := S.displacement (ε⁻¹ • f)
      Graph (E.power m) v z →
        E.graphBound m (D.symm (E.bounded (wave (t * ε^2)) (D v)))
          (K^m * (1 + |t|)^(2*m) * ‖z‖) := by
  let w (k : Space3) := h*‖k‖
  let E := (S.fock h).energy
  have hCov (t : ℝ) {g : Amp} (hg : Amplitude g) (v : H.E) :
      E.bounded (wave t) (S.displacement g v) =
        S.displacement (sharpMomentumPhase w t g) (E.bounded (wave t) v) := by
    rw [waveForward hh]
    change (S.fock h).free (-t*h) (S.displacement g v) =
      S.displacement (sharpMomentumPhase w t g) ((S.fock h).free (-t*h) v)
    rw [S.free_displacement hh _ hg]
    congr 1
    congr 1
    funext k i
    change Complex.exp (-Complex.I * ((-t * h * ‖k‖ : ℝ) : ℂ)) * g k i =
      wave t (w k) * g k i
    unfold wave w
    congr 2
    push_cast
    ring
  have hGraph (t : ℝ) {v z : H.E} (hz : Graph (E.power m) v z) :
      Graph (E.power m) (E.bounded (wave t) v) (E.bounded (wave t) z) :=
    boundedPreserves (powerMeas m) (waveBB t) hz
  refine moving_coherent_diagonal_phase_graph S hh m E (w := w)
    (by unfold w; fun_prop) hCov hGraph hf (fun p j => ?_)
  have he : weightAmp w (weightAmp
      (fun k => (h * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f) =
      weightAmp (fun k => (h * ‖k‖)^(p+1) * (j.elim (fun _ => 1) labelWeight) k) f := by
    funext k i
    simp only [w,weightAmp,Complex.ofReal_mul,pow_succ', Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact hf (p+1) j

/-- An annular mass or number multiplier commutes with the physical
free-energy graph. The statement applies to every measurable weight,
including the actual rounded or tapered weights. -/
theorem sharpAdditiveObservable_phase_preserves_graph {h : ℝ} (S : Sectors H)
    {w : Space3 → ℝ} (hw : Measurable w) (t : ℝ) (p : ℝ) {v z : H.E}
    (hz : Graph ((S.fock h).energy.power p) v z) :
    let U := ((sharpAdditiveObservable w hw).spectral S).bounded (wave t)
    Graph ((S.fock h).energy.power p) (U v) (U z) := by
  let W := sharpAdditiveObservable w hw
  let U := (W.spectral S).bounded (wave t)
  change Graph ((S.fock h).energy.mult (powerSymbol p)) (U v) (U z)
  apply (S.energy_graph (powerMeas p) _ _).mpr
  intro n
  filter_upwards [W.spectral_bounded S (waveBB t) n v, W.spectral_bounded S (waveBB t) n z,
    (S.energy_graph (powerMeas p) v z).mp hz n] with k hv hw' hV
  rw [show S.wave n (U z) k = _ from hw', show S.wave n (U v) k = _ from hv, hV,
    smul_comm]

end QG.Scalar.Fields
