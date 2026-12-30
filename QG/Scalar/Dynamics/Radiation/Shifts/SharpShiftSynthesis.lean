import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShift
import QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis
import QG.Scalar.Fields.Probes.Moments.ResponseSpinShell

/-! Maximal shifted graph synthesis with square-summable row prices. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

open private response_graph_finset_sum from QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis

variable {H : Hilbert} {ι : Type*} {X : Type} [MeasurableSpace X]

private theorem shifted_symbol_measurable (s p : ℝ) :
    Measurable (fun e : ℝ => powerSymbol p (s + e)) :=
  (powerMeas p).comp (by fun_prop)

theorem response_shifted_energy_projection (E : Spectrum H) {s p : ℝ} {D : Set ℝ}
    (hD : MeasurableSet D) {v y : H.E}
    (hy : Graph ((impulseShiftedEnergy E s).power p) v y) :
    Graph ((impulseShiftedEnergy E s).power p) (E.P D v) (E.P D y) :=
  (impulseShiftedEnergy_graph E s p _ _).mpr
    (projectionGraph hD (shifted_symbol_measurable s p)
      ((impulseShiftedEnergy_graph E s p _ _).mp hy))

theorem response_shifted_spin_projection (S : Sectors H) (A : SpinShellObservable X)
    {hbar s p : ℝ} {D : Set X} (hD : MeasurableSet D) {v y : H.E}
    (hy : Graph ((impulseShiftedEnergy (S.fock hbar).energy s).power p) v y) :
    Graph ((impulseShiftedEnergy (S.fock hbar).energy s).power p)
      ((A.spectral S).P D v) ((A.spectral S).P D y) :=
  (impulseShiftedEnergy_graph (S.fock hbar).energy s p _ _).mpr
    (A.energy_graph S (shifted_symbol_measurable s p) hD
      ((impulseShiftedEnergy_graph (S.fock hbar).energy s p _ _).mp hy))

private theorem shifted_norm_le {E : Spectrum H} (hE : E.nonnegative)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) {v y : H.E}
    (hy : Graph ((impulseShiftedEnergy E s).power p) v y) : ‖v‖ ≤ ‖y‖ :=
  powerExpansive (impulseShiftedEnergy_nonnegative hE hs) hp hy

private theorem shifted_projection_squares (σ : Spectral H X) (D : ι → Set X)
    (hD : ∀ i, MeasurableSet (D i)) (I : Finset ι) {N : ℝ}
    (hOverlap : ∀ x, ∑ i ∈ I, ‖ind (D i) x‖^2 ≤ N) (u : H.E) :
    ∑ i ∈ I, ‖σ.P (D i) u‖^2 ≤ N * ‖u‖^2 := by
  let := σ.finite u
  let f (i : ι) : X → ℝ := (D i).indicator (fun _ => 1)
  have hInt (i : ι) : Integrable (f i) (σ.law u) :=
    (integrable_const (1 : ℝ)).indicator (hD i)
  have hEq (i : ι) : ‖σ.P (D i) u‖^2 = ∫ x, f i x ∂σ.law u := by
    rw [← σ.mass u _ (hD i), integral_indicator_const _ (hD i), smul_eq_mul, mul_one]
  simp_rw [hEq]
  rw [← integral_finsetSum I (fun i _ => hInt i)]
  have hConst : (∫ _ : X, N ∂σ.law u) = N * ‖u‖^2 := by
    rw [integral_const, smul_eq_mul, lawMass]
    exact mul_comm _ _
  rw [← hConst]
  apply integral_mono (integrable_finsetSum I (fun i _ => hInt i)) (integrable_const N)
  intro x
  convert hOverlap x using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x ∈ D i <;> simp [f, ind, hx]

private theorem shifted_projected_sum_norm (σ : Spectral H X) (D : ι → Set X)
    (hD : ∀ i, MeasurableSet (D i)) {N : ℝ} (hN : 0 ≤ N) (I : Finset ι)
    (hOverlap : ∀ x, ∑ i ∈ I, ‖ind (D i) x‖^2 ≤ N)
    (w : ι → H.E) (hw : ∀ i, σ.P (D i) (w i) = w i) :
    ‖∑ i ∈ I, w i‖ ≤ Real.sqrt N * Real.sqrt (∑ i ∈ I, ‖w i‖^2) := by
  have hPair (u : H.E) :
      ‖⟪u, ∑ i ∈ I, w i⟫_ℂ‖ ≤ (Real.sqrt N * Real.sqrt (∑ i ∈ I, ‖w i‖^2)) * ‖u‖ := by
    rw [inner_sum]
    calc
      _ ≤ ∑ i ∈ I, ‖⟪u, w i⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I, ‖σ.P (D i) u‖ * ‖w i‖ := by
        apply Finset.sum_le_sum
        intro i _
        have he : ⟪u, w i⟫_ℂ = ⟪σ.P (D i) u, w i⟫_ℂ := by
          calc
            ⟪u, w i⟫_ℂ = ⟪u, σ.P (D i) (w i)⟫_ℂ := by rw [hw i]
            _ = ⟪σ.P (D i) u, w i⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, (σ.symm (D i) (hD i)).adjoint_eq]
        rw [he]
        exact norm_inner_le_norm _ _
      _ ≤ Real.sqrt (∑ i ∈ I, ‖σ.P (D i) u‖^2) * Real.sqrt (∑ i ∈ I, ‖w i‖^2) := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using
          Real.sum_sqrt_mul_sqrt_le I (fun i => sq_nonneg ‖σ.P (D i) u‖)
            (fun i => sq_nonneg ‖w i‖)
      _ ≤ _ := by
        have h := Real.sqrt_le_sqrt (shifted_projection_squares σ D hD I hOverlap u)
        rw [Real.sqrt_mul hN, Real.sqrt_sq (norm_nonneg _)] at h
        exact (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq (by ring)
  let z := ∑ i ∈ I, w i
  have h := hPair z
  change ‖⟪z, z⟫_ℂ‖ ≤ _ at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
  change ‖z‖ ≤ _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
      (by nlinarith only [h])

/-- A common projection resolution with bounded overlap assembles the entire
shifted graph. The projections must commute with the shifted multiplier. -/
theorem response_shifted_series {E : Spectrum H} (hE : E.nonnegative)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (σ : Spectral H X) (D : ι → Set X)
    (hD : ∀ i, MeasurableSet (D i)) {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ (I : Finset ι) x, ∑ i ∈ I, ‖ind (D i) x‖^2 ≤ N)
    (hComm : ∀ i (v y : H.E), Graph ((impulseShiftedEnergy E s).power p) v y →
      Graph ((impulseShiftedEnergy E s).power p) (σ.P (D i) v) (σ.P (D i) y))
    (v y : ι → H.E) (hv : ∀ i, σ.P (D i) (v i) = v i)
    (hy : ∀ i, Graph ((impulseShiftedEnergy E s).power p) (v i) (y i))
    (q : ι → ℝ) (hq : ∀ i, ‖y i‖ ≤ q i) (hSquare : Summable fun i => (q i)^2) :
    Summable v ∧ Summable y ∧ Graph ((impulseShiftedEnergy E s).power p) (∑' i, v i) (∑' i, y i) ∧
      ‖∑' i, y i‖ ≤ Real.sqrt N * Real.sqrt (∑' i, (q i)^2) := by
  have hFinite (w : ι → H.E) (hw : ∀ i, σ.P (D i) (w i) = w i)
      (hwN : ∀ i, ‖w i‖ ≤ q i) (I : Finset ι) :
      ‖∑ i ∈ I, w i‖ ≤ Real.sqrt N * Real.sqrt (∑ i ∈ I, (q i)^2) := by
    refine (shifted_projected_sum_norm σ D hD hN I (hOverlap I) w hw).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hwN i) _)
  have hSum (w : ι → H.E) (hw : ∀ i, σ.P (D i) (w i) = w i)
      (hwN : ∀ i, ‖w i‖ ≤ q i) :
      Summable w ∧ ‖∑' i, w i‖ ≤ Real.sqrt N * Real.sqrt (∑' i, (q i)^2) := by
    have hN' : 0 < N + 1 := by positivity
    have hwSum : Summable w := by
      apply summable_iff_vanishing_norm.mpr
      intro ε hε
      obtain ⟨I, hI⟩ := summable_iff_vanishing_norm.mp hSquare (ε^2 / (N+1))
        (div_pos (sq_pos_of_pos hε) hN')
      refine ⟨I, fun J hJ => (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
      have htail := hI J hJ
      have hsum : 0 ≤ ∑ i ∈ J, (q i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.norm_of_nonneg hsum] at htail
      calc
        _ ≤ (Real.sqrt N * Real.sqrt (∑ i ∈ J, (q i)^2))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hFinite w hw hwN J) _
        _ = N * (∑ i ∈ J, (q i)^2) := by rw [mul_pow, Real.sq_sqrt hN, Real.sq_sqrt hsum]
        _ < ε^2 := by linarith only [(lt_div_iff₀ hN').mp htail, hsum]
    refine ⟨hwSum, le_of_tendsto' hwSum.hasSum.norm fun I => (hFinite w hw hwN I).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hSquare.sum_le_tsum I fun _ _ => sq_nonneg _)) (Real.sqrt_nonneg _)
  have hyP (i : ι) : σ.P (D i) (y i) = y i := by
    have h := hComm i _ _ (hy i)
    rw [hv i] at h
    exact graphUnique h (hy i)
  obtain ⟨hV, _⟩ := hSum v hv fun i => (shifted_norm_le hE hs hp (hy i)).trans (hq i)
  obtain ⟨hY, hYN⟩ := hSum y hyP hq
  exact ⟨hV, hY, graphLimit (multClosed _ (powerMeas p)) hV.hasSum hY.hasSum
    (Eventually.of_forall fun I => response_graph_finset_sum I fun i _ => hy i), hYN⟩

/-- Synthesis on ordinary-energy enclosures before any lowering. -/
theorem response_shifted_energy_series {E : Spectrum H} (hE : E.nonnegative)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (D : ι → Set ℝ)
    (hD : ∀ i, MeasurableSet (D i)) {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ (I : Finset ι) e, ∑ i ∈ I, ‖ind (D i) e‖^2 ≤ N)
    (v y : ι → H.E) (hv : ∀ i, E.P (D i) (v i) = v i)
    (hy : ∀ i, Graph ((impulseShiftedEnergy E s).power p) (v i) (y i))
    (q : ι → ℝ) (hq : ∀ i, ‖y i‖ ≤ q i) (hSquare : Summable fun i => (q i)^2) :
    Summable v ∧ Summable y ∧ Graph ((impulseShiftedEnergy E s).power p) (∑' i, v i) (∑' i, y i) ∧
      ‖∑' i, y i‖ ≤ Real.sqrt N * Real.sqrt (∑' i, (q i)^2) :=
  response_shifted_series hE hs hp E D hD hN hOverlap
    (fun i _ _ => response_shifted_energy_projection E (hD i)) v y hv hy q hq hSquare

/-- Synthesis on enclosures of a spin-resolved spectral readout. -/
theorem response_shifted_spin_series (S : Sectors H) (A : SpinShellObservable X) {hbar : ℝ}
    (hE : (S.fock hbar).energy.nonnegative) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i)) {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ (I : Finset ι) x, ∑ i ∈ I, ‖ind (D i) x‖^2 ≤ N)
    (v y : ι → H.E) (hv : ∀ i, (A.spectral S).P (D i) (v i) = v i)
    (hy : ∀ i, Graph ((impulseShiftedEnergy (S.fock hbar).energy s).power p) (v i) (y i))
    (q : ι → ℝ) (hq : ∀ i, ‖y i‖ ≤ q i) (hSquare : Summable fun i => (q i)^2) :
    Summable v ∧ Summable y ∧
      Graph ((impulseShiftedEnergy (S.fock hbar).energy s).power p) (∑' i, v i) (∑' i, y i) ∧
      ‖∑' i, y i‖ ≤ Real.sqrt N * Real.sqrt (∑' i, (q i)^2) :=
  response_shifted_series hE hs hp (A.spectral S) D hD hN hOverlap
    (fun i _ _ => response_shifted_spin_projection S A (hD i)) v y hv hy q hq hSquare

/-- First synthesize the ordinary-energy enclosures, then take the carrying
spin projection of the aggregate. The same overlap bound controls the
projected graph before lowering. -/
theorem response_shifted_energy_series_projected (S : Sectors H) {hbar : ℝ}
    (hE : (S.fock hbar).energy.nonnegative) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    (D : ι → Set ℝ) (hD : ∀ i, MeasurableSet (D i)) {N : ℝ} (hN : 0 ≤ N)
    (hOverlap : ∀ (I : Finset ι) e, ∑ i ∈ I, ‖ind (D i) e‖^2 ≤ N)
    (v y : ι → H.E) (hv : ∀ i, (S.fock hbar).energy.P (D i) (v i) = v i)
    (hy : ∀ i, Graph ((impulseShiftedEnergy (S.fock hbar).energy s).power p) (v i) (y i))
    (q : ι → ℝ) (hq : ∀ i, ‖y i‖ ≤ q i) (hSquare : Summable fun i => (q i)^2)
    (A : SpinShellObservable X) {U : Set X} (hU : MeasurableSet U) :
    let P := (A.spectral S).P U
    Summable v ∧ Summable y ∧
      Graph ((impulseShiftedEnergy (S.fock hbar).energy s).power p)
        (P (∑' i, v i)) (P (∑' i, y i)) ∧
      ‖P (∑' i, y i)‖ ≤ Real.sqrt N * Real.sqrt (∑' i, (q i)^2) := by
  intro P
  obtain ⟨hV, hY, hGraph, hNorm⟩ :=
    response_shifted_energy_series hE hs hp D hD hN hOverlap v y hv hy q hq hSquare
  exact ⟨hV, hY, response_shifted_spin_projection S A hU hGraph,
    (A.contract S hU _).trans hNorm⟩

end QG.Scalar.Dynamics.Radiation
