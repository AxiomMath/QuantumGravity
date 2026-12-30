import QG.Scalar.Measurements.Stations.Pulses.StationPulseUniform
import QG.Scalar.Measurements.Stations.Writing.StationAppliedCompression
import QG.Scalar.Measurements.Stations.Writing.StationAppliedWork
import QG.Scalar.Measurements.Stations.Writing.StationAppliedDeviation

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Boson
open scoped Classical InnerProductSpace Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-- One phase for the isolated writer, with bounds on the applied deviation and its bare compression. -/
theorem stationAppliedPulse {K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    ∃ D ≥ (1:ℝ), ∀ {H : Hilbert} {σ ε Δ : ℝ} {h : ℝ → ℝ},
    pulse h σ → StationPulseBounds h σ M → 0 ≤ ε → ε ≤ 1 → σ*|Δ| ≤ M →
    ∀ (F : Unitary H H) (B : ℝ → Op H) (U : ℝ → Unitary H H) (P : Op H)
      (A : Set H.E),
    (∀ w, F (F w) = w) → (∀ t ∈ Icc (-σ) σ, (B t).adjoint = B t ∧ ‖B t‖ ≤ 1) →
    (∀ w, ContinuousOn (fun t => B t w) (Icc (-σ) σ)) →
    (∀ w, U (-σ) w = w) →
    (∀ t ∈ Icc (-σ) σ, ∀ w, HasDerivAt (fun s => U s w)
      ((-Complex.I*(h t:ℂ)) • (U t w + B t (U t w))) t) →
    ‖P‖ ≤ 1 → (∀ u ∈ A, ‖u‖ ≤ 1 ∧ P (F u) = 0) →
    (∀ J : Finset ℝ, (↑J : Set ℝ) ⊆ Icc (-σ) σ →
      ∃ m : ℝ, σ^2 * |m| ≤ K*ε^2 ∧ ∀ v ∈ A, ∃ x y z : H.E,
        σ*‖x‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖z‖ ≤ K*ε^2 ∧
        σ^2*‖y - (m:ℂ) • v‖ ≤ K*ε^3 ∧ (∀ u ∈ A ∪ F '' A, ⟪u,x⟫_ℂ = 0) ∧
        ∀ t ∈ J, StationPulseVariation F (B t) v x y z σ t (K*ε^3)) →
    let W := fun v => ∫ t in -σ..σ, deriv h t • (U t).symm (B t (U t v))
    let X := fun v => W v - Δ • (U σ).symm (P (U σ v))
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ A, ‖U σ v - q • F v‖ ≤ D*ε^3 ∧
      σ*‖X v‖ ≤ D*ε ∧ ∀ u ∈ A, σ*‖⟪u,X v⟫_ℂ‖ ≤ D*ε^2 := by
  obtain ⟨C,hC,hCompression⟩ := stationAppliedCompression hK
  let E : ℝ := 80000*K + 7200*K^2
  let D : ℝ := E + M*C + M*E
  have hE : 1 ≤ E := by
    dsimp only [E]
    nlinarith only [hK, sq_nonneg K]
  have hM₀ := zero_le_one.trans hM
  have hC₀ := zero_le_one.trans hC
  have hE₀ := zero_le_one.trans hE
  have hED : E ≤ D := by
    dsimp only [D]
    linarith only [mul_nonneg hM₀ hC₀, mul_nonneg hM₀ hE₀]
  refine ⟨D, hE.trans hED, ?_⟩
  intro H σ ε Δ h hp hBounds hε hSmall hGap F B U P A hF hB hBCont hInitial hU hP hA hJ W X
  have hUnit (v : H.E) (hv : v ∈ A) : ‖v‖ ≤ 1 := (hA v hv).1
  obtain ⟨R,q,hq,hR,hTests⟩ :=
    stationPulseUniform hp hF B U hInitial hU A (A ∪ F '' A) hUnit
      (zero_le_one.trans hK) hε hSmall hJ
  have hEnd (v : H.E) (hv : v ∈ A) : ‖U σ v - q • F v‖ ≤ E*ε^3 := (hTests v hv).1
  have hCut (t : ℝ) (ht : t ∈ Icc (-σ) σ) (v : H.E) (hv : v ∈ A) :
      ‖(U t).symm (B t (U t v)) - F v‖ ≤ C*ε ∧
      ∀ u ∈ A, ‖⟪U t u,B t (U t v)⟫_ℂ - ⟪u,F v⟫_ℂ‖ ≤ C*ε^2 := by
    have hf : ‖stationPulseTurn h σ t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    refine hCompression F (R t) (U t) (B t) A (stationPulseTurn h σ t)
      (stationPulseLinear h σ t) hF hf (hR t) (hB t ht).1 (hB t ht).2
      hUnit (abs_le.mpr ht) hε hSmall ?_ v hv
    intro w hw
    obtain ⟨x,hSize,hOrth,hStop⟩ := (hTests w hw).2
    refine ⟨x,hSize,fun u hu => ⟨hOrth u (Or.inl hu), hOrth (F u) (Or.inr ⟨u,hu,rfl⟩)⟩,?_⟩
    intro i
    exact hStop i t ht
  have hPulled (v : H.E) : ContinuousOn (fun t => (U t).symm (B t (U t v))) (Icc (-σ) σ) := by
    intro t ht
    have hForward (w : H.E) :
        Tendsto (fun s => U s w) (𝓝[Icc (-σ) σ] t) (𝓝 (U t w)) :=
      (hU t ht w).continuousAt.continuousWithinAt.tendsto
    have hMovingCut : Tendsto (fun s => B s (U s v)) (𝓝[Icc (-σ) σ] t) (𝓝 (B t (U t v))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hMove := tendsto_iff_dist_tendsto_zero.mp (hForward v)
      have hFixed := tendsto_iff_dist_tendsto_zero.mp ((hBCont (U t v) t ht).tendsto)
      have hSum := hMove.add hFixed
      rw [zero_add] at hSum
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hSum
      filter_upwards [eventually_mem_nhdsWithin (a := t) (s := Icc (-σ) σ)] with s hs
      calc
        _ ≤ dist (B s (U s v)) (B s (U t v)) + dist (B s (U t v)) (B t (U t v)) := dist_triangle ..
        _ ≤ _ := by
          apply add_le_add ?_ le_rfl
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact ((B s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hB s hs).2)
    exact unitary_tendsto_apply (tendsto_unitary_symm_apply hForward) hMovingCut
  have hWork : ∀ v ∈ A, ‖W v‖ ≤ (M/σ*C)*ε ∧ ∀ u ∈ A, ‖⟪u,W v⟫_ℂ‖ ≤ (M/σ*C)*ε^2 := by
    simpa only [← mul_assoc] using
      stationAppliedWork hp hBounds hC₀ hε U F B A (fun v _ => hPulled v) hCut
  have hDeviation : ∀ v ∈ A, ‖X v‖ ≤ (M/σ*C)*ε + |Δ| * (E*ε^3) ∧
      ∀ u ∈ A, ‖⟪u,X v⟫_ℂ‖ ≤ (M/σ*C)*ε^2 + |Δ| * (E*ε^3) :=
    stationAppliedDeviation (U σ) F A P W q hUnit hP (fun v hv => (hA v hv).2) hEnd hWork
  have hCancel : σ * (M / σ) = M := by rw [mul_comm, div_mul_cancel₀ _ hp.1.ne']
  have hScale {a r : ℝ} (hr : 0 ≤ r) (hPower : ε^3 ≤ r)
      (ha : a ≤ (M/σ*C)*r + |Δ| * (E*ε^3)) : σ*a ≤ D*r := by
    calc
      _ ≤ σ*((M/σ*C)*r + |Δ| * (E*ε^3)) := mul_le_mul_of_nonneg_left ha hp.1.le
      _ = (σ*(M/σ))*C*r + (σ*|Δ|)*(E*ε^3) := by ring
      _ = M*C*r + (σ*|Δ|)*(E*ε^3) := by rw [hCancel]
      _ ≤ M*C*r + M*(E*r) := add_le_add le_rfl
        (mul_le_mul hGap (mul_le_mul_of_nonneg_left hPower hE₀) (by positivity) hM₀)
      _ ≤ D*r := by
        dsimp only [D]
        nlinarith only [mul_nonneg hE₀ hr]
  have hCube : ε^3 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε hSmall (show 1 ≤ (3:ℕ) by decide)
  have hSquare : ε^3 ≤ ε^2 := pow_le_pow_of_le_one hε hSmall (by decide)
  refine ⟨q,hq,?_⟩
  intro v hv
  exact ⟨(hEnd v hv).trans (mul_le_mul_of_nonneg_right hED (pow_nonneg hε 3)),
    hScale hε hCube (hDeviation v hv).1,
    fun u hu => hScale (sq_nonneg ε) hSquare ((hDeviation v hv).2 u hu)⟩

end QG.Scalar.Measurements.Stations
