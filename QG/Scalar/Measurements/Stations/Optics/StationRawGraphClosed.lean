import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionWeight
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Geometry.Normalization.Difference

/-! Extend the held energy estimate through the closed Fourier multiplier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Topology ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1200000

def stationRawGraphWeight (c : Constants) (l : ℕ) (p : Space3) : ℝ :=
  bracket p ^ l * Real.sqrt (c.hbar * ‖p‖)

theorem stationRawGraph_weight (c : Constants) (l : ℕ) (f : Amp) :
    weightedAmp f (stationRawGraphWeight c l) = xWeight l (toEnergy c f) := by
  funext p
  exact mul_smul (bracket p ^ l) (Real.sqrt (c.hbar * ‖p‖)) (f p)

private def stationRawGraph_cut (n : ℕ) : Set Space3 := Metric.closedBall 0 n

private theorem stationRawGraph_cut_tendsto {f : Amp} (hf : Amplitude f) :
    Tendsto (fun n => ampLp ((stationRawGraph_cut n).indicator f)) atTop (𝓝 (ampLp f)) := by
  let e (n : ℕ) : Amp := (stationRawGraph_cut n).indicator f - f
  let energy (u : Amp) (p : Space3) : ℂ := ∑ j, conj (u p j) * u p j
  have hCut (n : ℕ) : Amplitude ((stationRawGraph_cut n).indicator f) :=
    amplitude_indicator hf measurableSet_closedBall
  have hError (n : ℕ) : Amplitude (e n) := amplitude_sub (hCut n) hf
  have hIntegral : Tendsto (fun n => ∫ p, energy (e n) p) atTop (𝓝 (0 : ℂ)) := by
    have hBound : ∀ᶠ n : ℕ in atTop, ∀ᵐ p : Space3 ∂volume,
        ‖energy (e n) p‖ ≤ ‖energy f p‖ :=
      Eventually.of_forall fun n => Eventually.of_forall fun p => by
        by_cases hp : p ∈ stationRawGraph_cut n <;> simp [energy,e,hp]
    have hPoint : ∀ᵐ p : Space3 ∂volume,
        Tendsto (fun n => energy (e n) p) atTop (𝓝 (0 : ℂ)) := by
      refine ae_of_all _ fun p => ?_
      obtain ⟨N,hN⟩ := exists_nat_ge ‖p‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hp : p ∈ stationRawGraph_cut n := by
        simpa only [stationRawGraph_cut,Metric.mem_closedBall,dist_zero_right] using
          hN.trans (by exact_mod_cast hn : (N:ℝ) ≤ n)
      simp [energy,e,hp]
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun n p => energy (e n) p) (f := fun _ => 0) (fun p => ‖energy f p‖)
      (Eventually.of_forall fun n => (amplitude_integrable (hError n) (hError n)).aestronglyMeasurable)
      hBound (amplitude_integrable hf hf).norm hPoint
  have hNorm : Tendsto (fun n => normAmp (e n)) atTop (𝓝 0) := by
    have hRe := Complex.continuous_re.continuousAt.tendsto.comp hIntegral
    have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hRe
    simpa [Function.comp_def,normAmp,pairAmp,energy] using hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine hNorm.congr fun n => ?_
  change normAmp (e n) = ‖ampLp ((stationRawGraph_cut n).indicator f) - ampLp f‖
  rw [← ampLp_sub (hCut n) hf,ampLp_norm (hError n)]

private theorem stationRawGraph_cut_weight (w : Space3 → ℝ) (f : Amp) (n : ℕ) :
    weightedAmp ((stationRawGraph_cut n).indicator f) w =
      (stationRawGraph_cut n).indicator (weightedAmp f w) := by
  funext p
  by_cases hp : p ∈ stationRawGraph_cut n <;> simp [weightedAmp,hp]

private theorem stationRawGraph_cut_smooth (c : Constants) {f : Amp} (hf : Amplitude f) (n : ℕ) :
    SmoothEnergy (toEnergy c ((stationRawGraph_cut n).indicator f)) := by
  intro m
  let w := stationRawGraphWeight c m
  let wₙ := (stationRawGraph_cut n).indicator w
  have hw : Measurable w := by unfold w stationRawGraphWeight bracket; fun_prop
  have hwₙ := hw.indicator (show MeasurableSet (stationRawGraph_cut n) from measurableSet_closedBall)
  have hx : X 0 f := by
    have he : xWeight 0 f = f := by
      funext p
      simp only [xWeight,weightedAmp,pow_zero,one_smul]
    simpa only [X,he] using hf
  let B := Real.sqrt (1+(n:ℝ)^2)^m * Real.sqrt (c.hbar*n)
  have hB (p : Space3) : |wₙ p| ≤ B * bracket p^0 := by
    rw [pow_zero,mul_one]
    by_cases hp : p ∈ stationRawGraph_cut n
    · have hp' : ‖p‖ ≤ (n:ℝ) := by
        simpa only [stationRawGraph_cut,Metric.mem_closedBall,dist_zero_right] using hp
      rw [show wₙ p = w p from indicator_of_mem hp _, abs_of_nonneg (by
        unfold w stationRawGraphWeight bracket
        positivity)]
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp' c.quantum.le))
        (Real.sqrt_nonneg _) (by positivity)
      change Real.sqrt (1+‖p‖^2)^m ≤ Real.sqrt (1+(n:ℝ)^2)^m
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hp' 2) 1)) _
    · rw [show wₙ p = 0 from indicator_of_notMem hp _,abs_zero]
      positivity
  change Amplitude (xWeight m (toEnergy c ((stationRawGraph_cut n).indicator f)))
  rw [← stationRawGraph_weight,stationRawGraph_cut_weight]
  have he : (stationRawGraph_cut n).indicator (weightedAmp f w) = weightedAmp f wₙ := by
    funext p
    by_cases hp : p ∈ stationRawGraph_cut n <;> simp [wₙ,weightedAmp,hp]
  rw [he]
  exact (weighted_amplitude_of_X hx hwₙ hB).1

/-- A smooth-data bound for the energy multiplier of a bounded amplitude
map extends to the full weighted domain. -/
theorem stationRawGraph_extend (c : Constants) (l : ℕ) {A : Amp → Amp} (hA : BoundedReal A)
    {K : ℝ} (hK : 0 < K)
    (hMap : ∀ f, Amplitude f → SmoothEnergy (toEnergy c f) →
      X l (toEnergy c (A f)) ∧ xNorm l (toEnergy c (A f)) ≤ K*xNorm l (toEnergy c f))
    {f : Amp} (hf : Amplitude f) (hW : X l (toEnergy c f)) :
    X l (toEnergy c (A f)) ∧ xNorm l (toEnergy c (A f)) ≤ K*xNorm l (toEnergy c f) := by
  let w := stationRawGraphWeight c l
  let u (n : ℕ) := (stationRawGraph_cut n).indicator f
  have hu (n : ℕ) : Amplitude (u n) := amplitude_indicator hf measurableSet_closedBall
  have hSmooth (n : ℕ) : SmoothEnergy (toEnergy c (u n)) := stationRawGraph_cut_smooth c hf n
  have hF : Amplitude (weightedAmp f w) := by rw [stationRawGraph_weight]; exact hW
  have hU (n : ℕ) : Amplitude (weightedAmp (u n) w) := by
    rw [stationRawGraph_cut_weight]
    exact amplitude_indicator hF measurableSet_closedBall
  have hLimit : Tendsto (fun n => ampLp (weightedAmp (u n) w)) atTop (𝓝 (ampLp (weightedAmp f w))) := by
    simpa only [u,stationRawGraph_cut_weight] using stationRawGraph_cut_tendsto hF
  have hOut (n : ℕ) : Amplitude (weightedAmp (A (u n)) w) := by
    rw [stationRawGraph_weight]
    exact (hMap _ (hu n) (hSmooth n)).1
  have hOutLimit : Tendsto (fun n => ampLp (A (u n))) atTop (𝓝 (ampLp (A f))) := by
    have h := boundedReal_limit hA ⟨hf,Eventually.of_forall hu,(ampLp_tendsto hu hf).mp
      (stationRawGraph_cut_tendsto hf)⟩
    exact (ampLp_tendsto (fun n => mapValid hA (hu n)) h.1).mpr h.2.2
  have hSub (v z : Amp) : toEnergy c (v-z) = toEnergy c v - toEnergy c z := by
    funext p
    exact smul_sub _ _ _
  have hwSub (v z : Amp) : weightedAmp (v-z) w = weightedAmp v w - weightedAmp z w := by
    funext p
    exact smul_sub _ _ _
  have hDist (j n : ℕ) :
      dist (ampLp (weightedAmp (A (u j)) w)) (ampLp (weightedAmp (A (u n)) w)) ≤
        K*dist (ampLp (weightedAmp (u j) w)) (ampLp (weightedAmp (u n) w)) := by
    have hDiff : SmoothEnergy (toEnergy c (u j-u n)) := by
      rw [hSub]
      exact fun m => x_sub (hSmooth j m) (hSmooth n m)
    have h := (hMap _ (amplitude_sub (hu j) (hu n)) hDiff).2
    change normAmp (xWeight l (toEnergy c (A (u j-u n)))) ≤ K*normAmp (xWeight l (toEnergy c (u j-u n))) at h
    rw [← stationRawGraph_weight,← stationRawGraph_weight] at h
    have he : weightedAmp (A (u j-u n)) w =ᵐ[volume] weightedAmp (A (u j)-A (u n)) w := by
      filter_upwards [mapSub hA (hu j) (hu n)] with p hp
      simp only [weightedAmp,hp]
    rw [norm_congr he,hwSub,hwSub] at h
    simpa only [dist_eq_norm, ← ampLp_sub (hOut j) (hOut n), ← ampLp_sub (hU j) (hU n),
      ampLp_norm (amplitude_sub (hOut j) (hOut n)), ampLp_norm (amplitude_sub (hU j) (hU n))] using h
  obtain ⟨v,hv⟩ := faceLimit_of_dist hLimit hK hDist
  obtain ⟨hAf,hRep⟩ := faceWeight_closed w (fun n => mapValid hA (hu n)) (mapValid hA hf) hOut hOutLimit hv
  have hNormOut : Tendsto (fun n => normAmp (weightedAmp (A (u n)) w)) atTop
      (𝓝 (normAmp (weightedAmp (A f) w))) := by
    rw [← ampLp_norm hAf,hRep]
    simpa only [ampLp_norm (hOut _)] using hv.norm
  have hNormIn : Tendsto (fun n => normAmp (weightedAmp (u n) w)) atTop
      (𝓝 (normAmp (weightedAmp f w))) := by
    simpa only [ampLp_norm (hU _),ampLp_norm hF] using hLimit.norm
  have hBound := le_of_tendsto_of_tendsto' hNormOut (hNormIn.const_mul K)
    (fun n => by simpa only [w,stationRawGraph_weight,xNorm] using (hMap _ (hu n) (hSmooth n)).2)
  unfold X xNorm
  simpa only [w,stationRawGraph_weight] using And.intro hAf hBound

end QG.Scalar.Measurements.Stations
