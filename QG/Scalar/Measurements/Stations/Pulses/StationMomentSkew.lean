import QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! First and quadratic coefficients of the constant physical skew Gram. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open private l2_tendsto_ampLp from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open scoped Classical Topology
open scoped InnerProductSpace

private def stationMomentSkewPair (x y : RealFrameAmbient) : ℝ :=
  2 * (⟪x,y⟫_ℂ).im

private theorem stationMomentSkewPair_tendsto {κ : Type} {l : Filter κ}
    {x y : κ → RealFrameAmbient} {a b : RealFrameAmbient}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun t => stationMomentSkewPair (x t) (y t)) l
      (𝓝 (stationMomentSkewPair a b)) :=
  ((Complex.continuous_im.tendsto _).comp (hx.inner (𝕜 := ℂ) hy)).const_mul 2

theorem stationMomentSkew_jets {ι : Type} (G : ℝ → AxisIndex ι → Amp)
    (u v : AxisIndex ι → Amp)
    (hg : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hs : ∀ᶠ s in 𝓝[≠] (0:ℝ), Shift (fun i => G s (i,false)) (fun i => G s (i,true)))
    (hu : ∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => s⁻¹ • (G s j - G 0 j)) (u j))
    (hv : ∀ j, L2Limit (𝓝[≠] (0:ℝ))
        (fun s => (s^2)⁻¹ • (G s j - G 0 j - s • u j)) (v j)) :
    stationSkew (G 0) u + stationSkew u (G 0) = 0 ∧
    stationSkew (G 0) v + stationSkew v (G 0) + stationSkew u u = 0 := by
  let F (s : ℝ) (j : AxisIndex ι) := ampLp (G s j)
  let U (j : AxisIndex ι) := ampLp (u j)
  let V (j : AxisIndex ι) := ampLp (v j)
  let X (s : ℝ) (j : AxisIndex ι) := ampLp (s⁻¹ • (G s j - G 0 j))
  let Y (s : ℝ) (j : AxisIndex ι) := ampLp ((s^2)⁻¹ • (G s j - G 0 j - s • u j))
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hX (j : AxisIndex ι) : Tendsto (fun s => X s j) (𝓝[≠] (0 : ℝ)) (𝓝 (U j)) :=
    l2_tendsto_ampLp (hu j)
  have hY (j : AxisIndex ι) : Tendsto (fun s => Y s j) (𝓝[≠] (0 : ℝ)) (𝓝 (V j)) :=
    l2_tendsto_ampLp (hv j)
  have hExp (j : AxisIndex ι) : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      F s j = F 0 j + s • X s j ∧ X s j = U j + s • Y s j := by
    filter_upwards [hs, self_mem_nhdsWithin] with s hShift hs₀
    have hne : s ≠ 0 := hs₀
    have hcur := stationAxis_valid hShift j
    have hbase := stationAxis_valid hg j
    have hdiff := amplitude_sub hcur hbase
    have hU := (hu j).1
    have hXeq : s • X s j = F s j - F 0 j := by
      change s • ampLp (((s⁻¹ : ℝ) : ℂ) • (G s j - G 0 j)) = _
      rw [ampLp_smul _ hdiff, ampLp_sub hcur hbase]
      change s • (s⁻¹ • (F s j - F 0 j)) = _
      rw [smul_inv_smul₀ hne]
    have hYeq : s^2 • Y s j = F s j - F 0 j - s • U j := by
      change s^2 • ampLp ((((s^2)⁻¹ : ℝ) : ℂ) • (G s j - G 0 j - (s : ℂ) • u j)) = _
      rw [ampLp_smul _ (amplitude_sub hdiff (amplitude_smul (s : ℂ) hU)),
        ampLp_sub hdiff (amplitude_smul (s : ℂ) hU), ampLp_sub hcur hbase]
      change s^2 • ((s^2)⁻¹ • (F s j - F 0 j - ampLp ((s : ℂ) • u j))) = _
      rw [smul_inv_smul₀ (pow_ne_zero 2 hne), ampLp_smul _ hU]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hXeq]
      abel
    · apply smul_right_injective RealFrameAmbient hne
      change s • X s j = s • (U j + s • Y s j)
      rw [smul_add, smul_smul, ← pow_two, hYeq, hXeq]
      abel
  have hGram (i j : AxisIndex ι) : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      stationMomentSkewPair (F s i) (F s j) = stationMomentSkewPair (F 0 i) (F 0 j) := by
    filter_upwards [hs] with s hShift
    have he := congrFun₂ ((stationSkew_canonical hShift).trans (stationSkew_canonical hg).symm) i j
    simpa only [stationMomentSkewPair, F, stationSkew,
      ampLp_inner (stationAxis_valid hShift i) (stationAxis_valid hShift j),
      ampLp_inner (stationAxis_valid hg i) (stationAxis_valid hg j)] using he
  have hEntries (i j : AxisIndex ι) :
      stationMomentSkewPair (F 0 i) (U j) + stationMomentSkewPair (U i) (F 0 j) = 0 ∧
      stationMomentSkewPair (F 0 i) (V j) + stationMomentSkewPair (V i) (F 0 j) +
        stationMomentSkewPair (U i) (U j) = 0 := by
    let P := stationMomentSkewPair
    -- Divide the skew Gram difference by the nonzero parameter once.
    have hFirst : (fun s => P (F 0 i) (X s j) + P (X s i) (F 0 j) + s * P (X s i) (X s j))
        =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hGram i j, hExp i, hExp j, self_mem_nhdsWithin] with s hsGram hi hj hs₀
      have hne : s ≠ 0 := hs₀
      have hzero : s * (P (F 0 i) (X s j) + P (X s i) (F 0 j) + s * P (X s i) (X s j)) = 0 := by
        rw [hi.1, hj.1] at hsGram
        simp only [P, stationMomentSkewPair, inner_add_left, inner_add_right,
          inner_smul_left_eq_smul, inner_smul_right_eq_smul, Complex.add_im, Complex.smul_im,
          smul_eq_mul] at hsGram ⊢
        linear_combination hsGram
      exact (mul_eq_zero.mp hzero).resolve_left hne
    have hCross := stationMomentSkewPair_tendsto (hX i) (hX j)
    have hLinear : P (F 0 i) (U j) + P (U i) (F 0 j) = 0 := by
      have hlim := ((stationMomentSkewPair_tendsto (tendsto_const_nhds (x := F 0 i)) (hX j)).add
        (stationMomentSkewPair_tendsto (hX i) (tendsto_const_nhds (x := F 0 j)))).add (ht.mul hCross)
      simp only [zero_mul, add_zero] at hlim
      exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hFirst
    -- After the first coefficient vanishes, divide once more.
    have hSecond : (fun s => P (F 0 i) (Y s j) + P (Y s i) (F 0 j) + P (X s i) (X s j))
        =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hFirst, hExp i, hExp j, self_mem_nhdsWithin] with s hsFirst hi hj hs₀
      have hne : s ≠ 0 := hs₀
      have hMix : P (F 0 i) (X s j) + P (X s i) (F 0 j) =
          P (F 0 i) (U j) + P (U i) (F 0 j) + s * (P (F 0 i) (Y s j) + P (Y s i) (F 0 j)) := by
        rw [hi.2, hj.2]
        simp only [P, stationMomentSkewPair, inner_add_left, inner_add_right,
          inner_smul_left_eq_smul, inner_smul_right_eq_smul, Complex.add_im, Complex.smul_im,
          smul_eq_mul]
        ring
      change P (F 0 i) (X s j) + P (X s i) (F 0 j) + s * P (X s i) (X s j) = 0 at hsFirst
      rw [hMix, hLinear, zero_add, ← mul_add] at hsFirst
      exact (mul_eq_zero.mp hsFirst).resolve_left hne
    have hlim := ((stationMomentSkewPair_tendsto (tendsto_const_nhds (x := F 0 i)) (hY j)).add
      (stationMomentSkewPair_tendsto (hY i) (tendsto_const_nhds (x := F 0 j)))).add hCross
    exact ⟨hLinear, tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hSecond⟩
  have hbase := stationAxis_valid hg
  constructor
  · ext i j
    simpa only [F, U, stationMomentSkewPair, stationSkew, Matrix.add_apply, Matrix.zero_apply,
      ampLp_inner (hbase i) (hu j).1, ampLp_inner (hu i).1 (hbase j)] using
      (hEntries i j).1
  · ext i j
    simpa only [F, U, V, stationMomentSkewPair, stationSkew, Matrix.add_apply, Matrix.zero_apply,
      ampLp_inner (hbase i) (hv j).1, ampLp_inner (hv i).1 (hbase j),
      ampLp_inner (hu i).1 (hu j).1] using (hEntries i j).2

end QG.Scalar.Measurements.Stations
