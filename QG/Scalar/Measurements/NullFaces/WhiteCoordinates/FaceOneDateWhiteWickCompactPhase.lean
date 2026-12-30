import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWickGraphBound

/-! Hilbert comparisons for the original centered white cubic and a symmetric replacement. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped Topology
open QG.Canonical.CompactModes (numberGraph)
open QG.Scalar.Evaporation.TerminalPhaseGraph QG.Scalar.Evaporation.TerminalWickGraphBound

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 850000

open private tensorPhase tensorPhase_limit tensorPhase_residual tensorGraph_moment
  tensorCoeff_sub_symm from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhaseGraph

/-- Both limits are taken on the original ordered white coordinates. Their quotient
has the centered difference as its cylinder symbol on every prefix. -/
theorem whiteWickCompactPhase_compare {c : Constants} (x : Realized c) (b : WhiteBasis)
    (T U : WhiteTensor) (hT : CubicSymmetric (tensorCoeff T b))
    (hU : CubicSymmetric (tensorCoeff U b)) (t : ℝ) :
    let S := originalSectors x
    ∃ V W : Unitary x.H x.H,
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b T n) t v) atTop (𝓝 (V v))) ∧
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b U n) t v) atTop (𝓝 (W v))) ∧
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b (T - U) n) t v)
        atTop (𝓝 (W.symm (V v)))) ∧
      ‖W.symm (V S.vac) - S.vac‖ ≤ |t| * (Real.sqrt 6 * ‖T - U‖) ∧
      ‖V.symm (W S.vac) - S.vac‖ ≤ |t| * (Real.sqrt 6 * ‖T - U‖) ∧
      ∀ v K, numberGraph x v K →
        ‖W.symm (V v) - v‖ ≤ (|t| * (18 * ‖T - U‖)) * K ∧
        ‖V.symm (W v) - v‖ ≤ (|t| * (18 * ‖T - U‖)) * K := by
  intro S
  have hR := tensorCoeff_sub_symm b T U hT hU
  let V := tensorPhase S b T hT t
  let W := tensorPhase S b U hU t
  let D := tensorPhase S b (T - U) hR t
  have hV := tensorPhase_limit S b T hT t
  have hW := tensorPhase_limit S b U hU t
  have hD := tensorPhase_limit S b (T - U) hR t
  have he := tensorPhase_residual S b (D := D) hV hW hD
  have hforward (v : x.H.E) : ‖W.symm (V v) - v‖ = ‖V v - W v‖ := by
    rw [← W.norm_map (W.symm (V v) - v), map_sub, W.apply_symm_apply]
  have hbackward (v : x.H.E) : ‖V.symm (W v) - v‖ = ‖V v - W v‖ := by
    rw [← V.norm_map (V.symm (W v) - v), map_sub, V.apply_symm_apply, norm_sub_rev]
  have hVac : ‖V S.vac - W S.vac‖ ≤ |t| * (Real.sqrt 6 * ‖T - U‖) := by
    apply le_of_tendsto' ((hV S.vac).sub (hW S.vac)).norm
    intro n
    have hM := tensorPoly_vacuum_sq_le S b (T - U) hR n
    have hI : Integrable (fun y => (tensorPoly T b n y - tensorPoly U b n y) ^ 2)
        ((S.joint b n).law S.vac) := by
      simp only [tensorPoly_sub]
      exact hM.1
    refine cylinder_sub_le S b (tensorPoly_measurable b T n) (tensorPoly_measurable b U n)
      t S.vac (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hI ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    simp only [tensorPoly_sub]
    exact hM.2
  refine ⟨V, W, hV, hW, ?_, (hforward _).trans_le hVac, (hbackward _).trans_le hVac,
    fun v K hv => ?_⟩
  · intro v
    have hv : D v = W.symm (V v) := congrArg (fun P : Unitary x.H x.H => P v) he
    exact (congrArg (fun w : x.H.E =>
      Tendsto (fun n => S.cylinder b (tensorPoly_measurable b (T - U) n) t v)
        atTop (𝓝 w)) hv).mp (hD v)
  · have hB := originalTensorWickGraphBound x b (T - U) hR
    have hBound := phase_sub_le b S (tensorPoly T b) (tensorPoly U b)
      (tensorPoly_measurable b T) (tensorPoly_measurable b U) t V W
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) (norm_nonneg (T - U))) hV hW
      (fun w J hw n => by
        simpa only [tensorPoly_sub] using tensorGraph_moment b S le_rfl hB w hw n) v K hv
    exact ⟨by rwa [hforward], by rwa [hbackward]⟩

private theorem composeUnitary_defect {H : Hilbert} (D V₀ : Unitary H H) (v y : H.E) :
    ‖D (V₀ v) - y‖ ≤ ‖V₀ v - v‖ + ‖D v - v‖ + ‖v - y‖ := by
  calc
    _ ≤ ‖D (V₀ v) - v‖ + ‖v - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖D (V₀ v) - D v‖ + ‖D v - v‖) + ‖v - y‖ :=
      add_le_add (norm_sub_le_norm_sub_add_norm_sub (D (V₀ v)) (D v) v) le_rfl
    _ = _ := by rw [← map_sub D (V₀ v) v, D.norm_map]

/-- Apply the relative Wick phase after the metaplectic correction.
The payload graph is taken on the incoming ordinary payload itself. -/
theorem whiteWickCompactSwitch_compare {c : Constants} (x : Realized c) (b : WhiteBasis)
    (T U : WhiteTensor) (hT : CubicSymmetric (tensorCoeff T b))
    (hU : CubicSymmetric (tensorCoeff U b)) (t : ℝ) (V₀ : Unitary x.H x.H)
    (hVac : x.J (originalSectors x).vac = x.o) :
    let S := originalSectors x
    ∃ V W : Unitary x.H x.H,
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b T n) t v) atTop (𝓝 (V v))) ∧
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b U n) t v) atTop (𝓝 (W v))) ∧
      let G := (V₀.trans (V.trans W.symm)).trans x.J
      ‖G.symm x.o - S.vac‖ ≤ |t| * (Real.sqrt 6 * ‖T - U‖) + ‖V₀.symm S.vac - S.vac‖ ∧
      ∀ (v y : x.H.E) K, numberGraph x v K →
        ‖G v - x.J y‖ ≤ ‖V₀ v - v‖ + (|t| * (18 * ‖T - U‖)) * K + ‖v - y‖ := by
  intro S
  obtain ⟨V, W, hV, hW, _, _, hBack, hGraph⟩ := whiteWickCompactPhase_compare x b T U hT hU t
  refine ⟨V, W, hV, hW, ?_, fun v y K hv => ?_⟩
  · have hInput : x.J.symm x.o = S.vac := by rw [← hVac, x.J.symm_apply_apply]
    change ‖V₀.symm (V.symm (W (x.J.symm x.o))) - S.vac‖ ≤ _
    rw [hInput]
    calc
      _ ≤ ‖V₀.symm (V.symm (W S.vac)) - V₀.symm S.vac‖ + ‖V₀.symm S.vac - S.vac‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [← map_sub, V₀.symm.norm_map]; exact add_le_add hBack le_rfl
  · change ‖x.J (W.symm (V (V₀ v))) - x.J y‖ ≤ _
    rw [← map_sub, x.J.norm_map]
    let D := V.trans W.symm
    change ‖D (V₀ v) - y‖ ≤ _
    have hD : ‖D v - v‖ ≤ (|t| * (18 * ‖T - U‖)) * K := (hGraph v K hv).1
    exact (composeUnitary_defect D V₀ v y).trans (add_le_add (add_le_add le_rfl hD) le_rfl)

end QG.Scalar.Laboratory
