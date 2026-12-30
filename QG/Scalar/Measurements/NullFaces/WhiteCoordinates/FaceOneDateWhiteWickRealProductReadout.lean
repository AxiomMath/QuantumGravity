import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickRealProductWeights

/-! Transfer the product approximation through both exact readout operators. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate Topology
open QG.Scalar.Evaporation.TerminalContractedShell
open QG.Scalar.Evaporation.TerminalCompactLabels (cottonSymbol)

namespace QG.Scalar.Laboratory

open private kCoord tensorPart curl_reflect from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse

private theorem cottonSymbol_reflect (k : Space3) (V : Axis → Axis → ℂ) (i j : Axis) :
    conj (cottonSymbol (kCoord (-k)) V i j) =
      cottonSymbol (kCoord k) (fun a b => conj (V a b)) i j := by
  have hk (a : Axis) : conj (kCoord (-k) a) = -kCoord k a := by simp [kCoord]
  simp only [cottonSymbol, map_mul, map_div₀, Complex.conj_I, map_ofNat, map_sub, map_add,
    map_sum, map_pow, curl_reflect, hk, neg_pow_two, mul_neg, neg_mul]
  ring_nf

theorem whiteWickCauchyReadout_reflect (h : ℝ) (k : Space3) (V : Fibre) (i : Component) :
    conj (whiteWickCauchyReadout h (-k) V i) =
      whiteWickCauchyReadout h k (fun r => conj (V r)) i := by
  rcases i with ⟨i, j⟩ | ⟨⟩
  · rw [show Sum.inl (i,j) = tt i j from rfl]
    simp only [whiteWickCauchyReadout_tt, map_mul, fieldScale, map_inv₀, Complex.conj_ofReal, positionWeight,
      norm_neg]
    exact congrArg (fun z : ℂ => (Real.sqrt (2*h) : ℂ)⁻¹ * (Real.sqrt ‖k‖ : ℂ) * z)
      (cottonSymbol_reflect k (tensorPart V) i j)
  · rename_i a
    cases a
    change conj (whiteWickCauchyReadout h (-k) V sc) =
      whiteWickCauchyReadout h k (fun r => conj (V r)) sc
    simp [whiteWickCauchyReadout_sc, fieldScale, momentumWeight, positionWeight]

theorem whiteWickBilateralReadout_jointReal (h : ℝ) (V : Plane → Component → Fibre)
    (q : Plane) (i j : Component) :
    whiteWickBilateralReadout h q (fun r s => whiteWickJointReal (fun p => V p r s) q) i j =
      whiteWickJointReal (fun p => whiteWickBilateralReadout h p (V p) i j) q := by
  let T (p : Plane) := whiteWickBilateralReadout h p
  have hA (U W : Component → Fibre) :
      T q (U + W) i j = T q U i j + T q W i j := by
    unfold T whiteWickBilateralReadout
    simp only [Pi.add_apply, map_add]
    change whiteWickCauchyReadout h q.1
      ((fun r => whiteWickCauchyReadout h q.2 (U r) j) +
        (fun r => whiteWickCauchyReadout h q.2 (W r) j)) i = _
    rw [map_add]
    rfl
  have hS (c : ℂ) (U : Component → Fibre) : T q (c • U) i j = c * T q U i j := by
    unfold T whiteWickBilateralReadout
    simp only [Pi.smul_apply, map_smul]
    change whiteWickCauchyReadout h q.1 (c • (fun r => whiteWickCauchyReadout h q.2 (U r) j)) i = _
    rw [map_smul]
    rfl
  have hR : T q (fun r s => conj (V (-q) r s)) i j = conj (T (-q) (V (-q)) i j) := by
    simp only [T, whiteWickBilateralReadout, Prod.fst_neg, Prod.snd_neg, whiteWickCauchyReadout_reflect]
  change T q (fun r s => (V q r s + conj (V (-q) r s)) / 2) i j = _
  rw [show (fun r s => (V q r s + conj (V (-q) r s)) / 2) =
      (2 : ℂ)⁻¹ • (V q + fun r s => conj (V (-q) r s)) by
    funext r s; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring]
  rw [hS, hA, hR, whiteWickJointReal]
  ring

/-- Entrywise convergence in the actual input weights implies convergence
after applying the bilateral Cotton and white readout to the same difference. -/
theorem whiteWickBilateralReadout_weighted_tendsto (d e : ℕ) (h : ℝ)
    (V : ℕ → Plane → Component → Fibre)
    (hV : ∀ n r s, Measurable (fun q => V n q r s))
    (hI : ∀ n r s, Integrable (fun q =>
      whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 * ‖V n q r s‖ ^ 2) whiteWickPlaneVolume)
    (hLim : ∀ r s, Tendsto (fun n => ∫ q,
      whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 * ‖V n q r s‖ ^ 2
        ∂whiteWickPlaneVolume) atTop (𝓝 0))
    (i j : Component) :
    let H (n : ℕ) (q : Plane) := (max 1 ‖q.1‖ ^ d * max 1 ‖q.2‖ ^ e) ^ 2 *
      ‖whiteWickBilateralReadout h q (V n q) i j‖ ^ 2
    (∀ n, Integrable (H n) whiteWickPlaneVolume) ∧
      Tendsto (fun n => ∫ q, H n q ∂whiteWickPlaneVolume) atTop (𝓝 0) := by
  intro H
  let E (n : ℕ) (r s : Component) := ∫ q,
    whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 * ‖V n q r s‖ ^ 2
      ∂whiteWickPlaneVolume
  have hPrice (n : ℕ) := whiteWickBilateralReadout_weighted_integral_le d e h (V n)
    (hV n) (E n) i j (fun r s => ⟨hI n r s, le_rfl⟩)
  refine ⟨fun n => (hPrice n).1, ?_⟩
  have hSum : Tendsto (fun n => (12 * ‖fieldScale h‖)^4 * ∑ r, ∑ s, E n r s) atTop (𝓝 0) := by
    have hS : Tendsto (fun n => ∑ r : Component, ∑ s : Component, E n r s) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset Component) (fun r _ =>
          tendsto_finsetSum (Finset.univ : Finset Component) (fun s _ => hLim r s))
    simpa only [mul_zero] using (tendsto_const_nhds (x := (12 * ‖fieldScale h‖)^4)).mul hS
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun n => integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun n => (hPrice n).2)

end QG.Scalar.Laboratory
