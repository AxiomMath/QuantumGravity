import QG.Scalar.Geometry.CalibrationNative.PhysicalFractionLegGraph
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberFiniteCapWeyl

/-! The spatial L² price of a translated pair on the displaced residual carrier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.PhysicalFractionDisplacedLegGraph
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open NativeCountPair NativeFractionPairOperator NativeTranslatedPairFit
open QG.Scalar.Fields PhysicalFractionLegGraph PhysicalNumberFiniteCapWeyl
open private graph_wave spatialTranslation_graph from QG.Scalar.Geometry.CalibrationNative.PhysicalFractionLegGraph
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private expVec_eq from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator

variable {H : Hilbert} {hbar : ℝ}

private theorem physical_displacement_neg (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    (F.D f).symm = F.D (-f) := by
  let S := NativeAntiWickOperator.sectors F
  have hD {g : Amp} (hg : Amplitude g) : F.D g = S.displacement g := by
    apply unitaryOnTotal S.total
    rintro ⟨w, hw⟩
    change F.D g (S.expVec w) = S.displacement g (S.expVec w)
    rw [expVec_eq F hw, F.ordinary _ _ hg hw, ← expVec_eq F hw, S.ordinary hg hw,
      expVec_eq F (amplitude_add hg hw)]
    rfl
  rw [hD hf, hD (amplitude_neg hf), S.displacement_symm hf]

private theorem count_leg_cap (F : Fock H hbar) {K r₀ : ℝ}
    {ι : Type*} {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic K)) r₀ probe A)
    (i k : ι) (v : H.E) :
    ∀ᵐ y : Space3 ∂volume, F.number.P (Iic (max (K - 2) 0)) (A i k v y) = A i k v y := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let T := F.number.P (Iic K)
  let B := Iic (max (K - 2) 0)
  let g := ind B
  have hg : IsBoundedBorel g := indBB measurableSet_Iic
  have hg' : Measurable (fun e : ℝ => g (max (e - 2) 0)) :=
    hg.1.comp ((measurable_id.sub measurable_const).max measurable_const)
  have hInput : Graph (F.number.mult fun e => g (max (e - 2) 0)) (T v) (T v) := by
    apply (graph_wave F hg' _ _).mpr
    intro n
    filter_upwards [F.count (Iic K) measurableSet_Iic n v] with q hq
    change F.wave n (T v) q = _ at hq
    rw [hq]
    by_cases hn : (n : ℝ) ≤ K
    · have hB : max ((n : ℝ) - 2) 0 ∈ B :=
        max_le_max (sub_le_sub_right hn 2) le_rfl
      simp [g, ind, hB]
    · simp [hn]
  filter_upwards [translated_leg_mult F T hA hg.1 i k hInput] with y hy
  have hP : F.number.P B (U y (A i k v y)) = U y (A i k v y) := by
    rw [← boundedInd _ (show MeasurableSet B from measurableSet_Iic)]
    exact graphUnique (graphBounded F.number hg _) hy
  change F.number.P B (A i k v y) = _
  rw [← physical_countCap F] at hP ⊢
  apply (U y).injective
  rw [spatialTranslation_countCap S hbar]
  exact hP

/-- The whole translated leg after entrance displacement and fibre recentering.
The fixed-order polynomial in the cap and centre occupation is separate from
the original unweighted probe and stage price. -/
theorem displaced_translated_leg_graph_price (F : Fock H hbar) {K r₀ : ℝ}
    {ι : Type*} {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic K)) r₀ probe A)
    (m : ℕ) {f : Amp} (hf : Amplitude f) (i k : ι) (v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    ∃ w : SpatialL2 H,
      ‖w‖ ≤ (Real.exp 4 * m.factorial * (2 * (1 + max (K - 2) 0 + (normAmp f)^2))^m) *
        ‖A i k‖ * ‖v‖ ∧
      ∀ᵐ y : Space3 ∂volume,
        Graph (F.number.power m) (U y ((F.D f).symm (A i k (F.D f v) y))) (w y) := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let U₂ := transportSpatial U (spatialTranslation_cont S hbar)
  let b := max (K - 2) 0
  let T : Op H := ((F.D (-f)).toContinuousLinearEquiv.toContinuousLinearMap) * F.number.P (Iic b)
  let C := Real.exp 4 * m.factorial * (2 * (1 + b + (normAmp f)^2))^m
  have hNorm : normAmp (-f) = normAmp f := by
    rw [← ampLp_norm (amplitude_neg hf), ampLp_neg hf, norm_neg, ampLp_norm hf]
  have hAll (x : H.E) : F.number.graphBound m (T x) (C * ‖x‖) := by
    have h := displacement_finite_count_graph F (amplitude_neg hf) (le_max_right (K - 2) 0) m x
    rwa [hNorm] at h
  let N := F.number.power m
  let M₀ := N.toFun.comp (T.toLinearMap.codRestrict N.domain fun x => (hAll x).choose_spec.1.choose)
  have hGraph (x : H.E) : Graph N (T x) (M₀ x) := ⟨(hAll x).choose_spec.1.choose, rfl⟩
  have hM₀ (x : H.E) : ‖M₀ x‖ ≤ C * ‖x‖ := by
    obtain ⟨z, hz, hZ⟩ := hAll x
    rwa [graphUnique (hGraph x) hz]
  let M := M₀.mkContinuous C hM₀
  have hM : ‖M‖ ≤ C := M₀.mkContinuous_norm_le (by dsimp [C, b]; positivity) hM₀
  have hGraph' (x : H.E) : Graph (F.number.power m) (T x) (M x) := by
    exact hGraph x
  let X := A i k (F.D f v)
  let Y := M.compLpL 2 (volume : Measure Space3) X
  refine ⟨U₂ Y, ?_, ?_⟩
  · rw [U₂.norm_map]
    calc
      ‖Y‖ ≤ ‖M‖ * ‖X‖ := ((M.compLpL 2 volume).le_opNorm X).trans
        (mul_le_mul_of_nonneg_right M.norm_compLpL_le (norm_nonneg _))
      _ ≤ C * (‖A i k‖ * ‖v‖) := by
        refine mul_le_mul hM ?_ (norm_nonneg _) (by dsimp [C, b]; positivity)
        exact ((A i k).le_opNorm (F.D f v)).trans_eq (by rw [LinearIsometryEquiv.norm_map])
      _ = _ := by
        change C * (‖A i k‖ * ‖v‖) = C * ‖A i k‖ * ‖v‖
        exact (mul_assoc _ _ _).symm
  filter_upwards [count_leg_cap F hA i k (F.D f v),
    M.coeFn_compLpL X, transportSpatial_ae U (spatialTranslation_cont S hbar) Y]
    with y hy hY hU
  change F.number.P (Iic b) (X y) = X y at hy
  have hFibre := hGraph' (X y)
  change Graph (F.number.power m) (F.D (-f) (F.number.P (Iic b) (X y))) (M (X y)) at hFibre
  rw [hy, ← physical_displacement_neg F hf] at hFibre
  change Graph (F.number.power m) (U y ((F.D f).symm (X y))) (U₂ Y y)
  change Y y = M (X y) at hY
  rw [hU, hY]
  exact spatialTranslation_graph F (powerMeas m) hFibre y

/-- The full sharp pair has the same incoming and outgoing occupation cap.
Consequently a graph price for the displaced operator follows from its
ordinary operator norm, with explicit dependence on the graph order. -/
theorem displaced_fraction_graph_price (F : Fock H hbar) {K r₀ : ℝ} (hK : 0 ≤ K)
    {ι : Type*} [Fintype ι] {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic K)) r₀ probe A)
    (m : ℕ) (M : Op H) (a : ℝ) {f : Amp} (hf : Amplitude f) (v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let Z := a • fractionPairOperator M U (spatialTranslation_cont S hbar) A
    F.number.graphBound m ((F.D f).symm (Z (F.D f v)))
      ((Real.exp 4 * m.factorial * (2 * (1 + K + (normAmp f)^2))^m) * ‖Z‖ * ‖v‖) := by
  let T := F.number.P (Iic K)
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let Z₀ := fractionPairOperator M U (spatialTranslation_cont S hbar) A
  let Z := a • Z₀
  have hT : T * T = T := by
    change F.number.P (Iic K) * F.number.P (Iic K) = _
    rw [← F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hSame (i k : ι) (w : H.E) : A i k (T w) = A i k w := by
    apply Lp.ext
    have hT' : T (T w) = T w := congrArg (fun (V : Op H) => V w) hT
    filter_upwards [hA i k (T w), hA i k w] with y hL hR
    apply S.ext
    intro n
    filter_upwards [hL n, hR n] with q hl hr
    rw [hl, hr, hT']
  have hZ₀ : T * Z₀ * T = Z₀ := by
    rw [fractionPairOperator_sandwich M U (spatialTranslation_cont S hbar) A T
      (F.number.symm _ measurableSet_Iic)]
    congr 1
    funext i k
    exact ContinuousLinearMap.ext fun w => hSame i k w
  have hTZ : T * Z = Z := by
    have hTZ₀ : T * Z₀ = Z₀ := by
      calc
        T * Z₀ = T * (T * Z₀ * T) := congrArg (fun Y : Op H => T * Y) hZ₀.symm
        _ = T * Z₀ * T := by rw [← mul_assoc T (T * Z₀), ← mul_assoc T T Z₀, hT]
        _ = Z₀ := hZ₀
    change T * (a • Z₀) = a • Z₀
    rw [mul_smul_comm, hTZ₀]
  have hv : T (Z (F.D f v)) = Z (F.D f v) := congrArg (fun (V : Op H) => V (F.D f v)) hTZ
  obtain ⟨w, hw, hW⟩ := displacement_finite_count_graph F (amplitude_neg hf) hK m (Z (F.D f v))
  change Graph (F.number.power m) (F.D (-f) (T (Z (F.D f v)))) w at hw
  rw [hv, ← physical_displacement_neg F hf] at hw
  refine ⟨w, hw, hW.trans ?_⟩
  have hNorm : normAmp (-f) = normAmp f := by
    rw [← ampLp_norm (amplitude_neg hf), ampLp_neg hf, norm_neg, ampLp_norm hf]
  rw [hNorm]
  let C := Real.exp 4 * m.factorial * (2 * (1 + K + (normAmp f)^2))^m
  change C * ‖Z (F.D f v)‖ ≤ C * ‖Z‖ * ‖v‖
  have hZ : ‖Z (F.D f v)‖ ≤ ‖Z‖ * ‖v‖ :=
    (Z.le_opNorm (F.D f v)).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hZ (by dsimp [C]; positivity : 0 ≤ C)

end QG.Scalar.Geometry.PhysicalFractionDisplacedLegGraph
