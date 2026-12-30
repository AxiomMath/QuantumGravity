import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleWriterDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterComparison
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleWriterPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleLine

/-! A common rapid comparison of both matched opening rows and their adjoints. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Fields OccupationSeries

set_option autoImplicit false
set_option maxHeartbeats 1000000

def meterDepth (ι : Type) [Fintype ι] : ℕ := max (compareDepth ι) (priceDepth ι 1)

variable {c : Constants} {x : Realized c} (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
  (hx : x.θ.boundary = A.boundary S B) (w : Field x) (ι : Type) [Fintype ι]

include hx in
/-- At a fixed programme size one rapid error compares each paired row
and its adjoint, with either physical or ordinary right-hand coordinates. -/
theorem eventually_meterDifferences (n : ℕ) (hn : 0 < n) :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ δ j ∧
      ∀ {q' p' q p : ι → Amp},
        AxisBudget j (2 * meterDepth ι + 3) q' → AxisBudget j (2 * meterDepth ι + 3) p' →
        AxisBudget j (2 * meterDepth ι + 3) q → AxisBudget j (2 * meterDepth ι + 3) p →
        AxisError j q' q → AxisError j p' p →
        ∀ D' D : Columns x.H (ι → ℕ), PhysicalLadders w j q' p' D' →
          ∀ (pilot : Pilot ι) (T' T : MeterWriter x.H), T'.tag = T.tag →
            ∀ {f : (ι → ℕ) → ι → ℕ}, WeightControlled f →
              (∀ a u, T'.write (D'.V a u) = D'.V (f a) u) →
              (∀ a u, T.write (D.V a u) = D.V (f a) u) →
              (∀ i V, MeasurableSet V →
                T'.meter.P {y | y i ∈ V} = (w.Φ (dilate (physicalS j) (q' (pilot i)))).P V) →
              ∀ {R' R : Op x.H}, MatchedRows T' T n (physicalS j) R' R →
                (PhysicalLadders w j q p D →
                  (∀ i V, MeasurableSet V →
                    T.meter.P {y | y i ∈ V} = (w.Φ (dilate (physicalS j) (q (pilot i)))).P V) →
                  RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E)
                    (meterDepth ι) (δ j) R' R ∧
                  RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E)
                    (meterDepth ι) (δ j) R'.adjoint R.adjoint) ∧
                (FreeLadders w q p D →
                  (∀ i V, MeasurableSet V → T.meter.P {y | y i ∈ V} = (w.freeΦ (q (pilot i))).P V) →
                  RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J)
                    (meterDepth ι) (δ j) R' R ∧
                  RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J)
                    (meterDepth ι) (δ j) R'.adjoint R.adjoint) := by
  let k := meterDepth ι
  have hCompare : compareDepth ι ≤ k := le_max_left _ _
  have hPrice : priceDepth ι 1 ≤ k := le_max_right _ _
  have hk : 1 ≤ k := (le_max_left _ _ : 1 ≤ compareDepth ι).trans hCompare
  have hCompareBudget : 2 * compareDepth ι + 3 ≤ 2 * k + 3 := by omega
  have hPriceBudget : 2 * priceDepth ι 1 + 3 ≤ 2 * k + 3 := by omega
  have hOneBudget : 2 * 1 + 3 ≤ 2 * k + 3 := by omega
  have hDegree : 7 ≤ 7 * k := by omega
  obtain ⟨G, hG, hMeter⟩ := MeterWriter.matchedRows_uniform_rowDifference n (7 * k) hn
  obtain ⟨a, hLineK⟩ := eventually_line_prices x A S B hx w k
  obtain ⟨a₁, hLineOne⟩ := eventually_line_prices x A S B hx w 1
  obtain ⟨b, hWriterPrice⟩ := eventually_writerPrices A S B hx w ι 1
  obtain ⟨ε, hε, hLineDiff⟩ := eventually_line_differences x A S B hx w
  obtain ⟨ζ, hζ, hWriterDiff⟩ := eventually_writerDifferences A S B hx w ι
  let aMax := max a a₁
  let C (j : ℕ) := (j : ℝ)^aMax
  let δ (j : ℕ) := G * C j ^ 10 * ((j : ℝ)^b * ε j + ζ j)
  have hRapid : RapidError δ :=
    ((hε.mul_left (PolynomialPrice.monomial b)).add hζ).mul_left
      ((PolynomialPrice.const G).mul ((PolynomialPrice.monomial aMax).pow 10))
  refine ⟨δ, hRapid, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLineK, hLineOne, hWriterPrice, hLineDiff, hWriterDiff]
    with j hj hLK hL₁ hWP hLD hWD
  obtain ⟨hεj, hLD⟩ := hLD
  obtain ⟨hζj, hWD⟩ := hWD
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hC : 1 ≤ C j := one_le_pow₀ hj'
  have hB : 1 ≤ (j : ℝ)^b := one_le_pow₀ hj'
  have hδ : 0 ≤ δ j :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hG) (pow_nonneg (zero_le_one.trans hC) _))
      (add_nonneg (mul_nonneg (zero_le_one.trans hB) hεj) hζj)
  refine ⟨hδ, ?_⟩
  intro q' p' q p hq' hp' hq hp eq ep D' D hD' pilot T' T hTag f hf hW' hW hAxes' R' R hRows
  have hSupported : WriterGraph.Supported D T.write.toContinuousLinearMap := ⟨f, hf, hW⟩
  have hWriterP := hWP (hq.lower hPriceBudget) (hp.lower hPriceBudget) D _ hSupported
  have hWriterD := hWD (hq'.lower hCompareBudget) (hp'.lower hCompareBudget)
    (hq.lower hCompareBudget) (hp.lower hCompareBudget) eq ep D' D hD'
    (W' := T'.write.toContinuousLinearMap) (W := T.write.toContinuousLinearMap) hf hW' hW
  have hL : 0 < physicalS j := by unfold physicalS; positivity
  have hq₁ := hq.lower hOneBudget
  have hRightK (i : Fin 10) (t : ℝ) :=
    hLK (hq (pilot i)).1 (hq (pilot i)).2.1 (hq (pilot i)).2.2 t
  have hRightOne (i : Fin 10) (t : ℝ) :=
    hL₁ (hq₁ (pilot i)).1 (hq₁ (pilot i)).2.1 (hq₁ (pilot i)).2.2 t
  have hLineCompare (i : Fin 10) (t : ℝ) :=
    hLD (hq' (pilot i)).1 (hq₁ (pilot i)).1 (hq' (pilot i)).2.1 (hq₁ (pilot i)).2.1
      (hq₁ (pilot i)).2.2 (eq (pilot i)) t
  have hDegreeBound (t : ℝ) : (1 + |t|)^7 ≤ (1 + |t|)^(7*k) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hDegree
  have hLineKPrice (t : ℝ) : (j : ℝ)^a * (1+|t|)^(7*k) ≤ C j * (1+|t|)^(7*k) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj' (le_max_left a a₁)) (by positivity)
  have hLineOnePrice (t : ℝ) : (j : ℝ)^a₁ * (1+|t|)^(7*1) ≤ C j * (1+|t|)^(7*k) :=
    mul_le_mul (pow_le_pow_right₀ hj' (le_max_right a a₁)) (hDegreeBound t)
      (by positivity) (zero_le_one.trans hC)
  have hLineDiffPrice (t : ℝ) : ε j * (1+|t|)^7 ≤ ε j * (1+|t|)^(7*k) :=
    mul_le_mul_of_nonneg_left (hDegreeBound t) hεj
  have raiseDiff {E : Spectrum x.H} (hE : E.nonnegative) {U : Unitary x.H x.H}
      {P Q : Op x.H} (h : RowDifference E U (compareDepth ι) (ζ j) P Q) :
      RowDifference E U k (ζ j) P Q := by
    intro v d hv
    exact h (PlanePrice.bound_lower hE hCompare hv)
  have raisePrice {E : Spectrum x.H} (hE : E.nonnegative) {P : Op x.H}
      (h : RowPrice E (priceDepth ι 1) 1 ((j : ℝ)^b) P) :
      RowPrice E k 1 ((j : ℝ)^b) P := by
    intro v d hv
    exact h (PlanePrice.bound_lower hE hPrice hv)
  let P := fun i : Fin 10 => w.Φ (dilate (physicalS j) (q' (pilot i)))
  let V := fun (i : Fin 10) (t : ℝ) => w.W (t • dilate (physicalS j) (q' (pilot i)))
  have hStone' (i : Fin 10) : Stone (P i) (V i) :=
    w.physical _ (dilate_valid hL (hq' (pilot i)).1)
  constructor
  · intro hD hAxes
    have hE := physicalSpectrum_nonnegative x S
    exact hMeter (physicalSpectrum x S) hE (LinearIsometryEquiv.refl ℂ x.H.E) hk
      hB hC hεj hζj T' T hTag P (fun i => w.Φ (dilate (physicalS j) (q (pilot i))))
      hAxes' hAxes V (fun i t => w.W (t • dilate (physicalS j) (q (pilot i))))
      hStone' (fun i => w.physical _ (dilate_valid hL (hq (pilot i)).1))
      (fun i t => (hRightK i t).1.mono_const (hLineKPrice t))
      (fun i t => (hRightOne i t).1.mono_const (hLineOnePrice t))
      (fun i t => (hLineCompare i t).1.mono_const (hLineDiffPrice t))
      (raiseDiff hE (hWriterD.1 hD).1) (raiseDiff hE (hWriterD.1 hD).2)
      (raisePrice hE (hWriterP.1 hD).2) (physicalS j) hRows
  · intro hD hAxes
    have hE : (S.jointEnergy c.hbar 1).nonnegative := S.joint_nonnegative c.quantum zero_le_one
    exact hMeter (S.jointEnergy c.hbar 1) hE ((S.scaling (physicalS j)).trans x.J) hk
      hB hC hεj hζj T' T hTag P (fun i => w.freeΦ (q (pilot i)))
      hAxes' hAxes V (fun i t => S.displacement (t • q (pilot i)))
      hStone' (fun i => field_ordinary x A S B hx w (hq (pilot i)).1)
      (fun i t => (hRightK i t).2.mono_const (hLineKPrice t))
      (fun i t => (hRightOne i t).2.mono_const (hLineOnePrice t))
      (fun i t => (hLineCompare i t).2.mono_const (hLineDiffPrice t))
      (raiseDiff hE (hWriterD.2 hD).1) (raiseDiff hE (hWriterD.2 hD).2)
      (raisePrice hE (hWriterP.2 hD).2) (physicalS j) hRows

end QG.Scalar.Measurements.Laboratory
