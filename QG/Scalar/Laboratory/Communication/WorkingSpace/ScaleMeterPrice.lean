import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleWriterPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleLine
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterOrders

/-! A uniform polynomial allowance for the physical meter rows. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Fields Canonical.InstalledSupply

set_option autoImplicit false

/-- All dated rows of the physical meter, including their adjoints, have
one graph price whenever the meter reads the specified physical axes. -/
theorem eventually_meterPrices {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (ι : Type) [Fintype ι] (m n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {q p : ι → Amp},
      AxisBudget j (2*priceDepth ι m+3) q → AxisBudget j (2*priceDepth ι m+3) p →
      ∀ D : Columns x.H (ι → ℕ), PhysicalLadders w j q p D →
      ∀ (pilot : Pilot ι) (T : MeterWriter x.H),
        (∀ i s, MeasurableSet s → T.meter.P {y | y i ∈ s} =
          (w.Φ (dilate (physicalS j) (q (pilot i)))).P s) →
        WriterGraph.Supported D T.write.toContinuousLinearMap →
        ∀ R ∈ T.rows n (physicalS j),
          RowPrice (physicalSpectrum x S) (priceDepth ι m) m ((j : ℝ)^d) R ∧
          RowPrice (physicalSpectrum x S) (priceDepth ι m) m ((j : ℝ)^d) R.adjoint := by
  let k := priceDepth ι m
  have hDepth : m ≤ k := Nat.le_add_right _ _
  obtain ⟨a, ha⟩ := eventually_writerPrices A S B hx w ι m
  obtain ⟨b, hb⟩ := eventually_line_prices x A S B hx w k
  obtain ⟨e, he⟩ := eventually_line_prices x A S B hx w m
  obtain ⟨GIn, hGIn, GOut, hGOut, hMeter⟩ :=
    MeterWriter.rows_uniform_rowPrice n (7*k) (7*m) hn
  have hIn := (PolynomialPrice.const GIn).mul ((PolynomialPrice.monomial b).pow 10)
  have hOut := (PolynomialPrice.const GOut).mul ((PolynomialPrice.monomial e).pow 10)
  obtain ⟨d, hd⟩ := ((PolynomialPrice.monomial a).mul (hIn.add hOut)).bound
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), ha, hb, he, hd] with j hj hWriter hLineIn hLineOut hPrice
  intro q p hq hp D hLadders pilot T hAxes hT R hR
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hq' := hq.lower (show 2*m+3 ≤ 2*k+3 by omega)
  let Q (i : Fin 10) := w.Φ (dilate (physicalS j) (q (pilot i)))
  let U (i : Fin 10) (a : ℝ) := w.W (a • dilate (physicalS j) (q (pilot i)))
  have hStone (i : Fin 10) : Stone (Q i) (U i) :=
    w.physical _ (dilate_valid hS (hq (pilot i)).1)
  have hAxisIn (i : Fin 10) (a : ℝ) :=
    (hLineIn (hq (pilot i)).1 (hq (pilot i)).2.1 (hq (pilot i)).2.2 a).1
  have hAxisOut (i : Fin 10) (a : ℝ) :=
    (hLineOut (hq' (pilot i)).1 (hq' (pilot i)).2.1 (hq' (pilot i)).2.2 a).1
  obtain ⟨hWrite, hWriteAdj⟩ := (hWriter hq hp D T.write.toContinuousLinearMap hT).1 hLadders
  obtain ⟨hFor, hAdj⟩ := hMeter _ (physicalSpectrum_nonnegative x S) hDepth (one_le_pow₀ hJ)
    (one_le_pow₀ hJ) (one_le_pow₀ hJ) T Q hAxes U hStone hAxisIn hAxisOut hWrite hWriteAdj
    (physicalS j) R hR
  have hInNonneg : 0 ≤ GIn * ((j : ℝ)^b)^10 :=
    mul_nonneg (zero_le_one.trans hGIn) (by positivity)
  have hOutNonneg : 0 ≤ GOut * ((j : ℝ)^e)^10 :=
    mul_nonneg (zero_le_one.trans hGOut) (by positivity)
  have hBound : (j : ℝ)^a * max (GIn * ((j : ℝ)^b)^10) (GOut * ((j : ℝ)^e)^10) ≤ (j : ℝ)^d :=
    (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right hOutNonneg) (le_add_of_nonneg_left hInNonneg))
      (by positivity)).trans hPrice
  exact ⟨hFor.mono_const hBound, hAdj.mono_const hBound⟩

end QG.Scalar.Measurements.Laboratory
