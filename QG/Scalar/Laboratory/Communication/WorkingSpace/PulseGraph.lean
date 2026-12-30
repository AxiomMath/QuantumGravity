import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleDamping
import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnExtension
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulsePrice

/-! A fixed finite synthesis has one graph exponent for all sufficiently
late preparations, including every padding of the low enumeration. -/

noncomputable section
open Filter Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson OccupationSeries

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {q p : ι → Amp} {q' p' : ℕ → ι → Amp} {f : Amp} {f' : ℕ → Amp}

theorem ReferenceLabel.budget (h : ReferenceLabel f' f) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      Amplitude (f' j) ∧ WeightedLabel (f' j) ∧
      normAmp (weightAmp (labelWeight m) (f' j)) ≤ (j : ℝ) ∧
      normAmp (weightAmp (labelWeight m) f) ≤ (j : ℝ) ∧
      normAmp (weightAmp (labelWeight 3) (f' j - f)) ≤ (physicalS j)⁻¹ := by
  have hB := eventually_axisBudget (ι := Unit) (a := fun j _ => f' j) (g := fun _ => f)
    (fun _ => h) m
  filter_upwards [hB] with j hj
  exact ⟨(hj.1 ()).1, (hj.1 ()).2.1, (hj.1 ()).2.2.trans (half_le_self (Nat.cast_nonneg _)),
    (hj.2.1 ()).2.2.trans (half_le_self (Nat.cast_nonneg _)), hj.2.2 ()⟩

/-- The exponent is chosen after the requested real order, before
the band reader, physical field columns and enumeration. -/
theorem eventually_pulseGraph (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (w : Field x)
    (hq : ∀ i, ReferenceLabel (fun j => q' j i) (q i))
    (hp : ∀ i, ReferenceLabel (fun j => p' j i) (p i))
    (hf : ReferenceLabel f' f) (a : κ → ι → ℕ) (z : κ → ℂ)
    (m d : ℕ) :
    ∃ D : ℕ, ∀ᶠ j : ℕ in atTop, ∀ (Z : Columns x.H (ι → ℕ)),
      PhysicalLadders w j (q' j) (p' j) Z →
      ∀ (v : x.H.E), (physicalSpectrum x S).graphBound (priceDepth ι m) v ((j : ℝ)^d) →
      ∀ (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) (r : ℝ), r ∈ Icc 0 (m : ℝ) →
        ColumnGraph x S r (zeroExtendColumn e
          (pulseColumn Z a z (w.W (dilate (physicalS j) (f' j))) v))
          (ENNReal.ofReal ((j : ℝ)^D)) := by
  obtain ⟨b, hDamp⟩ := eventually_damped A S B hx w ι m
  obtain ⟨u, hUnit⟩ := eventually_unitPrices A S B hx w ι m
  obtain ⟨l, hWeyl⟩ := eventually_weyl_prices x A S B hx w m
  let d₀ := unitDegree ι m
  have hScale := (((PolynomialPrice.const (pulseWeight a z d₀)).mul
    (PolynomialPrice.monomial l)).mul (PolynomialPrice.monomial u)).mul
      ((PolynomialPrice.monomial b).mul (PolynomialPrice.monomial d))
  obtain ⟨D, hD⟩ := ((PolynomialPrice.const (ResetGraph.squareFactor ι)).mul (hScale.pow 2)).bound
  have hOrder : 2*m+3 ≤ 2*priceDepth ι m+3 := by unfold priceDepth; omega
  refine ⟨D, ?_⟩
  filter_upwards [hDamp, hUnit, hWeyl, hD, hf.budget (2*m+3),
    eventually_axisBudget (a := q') hq (2*priceDepth ι m+3),
    eventually_axisBudget (a := p') hp (2*priceDepth ι m+3)]
    with j hd hu hw hPrice hLabel hQ hP Z hZ v hv e r hr
  have hR : RowPrice (physicalSpectrum x S) m m ((j : ℝ)^l)
      (unitaryOp (w.W (dilate (physicalS j) (f' j)))) := by
    simpa only [add_zero, one_pow, mul_one] using
      (hw 0 le_rfl _ hLabel.1 hLabel.2.1 (by simpa only [add_zero, mul_one] using hLabel.2.2.1)).1
  obtain ⟨y, hy, he⟩ := (hd hQ.1 hP.1 Z).1 hZ v _ hv
  have hUnits := (hu (hQ.1.lower hOrder) (hP.1.lower hOrder) Z).1 hZ
  have hGraph := zeroExtendColumn_columnGraph S e _ hr
    (pulseColumn_graphBound a z _ hR (by positivity) hUnits hy he)
  obtain ⟨Y, hY, hSum⟩ := hGraph
  exact ⟨Y, hY, hSum.trans (ENNReal.ofReal_le_ofReal hPrice)⟩

end QG.Scalar.Measurements.Laboratory
