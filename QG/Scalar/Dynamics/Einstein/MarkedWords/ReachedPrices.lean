import QG.Scalar.Dynamics.Einstein.MarkedWords.PriceSeries
import QG.Scalar.Dynamics.Einstein.MarkedWords.InverseCorrection
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperRows

/-! `sp:II:letters`. The extraction price is charged just once, on the spectral input. The
returned estimate holds simultaneously at all dates, including zero and negative times. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical Scattering
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {f : Factors x}
    {p : Packets x} {collision : CollisionData} {S : Sectors x.H}
    {w : Field x} {s : TestsAtMarks} {δ : ℝ}

/-- The two signed high estimates follow from a single weighted sum
on the incident spectral decomposition. -/
theorem response_high_of_price (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (R : RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false)
    {C R₀ : ℝ} (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀)
    {patch : SpinShellObservable (ResponseRetainedRow → Prop)}
    (hInv : ResponseInverseCorrection x S C R₀ patch) :
    ∃ D ≥ (1 : ℝ), ∀ {u : x.H.E} {P : ℝ},
      ResponsePriceSeries (x := x) S C R₀ patch (x.energyMap u) P →
      ∀ A t : ℝ, ResponseHighProjection S R A t u (D * P) := by
  obtain ⟨M,hM,project⟩ := response_price_resolution S hF hC
  obtain ⟨K,hK,returns⟩ := response_return_of_groups S hF h R hEnd hC hR₀ (hInv.raised hC hR₀)
  have hD := one_le_mul_of_one_le_of_one_le hK hM
  refine ⟨K*M,hD,?_⟩
  intro u P hu A t
  let order := Classical.choice (inferInstance : Nonempty (ResponseRetainedRow ≃ ℕ))
  obtain ⟨⟨y,hy,hyN⟩,hPrice⟩ := project hR₀ hu A order
  have hP := (norm_nonneg _).trans hyN
  refine ⟨C,R₀,patch,order,⟨y,hy,hyN.trans (le_mul_of_one_le_left hP hD)⟩,?_⟩
  rw [mul_assoc]
  exact returns A order _ (mul_nonneg (zero_le_one.trans hM) hP) hPrice t

/-- The original prices in `sp:II:price-series`, for the two kinds of reached columns.
Neither the tests nor the inverse comparison can depend on the incident vector or energy
cap. -/
def ResponseReachedPrices (w : Field x) (S : Sectors x.H) (s : TestsAtMarks) (δ : ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∃ R₀ ≥ Real.exp 1,
    ∃ patch : SpinShellObservable (ResponseRetainedRow → Prop),
    ResponseInverseCorrection x S C R₀ patch ∧ ∃ K ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
      ∀ v ∈ responseFiniteBands x.F.energy, (∀ᵐ r ∂x.F.energy.law v, L^δ ≤ r) →
      ∀ y, Graph (x.F.energy.power (46/15)) v y →
        let letters := s.flatMap (responseActualMarkLetters w L)
        let price (u : x.H.E) := ResponsePriceSeries (x := x) S C R₀ patch (x.energyMap u)
          (K * L^(23/15 : ℝ) * ‖y‖)
        ∀ (front rear : List (ResponseLetter x)) (g : Amp),
          letters = front ++ Sum.inr g :: rear → ∀ z,
          Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z →
          price z ∧ ∀ (pre suffix : List (ResponseLetter x)) (U : Unitary x.H x.H),
            front = pre ++ Sum.inl U :: suffix →
            (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))) →
            price (U (responseWordUnitary w 0 suffix z) - responseWordUnitary w 0 suffix z)

theorem ResponseReachedPrices.rows (prices : ResponseReachedPrices w S s δ)
    (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (R : RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false) :
    ResponseUpperRows w S s R δ := by
  obtain ⟨C,hC,R₀,hR₀,patch,hInv,K,hK,price⟩ := prices
  obtain ⟨D,hD,high⟩ := response_high_of_price hF h R hEnd hC hR₀ hInv
  intro T _
  refine ⟨0,le_rfl,D*K,mul_nonneg (zero_le_one.trans hD) hK,?_⟩
  intro L hL v hv hSupport y hy letters P front rear g hSplit z hz
  obtain ⟨gen,inc⟩ := price L hL v hv hSupport y hy front rear g hSplit z hz
  have hPrice : P = D * (K * L^(23/15 : ℝ) * ‖y‖) := by dsimp only [P]; ring
  rw [hPrice]
  exact ⟨fun t _ => high gen 0 t,
    fun pre suffix U hFront hProbe t _ => high (inc pre suffix U hFront hProbe) 0 t⟩

end QG.Scalar.Fields
