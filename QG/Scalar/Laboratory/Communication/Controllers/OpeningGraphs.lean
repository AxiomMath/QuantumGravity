import QG.Scalar.Laboratory.Communication.Offers.ProgrammePrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnOrders

/-! Physical graph budgets for the three departures of the scaled programme. -/

noncomputable section

open Filter
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- One entrance order and one polynomial loss suffice for the bare
columns, each opened column, and each adjoint product at any signed date. -/
theorem eventually_openingGraphs {c : Constants} {x : Realized c} {w₀ : Field x} {n : ℕ}
    (E₀ : Equipment w₀ 1 n) (w : Field x) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (k : ℕ) (r : ℝ) (_hr : 0 ≤ r) :
    ∃ p : ℝ, 0 ≤ p ∧ ∃ d : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n), E.D = ScaledSpares.stageOrdinary E₀ E →
      ∀ G : Unitary x.H x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes G →
      ∀ (D : ℕ) (ρ : State x.H),
        ColumnGraph x E₀.B p ρ.vec (ENNReal.ofReal ((j : ℝ)^D)) →
        ∀ t : ℝ,
          ColumnGraph x E₀.B k (bareColumn ρ j t) (ENNReal.ofReal ((j : ℝ)^(D+d))) ∧
          ∀ Q ∈ E.ordinaryRows,
            ColumnGraph x E₀.B (max r (k : ℝ)) (fun i => (carry G Q) (bareColumn ρ j t i))
              (ENNReal.ofReal ((j : ℝ)^(D+d))) ∧
            ∀ Q₂ ∈ E.ordinaryRows,
              ColumnGraph x E₀.B r
                (fun i => ((carry G Q₂).adjoint * carry G Q) (bareColumn ρ j t i))
                (ENNReal.ofReal ((j : ℝ)^(D+d))) := by
  let m₀ := ⌈r⌉₊
  let m₁ := max k (priceDepth (StageIndex n) m₀)
  have hDepth (m : ℕ) : m ≤ priceDepth (StageIndex n) m := Nat.le_add_right _ _
  have hr₀ : r ≤ (m₀ : ℝ) := Nat.le_ceil r
  have hm₁ : priceDepth (StageIndex n) m₀ ≤ m₁ := le_max_right _ _
  have hk₁ : k ≤ m₁ := le_max_left _ _
  have hF : x.F = E₀.B.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [E₀.hx]
    rfl
  obtain ⟨a, ha⟩ := eventually_programmePrices E₀ w m₁
  obtain ⟨b, hb⟩ := eventually_programmePrices E₀ w m₀
  obtain ⟨p, hp, hWait⟩ := registered_column_graphs hOrders E₀.B hF
    (p := (priceDepth (StageIndex n) m₁ : ℕ)) (by positivity)
  refine ⟨p, hp, 1 + 2*a + 2*b, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), ha, hb, hWait] with j hj ha₁ hb₁ hWaitj
  intro E hD G hG D ρ hIn t
  have hBudget {u : ℕ} (hu : u ≤ D + (1 + 2*a + 2*b)) :
      ENNReal.ofReal ((j : ℝ)^u) ≤ ENNReal.ofReal ((j : ℝ)^(D + (1 + 2*a + 2*b))) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by exact_mod_cast hj) hu)
  have hBare : ColumnGraph x E₀.B (priceDepth (StageIndex n) m₁ : ℕ)
      (bareColumn ρ j t) (ENNReal.ofReal ((j : ℝ)^(D+1))) :=
    hWaitj D ρ.vec hIn (c.length * (t + physicalS j))
  have hk : (k : ℝ) ≤ (priceDepth (StageIndex n) m₁ : ℕ) :=
    Nat.cast_le.mpr (hk₁.trans (hDepth m₁))
  refine ⟨(hBare.lower hk).enlarge (hBudget (by omega)), ?_⟩
  intro Q hQ
  have hOpen := hBare.rowPrice_polynomial (ha₁ E hD G hG Q hQ).1
  have hOpenOrder : max r (k : ℝ) ≤ (m₁ : ℝ) :=
    max_le (hr₀.trans (Nat.cast_le.mpr ((hDepth m₀).trans hm₁))) (Nat.cast_le.mpr hk₁)
  refine ⟨(hOpen.lower hOpenOrder).enlarge (hBudget (by omega)), ?_⟩
  intro Q₂ hQ₂
  have hOpenIn := hOpen.lower (Nat.cast_le.mpr hm₁ : (priceDepth (StageIndex n) m₀ : ℕ) ≤ (m₁ : ℝ))
  have hProduct := hOpenIn.rowPrice_polynomial (hb₁ E hD G hG Q₂ hQ₂).2
  exact (hProduct.lower hr₀).enlarge (hBudget (by omega))

end QG.Scalar.Measurements.Laboratory
