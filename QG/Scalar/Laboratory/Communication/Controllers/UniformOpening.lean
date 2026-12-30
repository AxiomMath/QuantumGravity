import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnOrders
import QG.Scalar.Laboratory.Communication.Controllers.UniformRowPrice

/-! The graph costs of the three departures are uniform after registration. -/

noncomputable section

open Filter
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- One unit of the polynomial budget pays for the registered wait. -/
def WaitBound {c : Constants} (x : Realized c) (S : Sectors x.H) (j m : ℕ) (p : ℝ) : Prop :=
  ∀ (e : ℕ) (v : ℕ → x.H.E),
    ColumnGraph x S p v (ENNReal.ofReal ((j : ℝ)^e)) →
    ∀ t : ℝ, ColumnGraph x S (m : ℝ) (fun i => x.wait t (v i)) (ENNReal.ofReal ((j : ℝ)^(e+1)))

/-- The initial graph order needed by the bare, opened and adjoint-product columns. -/
def openingDepth (n k : ℕ) (p : ℝ) : ℕ :=
  priceDepth (StageIndex n) (max k (priceDepth (StageIndex n) ⌈p⌉₊))

/-- Fix the polynomial loss before the dyad and apply it to every registered
wait satisfying the specified entrance bound. -/
theorem uniform_openingGraphs {c : Constants} {n : ℕ} (E₀ : Equipment (baseField c) 1 n)
    (k : ℕ) (p l : ℝ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ r : Registration c,
      WaitBound r.x E₀.B j (openingDepth n k p) l →
      ∀ (E : Equipment r.field (physicalS j) n),
        E.D = ScaledSpares.stageOrdinary (r.equipment E₀) E →
        ∀ G : Unitary r.x.H r.x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes G →
        ∀ (D : ℕ) (ρ : State r.x.H),
          ColumnGraph r.x E₀.B l ρ.vec (ENNReal.ofReal ((j : ℝ)^D)) →
          ∀ t : ℝ,
            ColumnGraph r.x E₀.B k (bareColumn ρ j t) (ENNReal.ofReal ((j : ℝ)^(D+d))) ∧
            ∀ Q ∈ E.ordinaryRows,
              ColumnGraph r.x E₀.B (max p (k : ℝ)) (fun i => (carry G Q) (bareColumn ρ j t i))
                (ENNReal.ofReal ((j : ℝ)^(D+d))) ∧
              ∀ Q₂ ∈ E.ordinaryRows,
                ColumnGraph r.x E₀.B p
                  (fun i => ((carry G Q₂).adjoint * carry G Q) (bareColumn ρ j t i))
                  (ENNReal.ofReal ((j : ℝ)^(D+d))) := by
  let m₀ := ⌈p⌉₊
  let m₁ := max k (priceDepth (StageIndex n) m₀)
  have hDepth (m : ℕ) : m ≤ priceDepth (StageIndex n) m := Nat.le_add_right _ _
  have hp₀ : p ≤ (m₀ : ℝ) := Nat.le_ceil p
  have hm₁ : priceDepth (StageIndex n) m₀ ≤ m₁ := le_max_right _ _
  have hk₁ : k ≤ m₁ := le_max_left _ _
  obtain ⟨a, ha⟩ := uniform_programmePrices E₀ m₁
  obtain ⟨b, hb⟩ := uniform_programmePrices E₀ m₀
  refine ⟨1 + 2*a + 2*b, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), ha, hb] with j hj hFirst hSecond
  intro r hWait E hD G hG D ρ hIn t
  have hBudget {u : ℕ} (hu : u ≤ D + (1 + 2*a + 2*b)) :
      ENNReal.ofReal ((j : ℝ)^u) ≤ ENNReal.ofReal ((j : ℝ)^(D + (1 + 2*a + 2*b))) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by exact_mod_cast hj) hu)
  have hBare : ColumnGraph r.x E₀.B (priceDepth (StageIndex n) m₁ : ℕ)
      (bareColumn ρ j t) (ENNReal.ofReal ((j : ℝ)^(D+1))) :=
    hWait D ρ.vec hIn (c.length * (t + physicalS j))
  have hk : (k : ℝ) ≤ (priceDepth (StageIndex n) m₁ : ℕ) :=
    Nat.cast_le.mpr (hk₁.trans (hDepth m₁))
  refine ⟨(hBare.lower hk).enlarge (hBudget (by omega)), ?_⟩
  intro Q hQ
  have hOpen := hBare.rowPrice_polynomial (hFirst r E hD G hG Q hQ).1
  have hOpenOrder : max p (k : ℝ) ≤ (m₁ : ℝ) :=
    max_le (hp₀.trans (Nat.cast_le.mpr ((hDepth m₀).trans hm₁))) (Nat.cast_le.mpr hk₁)
  refine ⟨(hOpen.lower hOpenOrder).enlarge (hBudget (by omega)), ?_⟩
  intro Q₂ hQ₂
  have hOpenIn := hOpen.lower (Nat.cast_le.mpr hm₁ : (priceDepth (StageIndex n) m₀ : ℕ) ≤ (m₁ : ℝ))
  have hProduct := hOpenIn.rowPrice_polynomial (hSecond r E hD G hG Q₂ hQ₂).2
  exact (hProduct.lower hp₀).enlarge (hBudget (by omega))

end QG.Scalar.Measurements.Laboratory
