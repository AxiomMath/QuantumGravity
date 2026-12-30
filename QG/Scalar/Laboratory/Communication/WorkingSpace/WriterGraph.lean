import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationLoad

/-! Common energy graph bounds for both directions of the original
occupation writers. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory.WriterGraph

open ScalarModel ScalarModel.Lab Canonical.Timing QG.Scalar.Laboratory
open OccupationSeries

variable {ι : Type} [Fintype ι] {H : Hilbert}

def factor (ι : Type) [Fintype ι] (d : ℕ) : ℝ :=
  growth ι ^ d * ∑' a : ι → ℕ, decay a

theorem factor_ge_one (d : ℕ) : 1 ≤ factor ι d := by
  have hSum := decay_summable.le_tsum (0 : ι → ℕ) (fun a _ => decay_nonneg a)
  have hZero : decay (0 : ι → ℕ) = 1 := by simp [decay]
  rw [hZero] at hSum
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ growth_ge_one) hSum

def Supported (D : Columns H (ι → ℕ)) (W : Op H) : Prop :=
  ∃ f : (ι → ℕ) → ι → ℕ, WeightControlled f ∧ ∀ a u, W (D.V a u) = D.V (f a) u

variable {E : Spectrum H} {D : Columns H (ι → ℕ)} {m d : ℕ}
  {C B : ℝ} {v z : H.E} {W : Op H}

/-- The constant depends only on the number of axes and the elementary
price exponent. Both series use the same summable majorant. -/
theorem graph_bounds (hC : 0 ≤ C) (hUnits : UnitPrices E D m d C)
    (hz : E.graphBound m z B) (hDamp : Damped D d v z) (hW : Supported D W) :
    E.graphBound m (W v) (factor ι d * (C * B)) ∧
      E.graphBound m (W.adjoint v) (factor ι d * (C * B)) := by
  obtain ⟨f, hf, hAction⟩ := hW
  obtain ⟨hFor, hAdj⟩ := writer_hasSum D W f hAction v
  let A := growth ι ^ d * (C * B)
  have hA : 0 ≤ A :=
    mul_nonneg (pow_nonneg (zero_le_one.trans growth_ge_one) _) (mul_nonneg hC (PlanePrice.bound_nonneg hz))
  have hBound {g : (ι → ℕ) → H.E} {u : H.E} (hs : HasSum g u)
      (hg : ∀ a, E.graphBound m (g a) (A * decay a)) :
      E.graphBound m u (factor ι d * (C * B)) := by
    have hb := graph_bound_of_hasSum hs (decay_summable.mul_left A) hg
    rw [tsum_mul_left] at hb
    convert hb using 1
    unfold factor A
    ring
  refine ⟨hBound hFor (fun a => term_price hC hUnits hz hDamp (hf a).2),
    hBound hAdj (fun a => ?_)⟩
  have hGrowth : wt a ≤ growth ι * wt (f a) :=
    (hf a).1.trans (le_mul_of_one_le_left (wt_pos (f a)).le growth_ge_one)
  exact PlanePrice.bound_enlarge (term_price hC hUnits hz hDamp hGrowth)
    (mul_le_mul_of_nonneg_left (decay_anti (hf a).1) hA)

theorem pressed_supported (D : Columns H (ι → ℕ)) (I : Rails ι) (hI : live I)
    (l : Lab.Letter) : Supported D (labPressedWriter D I hI l).toContinuousLinearMap :=
  ⟨pressed I l, pressed_weight I hI l, labPressedWriter_apply D I hI l⟩

theorem record_supported (D : Columns H (ι → ℕ)) (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) (f : Flag) :
    Supported D (labRecordWriter D W last hW f).toContinuousLinearMap :=
  ⟨loadRecord W last f, loadRecord_weight W last hW f, labRecordWriter_apply D W last hW f⟩

variable {c : Constants} {x : Realized c} {E : Spectrum x.H}
  {D : Columns x.H (ι → ℕ)} {Q P : ι → Spectrum x.H}

open Canonical.InstalledSupply

/-- Shared prices and one shared input order for any family of supported
writers, in particular all pressed and record writers on these columns. -/
theorem rowOrders (hE : E.nonnegative)
    (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    (hQ : PlanePrice.FieldOrders E Q) (hP : PlanePrice.FieldOrders E P)
    (hUnits : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ UnitPrices E D m d C)
    {V : Set (Op x.H)} (hV : ∀ W ∈ V, Supported D W) : RowOrders E V := by
  intro m
  obtain ⟨d, C, hC, hU⟩ := hUnits m
  obtain ⟨n, hn, B, hB, hDamp⟩ := PlaneDamping.power_price D hE hL hQ hP m (dampingOrder ι d)
  refine ⟨n, hn, factor ι d * (C * B),
    one_le_mul_of_one_le_of_one_le (factor_ge_one d) (one_le_mul_of_one_le_of_one_le hC hB), ?_⟩
  intro W hW
  have hBounds (v : x.H.E) (b : ℝ) (hv : E.graphBound n v b) :
      E.graphBound m (W v) ((factor ι d * (C * B)) * b) ∧
        E.graphBound m (W.adjoint v) ((factor ι d * (C * B)) * b) := by
    obtain ⟨z, hz, hCoeff⟩ := hDamp v b hv
    simpa only [mul_assoc] using graph_bounds (zero_le_one.trans hC) hU hz hCoeff (hV W hW)
  exact ⟨fun {v b} hv => (hBounds v b hv).1, fun {v b} hv => (hBounds v b hv).2⟩

end QG.Scalar.Measurements.Laboratory.WriterGraph
