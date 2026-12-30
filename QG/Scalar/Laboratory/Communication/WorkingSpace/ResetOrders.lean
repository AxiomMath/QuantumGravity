import QG.Scalar.Laboratory.Communication.Offers.AlignedReset
import QG.Scalar.Laboratory.Communication.WorkingSpace.ResetGraph
import QG.Scalar.Laboratory.Communication.Controllers.UnitFlight

/-! Square-summable graph budgets for the ordinary reset in its actual
occupation enumeration. -/

noncomputable section
open Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Spectral Canonical.InstalledSupply
open AlignedReset

/-- The ordinary reset inherits the graph bounds of the vacuum reset
matrix units, with zero budget on its padded indices. -/
theorem ordinaryReset_listOrders {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} {O : Ordinary A} {m r : ℕ}
    (F : Canonical.Spares.Frame O m) (e : ℕ ≃ Occupations ι m r)
    (E : Spectrum x.H) (hE : E.nonnegative) (hVac : ∀ n : ℕ, E.graphBound (n : ℝ) x.o 1)
    (hQ : PlanePrice.FieldOrders E fun i => w.freeΦ (F.q i))
    (hP : PlanePrice.FieldOrders E fun i => w.freeΦ (F.p i))
    (hUnits : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ OccupationSeries.UnitPrices E F.toColumns m d C) :
    ListOrders E (ordinaryReset F e).vec := by
  intro k
  have hL (i : ι ⊕ Fin m) :
      ladderAt F.toColumns (LinearIsometryEquiv.refl ℂ x.H.E) (w.freeΦ (F.q i)) (w.freeΦ (F.p i)) i :=
    F.ladder i
  obtain ⟨n, _, C, _, hReset⟩ := ResetGraph.reset_orders hE hL hQ hP hUnits k
  obtain ⟨y, hy, _, hSum, _⟩ := hReset x.o 1 (hVac n)
  let I := ordinaryResetIndex e
  let g := Function.extend I (fun a => ‖y a‖) 0
  refine ⟨g, fun j => ?_, ?_⟩
  · by_cases hj : j ∈ range I
    · obtain ⟨a, rfl⟩ := hj
      have hg : g (I a) = ‖y a‖ := I.injective.extend_apply _ _ a
      rw [hg, show I a = e.symm (resetOccupation ι m r a) from rfl, ordinaryReset_vec_at]
      exact ⟨y a, hy a, le_rfl⟩
    · have hg : g j = 0 := Function.extend_apply' (f := I) (fun a => ‖y a‖) 0 j hj
      rw [hg, ordinaryReset_vec_outside F e hj]
      exact ⟨0, graphMem.mpr (E.power k).graph.zero_mem, by simp⟩
  · have hPad : (fun j => ENNReal.ofReal (g j ^ 2)) =
        Function.extend I (fun a => ENNReal.ofReal (‖y a‖ ^ 2)) 0 := by
      funext j
      by_cases hj : j ∈ range I
      · obtain ⟨a, rfl⟩ := hj
        simp only [g, I.injective.extend_apply]
      · simp only [g, Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
          ENNReal.ofReal_zero]
    rw [hPad, tsum_extend_zero I.injective, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hSum]
    exact ENNReal.ofReal_lt_top

/-- Each row price maps square-summable list orders through its actual
operator at the supplied input order. -/
theorem ListOrders.map_rowPrices {H : Hilbert} {E : Spectrum H} {v : ℕ → H.E} {R : Op H}
    (h : ListOrders E v) (hR : ∀ m : ℕ, ∃ (n : ℕ) (C : ℝ), RowPrice E n m C R) :
    ListOrders E (fun j => R (v j)) := by
  intro m
  obtain ⟨n, C, hPrice⟩ := hR m
  obtain ⟨g, hg, hSum⟩ := h n
  refine ⟨fun j => C * g j, fun j => hPrice (hg j), ?_⟩
  simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg C), ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSum

end QG.Scalar.Measurements.Laboratory
