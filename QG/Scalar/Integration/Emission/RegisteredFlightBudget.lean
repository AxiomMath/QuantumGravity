import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedDyadEvent
import QG.Scalar.Integration.ClockLines.RegisteredLineActive
import QG.Scalar.Integration.Shapes.RegisteredShapeAddresses
import QG.Scalar.Integration.Shapes.RegisteredShapeDemand

/-! The original signed and supplemental Haar charges on the stopped flight keys. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace QG.Scalar.Integration.RegisteredEmission

open RegisteredClockBlocks (LineFlights)
open QG.Scalar.Microscopic.PhysicalStationaryOpening

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {σ : Schedule} {j : ℕ}
    (P : LineFlights x σ)

/-- The mass and delay lattice addresses bound the count on the literal active flight keys. -/
theorem exists_flightKeys (hζ : 0 < σ.ζ j) (hstep : 1 / 2 ≤ σ.ζ j * r j) :
    ∃ inst : Fintype (ShapeGrid.Key P.active j),
      letI := inst
      (Fintype.card (ShapeGrid.Key P.active j) : ℝ) ≤ 16 * r j ^ 2 := by
  apply ShapeGrid.exists_keys σ j P.active hζ hstep
  intro t ht hdyad
  subst j
  exact ⟨P.band ⟨t, ht⟩, P.grid ⟨t, ht⟩⟩

variable [Fintype (ShapeGrid.Key P.active j)]
    {levels : ShapeGrid.Key P.active j → Finset ℕ}
    {dim : ∀ l, levels l → ℕ}
    {κ : ShapeGrid.Key P.active j → Type*} [∀ l, Fintype (κ l)]
    {frame : ShapeGrid.Key P.active j → Measure Mat3}
    {fibre : ShapeGrid.Key P.active j → QG.Scalar.Evaporation.ClockTest → Hilbert}

/-- The original signed event and both early entrance tests fit the ready-stage Haar
budget on the stopped flights. Every menu retains the radius of its own setting. -/
theorem flight_haar_budget (hR : 8 ≤ r j) {q : ℝ} (hq : 5 ≤ q)
    (hcount : (Fintype.card (ShapeGrid.Key P.active j) : ℝ) ≤ 16 * r j ^ 2)
    (menu : ∀ l : ShapeGrid.Key P.active j,
      OriginalMenu (dim l) (r l.val.val.1) (frame l) (fibre l) (κ l))
    (haccuracy : ∀ l, 3 ≤ (menu l).accuracy)
    (width : ShapeGrid.Key P.active j → ℕ)
    (hsize : ∀ l, (Fintype.card (κ l) : ℝ≥0∞) ≤ ENNReal.ofReal (r l.val.val.1) ^ width l)
    (hcost : ∀ l a, (menu l).budget a ≤
      QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal (r l.val.val.1)) (width l) (menu l).accuracy) :
    (∑ l, (menu l).signedRejection) ≤ 1 / 8 ∧
      (∑ l, (((ENNReal.ofReal (r l.val.val.1)) ^ ((menu l).accuracy + 2))⁻¹ +
          (∑ a, (menu l).budget a) + (∑ _ : Bool, ENNReal.ofReal (r l.val.val.1 ^ (-q))))) +
        Measure.pi (fun l => QG.Scalar.Microscopic.mixerTupleHaar (dim l)) (signedDyadEvent menu)ᶜ < 1 := by
  have hr : 0 < r j := by linarith
  have hradius (l : ShapeGrid.Key P.active j) : 2 ≤ ENNReal.ofReal (r l.val.val.1) := by
    rw [l.property]
    exact ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal ((by norm_num : (2 : ℝ) ≤ 8).trans hR)
  have hone (l : ShapeGrid.Key P.active j) : 1 < ENNReal.ofReal (r l.val.val.1) :=
    (by norm_num : (1 : ℝ≥0∞) < 2).trans_le (hradius l)
  have hbase (l : ShapeGrid.Key P.active j) :
      ((ENNReal.ofReal (r l.val.val.1)) ^ ((menu l).accuracy + 2))⁻¹ ≤
        ENNReal.ofReal ((r j ^ 5)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hr _), ENNReal.ofReal_pow hr.le]
    apply ENNReal.inv_le_inv.mpr
    calc
      _ = ENNReal.ofReal (r l.val.val.1) ^ 5 := by rw [l.property]
      _ ≤ _ := pow_le_pow_right₀ (hone l).le (by have := haccuracy l; omega)
  have hsup (l : ShapeGrid.Key P.active j) :
      (∑ a, (menu l).budget a) ≤ ENNReal.ofReal ((r j ^ 5)⁻¹) := by
    exact (Finset.sum_le_sum fun a _ => hcost l a).trans
      ((QG.Scalar.Evaporation.sum_selectionAllowance _ (hone l) ENNReal.ofReal_ne_top _ _ (hsize l)).trans (hbase l))
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hR 3
  have hsum : (∑ _ : ShapeGrid.Key P.active j, ENNReal.ofReal ((r j ^ 5)⁻¹)) ≤
      ENNReal.ofReal (1 / 32) := by
    calc
      _ = ENNReal.ofReal ((Fintype.card (ShapeGrid.Key P.active j) : ℝ) * (r j ^ 5)⁻¹) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        calc
          _ ≤ 16 * r j ^ 2 * (r j ^ 5)⁻¹ := mul_le_mul_of_nonneg_right hcount (by positivity)
          _ = 16 / r j ^ 3 := by field_simp
          _ ≤ _ := (div_le_iff₀ (pow_pos hr _)).mpr (by linarith))
  have hsupplement := (Finset.sum_le_sum fun l _ => hsup l).trans hsum
  have hsigned : (∑ l, (menu l).signedRejection) ≤ 1 / 8 := by
    simp only [OriginalMenu.signedRejection, Finset.sum_add_distrib]
    refine (add_le_add ((Finset.sum_le_sum fun l _ => hbase l).trans hsum) hsupplement).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hextra : (∑ l, ∑ a, (menu l).budget a) ≤ 1 / 2 := by
    refine hsupplement.trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨hsigned, ?_⟩
  simpa only [show ∀ l : ShapeGrid.Key P.active j, l.val.val.1 = j from fun l => l.property] using
    dyad_haar_budget hR hq hcount (fun l => (menu l).accuracy) haccuracy
      (fun l => ∑ a, (menu l).budget a) hextra _
      (measure_signedDyadEvent_compl_le_quarter menu hradius hsigned)

end QG.Scalar.Integration.RegisteredEmission
