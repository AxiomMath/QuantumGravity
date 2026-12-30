import QG.Scalar.Integration.SlowRows.RegisteredSlowActiveOne
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import Mathlib.Data.Fintype.CardEmbedding

/-! Summing over ordered distinct marked legs gives the falling factorial of the annular count. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The number of momenta in the annulus, before casting to the spectral label. -/
def slowActiveCount {n : ℕ} (ann : Set Space3) (k : Shell n) : ℕ :=
  Fintype.card {i : Fin n // k i ∈ ann}

theorem slowActiveCount_eq {n : ℕ} {ann : Set Space3} (ha : MeasurableSet ann) (k : Shell n) :
    (slowActiveCount ann k : ℝ) = (relativeEntry_countBandNumber ann ha).value n k := by
  change (slowActiveCount ann k : ℝ) = ∑ i : Fin n, if k i ∈ ann then 1 else 0
  simp only [slowActiveCount, Fintype.card_subtype, Finset.sum_boole]

private def activeEmbeddings {d n : ℕ} (ann : Set Space3) (p : Modes n) :
    {e : Fin d ↪ Fin n // p ∈ slowActiveEvent ann e} ≃ (Fin d ↪ {i : Fin n // p.1 i ∈ ann}) where
  toFun e := e.1.codRestrict _ e.2
  invFun e := ⟨e.trans (Function.Embedding.subtype _), fun i => (e i).2⟩
  left_inv _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv _ := Function.Embedding.ext fun _ => Subtype.ext rfl

theorem slow_active_sector_sum {d n : ℕ} (ann : Set Space3) (w : Sector n) (p : Modes n) :
    ∑ e : Fin d ↪ Fin n, slowActiveSectorMass ann e w p =
      ((slowActiveCount ann p.1).descFactorial d : ℝ) * ‖w p.1 p.2‖^2 := by
  have hCard := Fintype.card_congr (activeEmbeddings (d := d) ann p)
  rw [Fintype.card_embedding_eq, Fintype.card_fin] at hCard
  change Fintype.card {e : Fin d ↪ Fin n // p ∈ slowActiveEvent ann e} =
    (slowActiveCount ann p.1).descFactorial d at hCard
  calc
    _ = (∑ e : Fin d ↪ Fin n, if p ∈ slowActiveEvent ann e then (1 : ℝ) else 0) *
        ‖w p.1 p.2‖^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : p ∈ slowActiveEvent ann e <;> simp [slowActiveSectorMass, he]
    _ = _ := by
      rw [Finset.sum_boole, ← Fintype.card_subtype, hCard]

/-- The normalization is the number of ordered injections into the full
sector. Symmetry assigns the same mass to every such injection. -/
theorem slow_active_factorial_integral {d m : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) {w : Sector (d+m)} (hw : SymmetricSector w) :
    (((d+m).factorial : ℝ) / m.factorial) *
        (∫ p, slowActiveSectorMass ann (Fin.castAddEmb (n := d) m) w p ∂dm (d+m)) =
      ∫ p : Modes (d+m), ((slowActiveCount ann p.1).descFactorial d : ℝ) *
        ‖w p.1 p.2‖^2 ∂dm (d+m) := by
  have hCard : (Fintype.card (Fin d ↪ Fin (d+m)) : ℝ) = ((d+m).factorial : ℝ) / m.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      eq_div_iff (by positivity), mul_comm]
    exact_mod_cast (show m.factorial * (d+m).descFactorial d = (d+m).factorial from by
      simpa only [Nat.add_sub_cancel_left] using Nat.factorial_mul_descFactorial (Nat.le_add_right d m))
  rw [← hCard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  conv_lhs =>
    enter [2, e]
    rw [slow_active_integrals_eq ann (Fin.castAddEmb m) e hw]
  rw [← integral_finsetSum _ (fun e _ => slowActiveSectorMass_integrable ha e hw)]
  exact integral_congr_ae (ae_of_all _ (slow_active_sector_sum ann w))

end QG.Scalar.Integration.RegisteredSplitting
