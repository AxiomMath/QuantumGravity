import QG.Scalar.Integration.SlowRows.RegisteredSlowLocalRead
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactLimit
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactSpatial

/-! The normalized contact sum reads back the physical cubic integrand. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private wickVertexCubeEnumeration
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation
open private slow_count_spatial from QG.Scalar.Integration.SlowRows.RegisteredSlowContactSpatial

set_option autoImplicit false

/-- The physical cube label underlying one distinct occupation coordinate. -/
def slowCubeLabel {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N)
    (q : Fin (wickVertexCubeDimension l)) : WickVertexCubeLabel N :=
  ((wickVertexCubeEnumeration l).symm q).val

theorem slowCubeLabel_slot {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N) (q : Fin 3) :
    slowCubeLabel l (wickVertexCubeSlot l q) = l q := by
  simp only [slowCubeLabel, wickVertexCubeSlot, Equiv.symm_apply_apply]

/-- For any finite total prefix on the right sharp annular sector, the sum
of normalized contacts over the distinct removal modes is the spatial
integral of the actual three creators with the corrected diagonal. -/
theorem slow_local_integral {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0)
    {N : ℕ} (C : WickVertexCubeFamily N) (l : Fin 3 → WickVertexCubeLabel N)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ q, ∀ᵐ p ∂volume, p ∉ ann → wickVertexCubeModes C l q p = 0)
    (k M : ℕ) (i j w : Fin (wickVertexCubeDimension l)) (u v : H.E) {r : ℕ}
    (hv : v ∈ orderedLow S r)
    (hAnn : ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)} v = v) :
    let T := wickVertexCubeColumns C l S
    (∑ q : Fin (wickVertexCubeDimension l),
      slowContactForm S ħ (slowMiddle T k M q j w) C (slowCubeLabel l i) (slowCubeLabel l q) u v) =
      (∫ b : Space3, ⟪fieldLocalInput S ħ b u,
        slowThreeCreatorOp T M i j w (slowMiddleDiagonal T k M (fieldLocalInput S ħ b v))⟫_ℂ) /
        ((2 * Real.pi)^3 : ℝ) := by
  intro T
  let R := M+r+3
  let U := fieldLocalInput S ħ
  let e := wickVertexCubeModes C l
  have he (q : Fin (wickVertexCubeDimension l)) : Amplitude (e q) :=
    C.amplitude (slowCubeLabel l q)
  let A (q : Fin (wickVertexCubeDimension l)) := fieldRemove S R (he q)
  let B (q : Fin (wickVertexCubeDimension l)) := slowMiddle T k M q j w
  let F (q : Fin (wickVertexCubeDimension l)) (b : Space3) :=
    ⟪A i (U b u), B q (A q (U b v))⟫_ℂ
  have hRead (q : Fin (wickVertexCubeDimension l)) :
      slowContactForm S ħ (B q) C (slowCubeLabel l i) (slowCubeLabel l q) u v =
        (∫ b, F q b) / ((2 * Real.pi)^3 : ℝ) := by
    unfold slowContactForm
    congr 1
    exact slow_contact_read S hħ (B q)
      (slowMiddle_orderedCount S e he (wickVertexCubeModes_pair C l) k M q j w)
      C (slowCubeLabel l i) (slowCubeLabel l q) (by dsimp only [R]; omega : r+3 ≤ R) u v (Or.inr hv)
  have hInt (q : Fin (wickVertexCubeDimension l)) :
      Integrable (F q) (volume : Measure Space3) :=
    fieldLocalContact_integrable S C (slowCubeLabel l i) (slowCubeLabel l q) hħ R (B q) u v
  have hPoint (b : Space3) :
      (∑ q : Fin (wickVertexCubeDimension l), F q b) =
        ⟪U b u, slowThreeCreatorOp T M i j w (slowMiddleDiagonal T k M (U b v))⟫_ℂ := by
    have hb : ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)} (U b v) = U b v := by
      change ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)}
        (fieldLocalInput S ħ b v) = fieldLocalInput S ħ b v
      rw [fieldLocalInput, slow_count_spatial S hħ ha (-b) M v, hAnn]
    have hLow : U b v ∈ orderedLow S (R-2) :=
      orderedLow_mono S (by dsimp only [R]; omega) (fieldLocalInput_low S hħ b hv)
    have hLocal := slow_middle_local_read S e he (wickVertexCubeModes_pair C l) ha hs k M i j w
      (R := R) (by dsimp only [R]; omega) hLow hb
    change (∑ q : Fin (wickVertexCubeDimension l), (A i).adjoint (B q (A q (U b v)))) =
      slowThreeCreatorOp T M i j w (slowMiddleDiagonal T k M (U b v)) at hLocal
    calc
      _ = ∑ q : Fin (wickVertexCubeDimension l), ⟪U b u, (A i).adjoint (B q (A q (U b v)))⟫_ℂ :=
        Finset.sum_congr rfl fun q _ => ((A i).adjoint_inner_right _ _).symm
      _ = _ := by rw [← inner_sum, hLocal]
  calc
    _ = ∑ q : Fin (wickVertexCubeDimension l), (∫ b, F q b) / ((2 * Real.pi)^3 : ℝ) :=
      Finset.sum_congr rfl fun q _ => hRead q
    _ = (∫ b : Space3, ∑ q : Fin (wickVertexCubeDimension l), F q b) / ((2 * Real.pi)^3 : ℝ) := by
      rw [← Finset.sum_div, integral_finsetSum _ (fun q _ => hInt q)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ hPoint

end QG.Scalar.Integration.RegisteredSplitting
