import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitContinuationBudget
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedSignedBudget

/-! The original registered visit coefficient has one squared-norm budget. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live places)
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryPlaces_unique_norm)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalVisitCoefficientBudget

open private Joint ContinuedSquare coefficientMap coefficientMap_ae continuedMap transformMap
  packed_key_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private slotEquiv from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open PhysicalPackedCoefficientSynthesis (synthesis_memLp)
open PhysicalStationaryOpening (Family)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius}
  {p : Body.Calibration b} (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot
local notation "P" => A.table.atKey key

private theorem coefficient_le (v : x.H.E) (z : Slot)
    (h : ContinuedSquare G z) :
    ‖registeredStationaryCoefficient A key G z v‖ ^ 2 ≤
      ∑ e, ‖continuedMap G z h e v‖ ^ 2 := by
  let l := late A.charts A.floor key
  let hk := PhysicalOpeningContinuation.packed_key_memLp A.charts A.copy l (A.atKey key)
  let R (e : PartnerFrame.Signs) : Joint P := transformMap G (continuedMap G z h e v)
  have hpos (j : Fin (P).packed.n) : ∀ᵐ ζ ∂volume, ζ ∉ Ioi (0 : ℝ) → (P).packed.key j ζ = 0 := by
    have hBand := packed_key_support A.charts A.copy l (A.atKey key) j
    have hM := PackedRadialBins.reserve_pos ((A.charts.dyad l.val.val.1 l.property).margin ⟨l.val,rfl⟩)
    filter_upwards [hBand] with ζ hz hout
    exact hz (fun hζ => hout ((half_pos hM).trans_le hζ.1))
  have he : registeredStationaryCoefficient A key G z v =
      (synthesis_memLp P z (fun e => Lp.memLp (R e)) hk).toLp
        (PhysicalPackedCoefficientSynthesis.synthesis P z fun e => R e) := by
    change coefficientMap G z h hk v = _
    apply Lp.ext
    exact (coefficientMap_ae G z h hk v).trans
      ((synthesis_memLp P z (fun e => Lp.memLp (R e)) hk).coeFn_toLp.symm)
  rw [he]
  simpa only [R, PhysicalVisitContinuationBudget.transform_norm] using
    PhysicalPackedSignedBudget.synthesis_norm_sq_le P z R hk hpos

private theorem sum_signs {ι κ : Type*} [Fintype ι] (S : ι → Finset κ)
    (C : ι → κ → PartnerFrame.Signs → ℝ) :
    (∑ i, ∑ a ∈ S i, ∑ e, C i a e) = ∑ e, ∑ i, ∑ a ∈ S i, C i a e := by
  calc
    _ = ∑ i, ∑ e, ∑ a ∈ S i, C i a e :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The total registered coefficient spends the input norm once across
all signs and all finite resident and departed slot collections. -/
theorem finite_slot_norm_sq_le (v : x.H.E) (S : Fin 2 → Finset (ℕ × ℕ))
    (D : Fin 3 → Finset (Option ℕ)) :
    (∑ i : Fin 2, ∑ a ∈ S i, ‖registeredStationaryCoefficient A key G (.resident i a.1 a.2) v‖ ^ 2) +
      (∑ i : Fin 3, ∑ a ∈ D i, ‖registeredStationaryCoefficient A key G (.departed i a) v‖ ^ 2) ≤
        ‖v‖ ^ 2 := by
  let h (z : Slot) : ContinuedSquare G z := fun u e =>
    PhysicalSignedAdmissionMeasurable.fieldContinued_memLp A.charts A.copy
      (late A.charts A.floor key) (A.atKey key) G u e z
  let C (z : Slot) (e : PartnerFrame.Signs) := ‖continuedMap G z (h z) e v‖ ^ 2
  calc
    _ ≤ (∑ i : Fin 2, ∑ a ∈ S i, ∑ e, C (.resident i a.1 a.2) e) +
        (∑ i : Fin 3, ∑ a ∈ D i, ∑ e, C (.departed i a) e) :=
      add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
        coefficient_le A key G v _ (h _)) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
        coefficient_le A key G v _ (h _))
    _ = ∑ e, ((∑ i : Fin 2, ∑ a ∈ S i, C (.resident i a.1 a.2) e) +
        (∑ i : Fin 3, ∑ a ∈ D i, C (.departed i a) e)) := by
      rw [sum_signs, sum_signs, Finset.sum_add_distrib]
    _ ≤ ∑ _ : PartnerFrame.Signs, (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro e _
      exact PhysicalVisitContinuationBudget.continued_sum_sq_le A key G v e S D (fun z => h z v e)
    _ = _ := by simp [PartnerFrame.Signs]

/-- The literal per-key positive placement is contractive wherever its
installed slot reads realize the coefficient. The bound is uniform
on the entire feed space. -/
theorem placed_norm_le (K : QG.Canonical.BH.IdleLaw.PolygonRead P)
    {v out : x.H.E} (h : places G K v out) : ‖out‖ ≤ ‖v‖ := by
  let U (z : Slot) := ‖registeredStationaryCoefficient A key G z v‖ ^ 2
  have hSum : HasSum U (‖out‖ ^ 2) :=
    (registeredStationaryPlaces_unique_norm A key G K h).2
  have hFin (V : Finset Slot) : (∑ z ∈ V, U z) ≤ ‖v‖ ^ 2 := by
    let S : Finset (ℕ × ℕ) := V.image fun z => match z with
      | .resident _ m k => (m,k)
      | .departed _ _ => (0,0)
    let D : Finset (Option ℕ) := V.image fun z => match z with
      | .resident _ _ _ => none
      | .departed _ a => a
    let R := (Finset.univ : Finset (Fin 2)).product S
    let T := (Finset.univ : Finset (Fin 3)).product D
    have hSub : V ⊆ (R.disjSum T).map slotEquiv.toEmbedding := by
      intro z hz
      cases z with
      | resident i m k =>
          exact Finset.mem_map.mpr ⟨.inl (i,m,k), Finset.inl_mem_disjSum.mpr
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩), rfl⟩
      | departed i a =>
          exact Finset.mem_map.mpr ⟨.inr (i,a), Finset.inr_mem_disjSum.mpr
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩), rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z _ _ => sq_nonneg _)).trans ?_
    rw [Finset.sum_map, Finset.sum_disjSum]
    change (∑ i ∈ R, U (.resident i.1 i.2.1 i.2.2)) + (∑ i ∈ T, U (.departed i.1 i.2)) ≤ _
    change (∑ i ∈ (Finset.univ : Finset (Fin 2)) ×ˢ S, U (.resident i.1 i.2.1 i.2.2)) +
      (∑ i ∈ (Finset.univ : Finset (Fin 3)) ×ˢ D, U (.departed i.1 i.2)) ≤ _
    rw [Finset.sum_product, Finset.sum_product]
    exact finite_slot_norm_sq_le A key G v (fun _ => S) (fun _ => D)
  have hs := (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hFin)
  rw [hSum.tsum_eq] at hs
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hs

end QG.Scalar.Microscopic.PhysicalVisitCoefficientBudget
