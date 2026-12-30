import QG.Scalar.Integration.Shapes.RegisteredShapeRawMoving
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitMovingBudget

/-! One visit budget for the original resident and departed moving reads. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical QG.Recognition
open QG.ScalarModel.BH.IdleLaw (Mesh Gates Walk dimension lastTurn period)
open QG.Scalar.Microscopic (openingTurn)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private adjoints_sq_le from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitMovingBudget
open private free_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private projection_norm_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private slotEquiv from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange

set_option autoImplicit false
set_option maxHeartbeats 500000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
  (T : PartnerWalk.Data Y P) (exit : Option ℕ → Op x.H)

private def rawResidentBody (a : (ℕ × ℕ) × Option D.Index) : Between x.H T.K :=
  if h : 0 < a.1.1 ∧ a.1.2 < dimension d a.1.1 then T.body a.1.1 ⟨a.1.2, h.2⟩ a.2
  else 0

/-- The original moving read as a bounded complex-linear map on the walk carrier. -/
def rawMovingMap (z : Slot) (t : ℝ) (l : Option D.Index) : Between T.K x.H :=
  match z with
  | .resident i m k =>
      (rawResidentBody T ((m, k), l)).adjoint.comp
        (((1 - projector T.empty).comp (T.energy.bounded (forward 1 t))).comp
          (T.turnComponent openingTurn t i))
  | .departed i outcome =>
      if l.isSome then 0
      else ((x.F.free (c.length * t)).comp (exit outcome)).comp
        (∑ j : Fin 2,
          ((Y.emitted.bounded (fun u => lastTurn openingTurn (t / period d) u i j)).comp
            T.empty.toContinuousLinearMap.adjoint).comp (T.turnComponent openingTurn t j))

theorem rawMovingMap_apply (z : Slot) (t : ℝ) (l : Option D.Index) (v : T.K.E) :
    rawMovingMap T exit z t l v = rawMoving T exit z t l v := by
  cases z with
  | resident i m k =>
      by_cases h : 0 < m ∧ k < dimension d m
      · simp only [rawMovingMap, rawResidentBody, rawMoving, dite_eq_left h,
          comp_apply, PartnerWalk.Data.ongoing]
      · simp only [rawMovingMap, rawResidentBody, rawMoving, dite_eq_right h,
          map_zero ContinuousLinearMap.adjoint, comp_apply, zero_apply]
  | departed i outcome =>
      cases l with
      | none =>
          simp only [rawMovingMap, rawMoving, Option.isSome_none, Bool.false_eq_true,
            ite_false, comp_apply, PartnerWalk.Data.lastSector, sum_apply]
      | some l => simp only [rawMovingMap, rawMoving, Option.isSome_some, ite_true, zero_apply]

private theorem rawResidentBody_le (a : (ℕ × ℕ) × Option D.Index) (u : x.H.E) :
    ‖rawResidentBody T a u‖ ≤ ‖u‖ := by
  unfold rawResidentBody
  split
  next h =>
    by_cases hl : PartnerWalk.legal s a.1.1 a.2
    · exact (T.isometry a.1.1 ⟨a.1.2, h.2⟩ a.2 hl u).le
    · rw [T.invalid a.1.1 ⟨a.1.2, h.2⟩ a.2 hl, zero_apply, norm_zero]
      exact norm_nonneg _
  next => simp

private theorem rawResidentBody_apart (a b : (ℕ × ℕ) × Option D.Index) (hne : a ≠ b)
    (u w : x.H.E) : ⟪rawResidentBody T a u, rawResidentBody T b w⟫_ℂ = 0 := by
  unfold rawResidentBody
  split
  next ha =>
    split
    next hb =>
      refine T.separate a.1.1 b.1.1 ⟨a.1.2, ha.2⟩ ⟨b.1.2, hb.2⟩ a.2 b.2 ?_ u w
      intro h
      exact hne (congrArg (fun q : ℕ × ℕ × Option D.Index => ((q.1, q.2.1), q.2.2)) h)
    next => simp
  next => simp

private theorem rawMoving_resident_sq_le (i : Fin 2) (t : ℝ) (S : Finset (ℕ × ℕ)) (v : T.K.E) :
    (∑ a ∈ S, ∑ l, ‖rawMoving T exit (.resident i a.1 a.2) t l v‖ ^ 2) ≤
      ‖T.ongoing openingTurn t i v‖ ^ 2 := by
  let cost (a : (ℕ × ℕ) × Option D.Index) :=
    ‖rawMoving T exit (.resident i a.1.1 a.1.2) t a.2 v‖ ^ 2
  change (∑ a ∈ S, ∑ l, cost (a, l)) ≤ _
  rw [← Finset.sum_product S Finset.univ cost]
  have read (a : (ℕ × ℕ) × Option D.Index) :
      rawMoving T exit (.resident i a.1.1 a.1.2) t a.2 v =
        (rawResidentBody T a).adjoint (T.ongoing openingTurn t i v) := by
    by_cases h : 0 < a.1.1 ∧ a.1.2 < dimension d a.1.1
    · simp only [rawMoving, rawResidentBody, dite_eq_left h]
    · simp only [rawMoving, rawResidentBody, dite_eq_right h, map_zero ContinuousLinearMap.adjoint,
        zero_apply]
  simp_rw [cost, read]
  exact adjoints_sq_le (rawResidentBody T) (rawResidentBody_le T) (rawResidentBody_apart T) _ _

private theorem rawMoving_departed_sq_le (hexit : ∀ i, Body.project (exit i))
    (apart : Pairwise fun i j => exit i * exit j = 0)
    (i : Fin 3) (t : ℝ) (S : Finset (Option ℕ)) (v : T.K.E) :
    (∑ a ∈ S, ∑ l, ‖rawMoving T exit (.departed i a) t l v‖ ^ 2) ≤
      ‖T.lastSector openingTurn t i v‖ ^ 2 := by
  let w := T.lastSector openingTurn t i v
  have hs (a : Option ℕ) :
      (∑ l, ‖rawMoving T exit (.departed i a) t l v‖ ^ 2) =
        ‖x.F.free (c.length * t) (exit a w)‖ ^ 2 := by
    simp [Fintype.sum_option, rawMoving, w]
  simp_rw [hs]
  have hZ (a : Option ℕ) : (exit a).adjoint = exit a := (hexit a).1.adjoint_eq
  have hApart (a b : Option ℕ) (hne : a ≠ b) (u w' : x.H.E) : ⟪exit a u, exit b w'⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hZ]
    change ⟪u, (exit a * exit b) w'⟫_ℂ = 0
    rw [apart hne, zero_apply, inner_zero_right]
  calc
    _ ≤ ∑ a ∈ S, ‖(exit a).adjoint w‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [hZ]
      exact pow_le_pow_left₀ (norm_nonneg _) (free_le _ _) 2
    _ ≤ _ := adjoints_sq_le exit (fun a => projection_norm_le _ (hexit a)) hApart S w

/-- All resident and departed slots and all carried labels spend one joint visit norm. -/
theorem rawMoving_budget (hexit : ∀ i, Body.project (exit i))
    (apart : Pairwise fun i j => exit i * exit j = 0)
    (t : ℝ) (hjoint : ∀ v : T.K.E, (∑ i : Fin 2, ‖T.ongoing openingTurn t i v‖ ^ 2) +
      (∑ i : Fin 3, ‖T.lastSector openingTurn t i v‖ ^ 2) = ‖v‖ ^ 2)
    (U : Finset Slot) (v : T.K.E) : (∑ z ∈ U, ∑ l, ‖rawMoving T exit z t l v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  let resident : Finset (ℕ × ℕ) := U.image fun z => match z with
    | .resident _ m k => (m, k)
    | .departed _ _ => (0, 0)
  let departed : Finset (Option ℕ) := U.image fun z => match z with
    | .resident _ _ _ => none
    | .departed _ a => a
  let R := (Finset.univ : Finset (Fin 2)).product resident
  let A := (Finset.univ : Finset (Fin 3)).product departed
  have hSubset : U ⊆ (R.disjSum A).map slotEquiv.toEmbedding := by
    intro z hz
    cases z with
    | resident i m k =>
        exact Finset.mem_map.mpr ⟨.inl (i, m, k), Finset.inl_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩), rfl⟩
    | departed i a =>
        exact Finset.mem_map.mpr ⟨.inr (i, a), Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩), rfl⟩
  let cost (z : Slot) := ∑ l, ‖rawMoving T exit z t l v‖ ^ 2
  change (∑ z ∈ U, cost z) ≤ ‖v‖ ^ 2
  refine (Finset.sum_le_sum_of_subset_of_nonneg hSubset
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [Finset.sum_map, Finset.sum_disjSum]
  change (∑ a ∈ (Finset.univ : Finset (Fin 2)) ×ˢ resident, cost (.resident a.1 a.2.1 a.2.2)) +
    (∑ a ∈ (Finset.univ : Finset (Fin 3)) ×ˢ departed, cost (.departed a.1 a.2)) ≤ _
  rw [Finset.sum_product, Finset.sum_product]
  exact (add_le_add (Finset.sum_le_sum fun i _ => rawMoving_resident_sq_le T exit i t resident v)
    (Finset.sum_le_sum fun i _ => rawMoving_departed_sq_le T exit hexit apart i t departed v)).trans_eq
      (hjoint v)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
