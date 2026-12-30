import QG.Scalar.Measurements.Stations.Recovery.StationBandLocal
import QG.Scalar.Measurements.Stations.Recovery.StationLocalProduct
import QG.Scalar.Measurements.Stations.Recovery.StationBandCompression

/-! Band products on the occupied writer number columns and the fixed reader stock. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.Stations

open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationEquipmentEntry_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
open private stationLevel_pos from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3600000

private theorem bandPairBasis {H K L : Hilbert} (J : Split H K L) {α β : Type}
    (W : HilbertBasis α ℂ H.E) (R : HilbertBasis β ℂ K.E) :
    ∃ C : HilbertBasis (α × β) ℂ L.E, ∀ p, C p = J.pair (W p.1) (R p.2) := by
  let p (t : α × β) := J.pair (W t.1) (R t.2)
  have hp : Orthonormal ℂ p := by
    rw [orthonormal_iff_ite]
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [p, J.inner, orthonormal_iff_ite.mp W.orthonormal,
      orthonormal_iff_ite.mp R.orthonormal, Prod.mk.injEq]
    by_cases h₁ : a = c <;> by_cases h₂ : b = d <;> simp [h₁, h₂]
  have ht : Total p := pair_total_of_total J (basisTotal W) (basisTotal R)
  have hS : ⊤ ≤ (Submodule.span ℂ (Set.range p)).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp ((totalSpan _).mp ht)).ge
  exact ⟨HilbertBasis.mk hp hS, fun t => congrFun (HilbertBasis.coe_mk hp hS) t⟩

section BandTagRelations

variable {s : ℕ} {ι Key Group Slot : Type}
  (numberBand : ι → Fin s) (flagBand : Key → Fin s) (slotBand : Group → Fin s)

local notation "Tags" => StationBatteryTag ι Key Group Slot

private def matchBand (j : Fin s) (a b : Tags) : Prop :=
  (∀ t, numberBand t = j → a.1.1 t = b.1.1 t) ∧
  (∀ t, flagBand t = j → a.1.2 t = b.1.2 t) ∧
  (∀ t, slotBand t = j → a.2 t = b.2 t)

private theorem matchBand_equivalence (j : Fin s) :
    Equivalence (matchBand numberBand flagBand slotBand j : Tags → Tags → Prop) := by
  constructor
  · intro a
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro a b h
    exact ⟨fun t ht => (h.1 t ht).symm, fun t ht => (h.2.1 t ht).symm,
      fun t ht => (h.2.2 t ht).symm⟩
  · intro a b c h g
    exact ⟨fun t ht => (h.1 t ht).trans (g.1 t ht), fun t ht => (h.2.1 t ht).trans (g.2.1 t ht),
      fun t ht => (h.2.2 t ht).trans (g.2.2 t ht)⟩

private theorem matchBand_separates {a b : Tags}
    (h : ∀ j, matchBand numberBand flagBand slotBand j a b) : a = b :=
  Prod.ext (Prod.ext (funext fun t => (h (numberBand t)).1 t rfl)
    (funext fun t => (h (flagBand t)).2.1 t rfl)) (funext fun t => (h (slotBand t)).2.2 t rfl)

private theorem matchBand_invariant {i j : Fin s} (hji : j ≠ i) (c a b : Tags)
    (hn : ∀ t, numberBand t ≠ i → a.1.1 t = b.1.1 t)
    (hf : ∀ t, flagBand t ≠ i → a.1.2 t = b.1.2 t)
    (hs : ∀ t, slotBand t ≠ i → a.2 t = b.2 t) :
    matchBand numberBand flagBand slotBand j c a ↔ matchBand numberBand flagBand slotBand j c b := by
  have hab : matchBand numberBand flagBand slotBand j a b :=
    ⟨fun t ht => hn t (ht.trans_ne hji), fun t ht => hf t (ht.trans_ne hji),
      fun t ht => hs t (ht.trans_ne hji)⟩
  have he : Equivalence (matchBand numberBand flagBand slotBand j : Tags → Tags → Prop) :=
    matchBand_equivalence numberBand flagBand slotBand j
  exact ⟨fun h => he.trans h hab, fun h => he.trans h (he.symm hab)⟩

end BandTagRelations

private theorem bandEntry_zero {H : Hilbert} {α : Type} (C : HilbertBasis α ℂ H.E)
    (G Q : Op H) (d : α → Prop) (hd : ∀ a, Q (C a) = if d a then C a else 0)
    (h : Commute G Q) {a b : α} (ha : d a) (hb : ¬ d b) : ⟪C a,G (C b)⟫_ℂ = 0 := by
  have hadj : Q.adjoint (C a) = C a := by
    apply eqByTotal (basisTotal C)
    intro t
    rw [ContinuousLinearMap.adjoint_inner_right, hd]
    by_cases ht : d t
    · rw [ite_eq_left ht]
    · have hta : t ≠ a := by
        intro e
        subst t
        exact ht ha
      rw [ite_eq_right ht, inner_zero_left, C.orthonormal.inner_eq_zero hta]
  calc
    _ = ⟪Q.adjoint (C a), G (C b)⟫_ℂ := by rw [hadj]
    _ = ⟪C a, (Q * G) (C b)⟫_ℂ := Q.adjoint_inner_left _ _
    _ = 0 := by
      rw [← h.eq]
      change ⟪C a, G (Q (C b))⟫_ℂ = 0
      rw [hd, ite_eq_right hb, map_zero, inner_zero_right]

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows
local notation "WT" => StationBatteryTag k.Ports (Key k) (Fin k.s) Unit
local notation "RT" => StationBatteryTag A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

/-- The local tests determine the individual and product entries on the occupied stock. -/
theorem bandEntries (y : B.idle.E) (hy : ‖y‖ = 1) (F : Fin k.s → Op B.rest)
    (h : ∀ j, B.BandLocal j (F j))
    (f : Fin k.s → StationBandPattern k → StationBandPattern k → ℂ)
    (hdiag : ∀ j a b, (∀ i, i ≠ j → a i = b i) →
      ⟪B.bandInput y a,F j (B.bandInput y b)⟫_ℂ = f j (a j) (b j)) :
    (∀ j a b, ⟪B.bandInput y a,F j (B.bandInput y b)⟫_ℂ =
      if ∀ i, i ≠ j → a i = b i then f j (a j) (b j) else 0) ∧
    ∀ a b, ⟪B.bandInput y a,
      ((Finset.univ : Finset (Fin k.s)).toList.map F).prod (B.bandInput y b)⟫_ℂ =
        ∏ j, f j (a j) (b j) := by
  let WB := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit
  let RB := stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
  obtain ⟨basis, hbasis⟩ := bandPairBasis B.X WB RB
  let wMatch : Fin k.s → WT → WT → Prop :=
    matchBand (fun t : k.Ports => t.2.1) (fun t : Key k => t.1) (id : Fin k.s → Fin k.s)
  let rMatch : Fin k.s → RT → RT → Prop :=
    matchBand (fun t : A.layout.Ports => t.2.1) (fun t : A.layout.Keys => t.1) (fun t : Row => t.1)
  let same (j : Fin k.s) (a b : WT × RT) : Prop := wMatch j a.1 b.1 ∧ rMatch j a.2 b.2
  have hW (j : Fin k.s) : Equivalence (wMatch j : WT → WT → Prop) :=
    matchBand_equivalence _ _ _ j
  have hR (j : Fin k.s) : Equivalence (rMatch j : RT → RT → Prop) :=
    matchBand_equivalence _ _ _ j
  have he (j : Fin k.s) : Equivalence (same j) :=
    ⟨fun a => ⟨(hW j).refl a.1, (hR j).refl a.2⟩,
      fun h => ⟨(hW j).symm h.1, (hR j).symm h.2⟩,
      fun h g => ⟨(hW j).trans h.1 g.1, (hR j).trans h.2 g.2⟩⟩
  have hsep (a b : WT × RT) (h : ∀ j, same j a b) : a = b :=
    Prod.ext (matchBand_separates _ _ _ fun j => (h j).1)
      (matchBand_separates _ _ _ fun j => (h j).2)
  let label (a : Fin k.s → StationBandPattern k) : WT × RT :=
    (((stationBandNumber k a,fun _ => true),B.writer.nominal),
      ((0,fun _ => true),B.reader.nominal))
  have heq (j : Fin k.s) (a b : Fin k.s → StationBandPattern k) :
      same j (label a) (label b) ↔ a j = b j := by
    constructor
    · intro h
      funext p
      apply Fin.ext
      have hp := h.1.1 (p.1,j,p.2.2) rfl
      have hsite : (p.1,(0 : Fin 1),p.2.2) = p :=
        Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)
      change k.level * (a j (p.1,0,p.2.2)).val = k.level * (b j (p.1,0,p.2.2)).val at hp
      rw [hsite] at hp
      exact Nat.eq_of_mul_eq_mul_left (stationLevel_pos k) hp
    · intro h
      refine ⟨⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩, (hR j).refl _⟩
      intro p hp
      change p.2.1 = j at hp
      simp only [label, stationBandNumber, hp, h]
  let J := pairWith B.U y
  let G (j : Fin k.s) := sandwich J (F j)
  have hInput (a : Fin k.s → StationBandPattern k) : J (basis (label a)) = B.bandInput y a := by
    rw [hbasis]
    rfl
  have hEntry (j : Fin k.s) (a b : Fin k.s → StationBandPattern k) :
      ⟪basis (label a), G j (basis (label b))⟫_ℂ =
        ⟪B.bandInput y a, F j (B.bandInput y b)⟫_ℂ := by
    change ⟪basis (label a), sandwich J (F j) (basis (label b))⟫_ℂ = _
    rw [sandwichEntry, hInput, hInput]
  have hCompress {i : Fin k.s} {Q : Op B.stock} (hc : Commute (F i) (B.U.left.pull Q)) :
      Commute (G i) Q :=
    stationEquipmentEntry_commute (Records.swapLegs B.U) hc y y
  have hoff (i j : Fin k.s) (hij : i ≠ j) (a b : WT × RT) (hab : ¬ same j a b) :
      ⟪basis a, G i (basis b)⟫_ℂ = 0 := by
    by_cases hw : wMatch j a.1 b.1
    · have hr : ¬ rMatch j a.2 b.2 := fun hr => hab ⟨hw, hr⟩
      let p := rMatch j a.2
      have hc := (h i).2.2.1 p (fun a b hn hf hs =>
        matchBand_invariant _ _ _ hij.symm _ a b hn hf hs)
      have hQ (t : WT × RT) :
          B.X.right.pull (stationTagTest p) (basis t) =
            if p t.2 then basis t else 0 := by
        rw [hbasis, B.X.second, stationTagTest_apply]
        split
        · rfl
        · exact (pairWith (Records.swapLegs B.X) (WB t.1)).map_zero
      exact bandEntry_zero basis (G i) _ (fun t => p t.2) hQ (hCompress hc) ((hR j).refl _) hr
    · let p := wMatch j a.1
      have hc := (h i).2.1 p (fun a b hn hf hs =>
        matchBand_invariant _ _ _ hij.symm _ a b hn hf hs)
      have hQ (t : WT × RT) :
          B.X.left.pull (stationTagTest p) (basis t) =
            if p t.1 then basis t else 0 := by
        rw [hbasis, B.X.first, stationTagTest_apply]
        split
        · rfl
        · exact (pairWith B.X (RB t.2)).map_zero
      exact bandEntry_zero basis (G i) _ (fun t => p t.1) hQ (hCompress hc) ((hW j).refl _) hw
  have hJ (v : B.stock.E) : J.adjoint (J v) = v := by
    change (pairWith B.U y).adjoint (B.U.pair v y) = v
    rw [Records.pairWith_adjoint, inner_self_eq_norm_sq_to_K, hy]
    simp
  have hPreserves (j : Fin k.s) (v : B.stock.E) : F j (J v) = J (G j v) := by
    let Q := B.U.right.pull (outer y y)
    have hQ : Q = J.comp J.adjoint := Records.right_outer B.U y y
    have hComm := DFunLike.congr_fun ((h j).1 (outer y y)).eq (J v)
    change F j (Q (J v)) = Q (F j (J v)) at hComm
    rw [hQ, ContinuousLinearMap.comp_apply, hJ] at hComm
    exact hComm
  have hProd (l : List (Fin k.s)) (v : B.stock.E) :
      (l.map F).prod (J v) = J ((l.map G).prod v) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hPreserves]
  constructor
  · intro j a b
    by_cases hab : ∀ i, i ≠ j → a i = b i
    · rw [ite_eq_left hab, hdiag j a b hab]
    · push Not at hab
      obtain ⟨i, hi, hne⟩ := hab
      rw [ite_eq_right (fun h => hne (h i hi)), ← hEntry]
      exact hoff j i hi.symm _ _ (fun h => hne ((heq i a b).mp h))
  · have hStock := stationLocalProduct basis same he hsep label heq G f hoff
      (fun j a b hab => (hEntry j a b).trans (hdiag j a b hab))
    intro a b
    rw [← hInput a, ← hInput b, hProd]
    have hInner (v w : B.stock.E) : ⟪J v, J w⟫_ℂ = ⟪v,w⟫_ℂ := by
      change ⟪B.U.pair v y, B.U.pair w y⟫_ℂ = _
      rw [B.U.inner, inner_self_eq_norm_sq_to_K, hy]
      simp
    rw [hInner]
    exact hStock a b

end StationSharpRows

end QG.Scalar.Measurements.Stations
