import QG.Canonical.BlackHoles.EmissionRest
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFeedProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut

/-! The literal upper residual bands on the original continued field. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Feed)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalHighRest

open LargeBodyReads (Separation FillingTest HardTest PartnerTest)
open BodyPlacement (bandLegs bandMomentum markerBand nearestScale partnerBand)
open BandFockProduct (SplitTest InRegion join join_coherent join_support eq_of_coherent)
open private region region_measurable fully_in outside soft_region hard_region partner_region
  join_union hardMeas partnerMeas from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {s : IdleLaw.Setting} {m e τ C : ℝ}

private abbrev bands (s : IdleLaw.Setting) (m C : ℝ) : Fin 4 → Set ℝ :=
  ![Body.filling (nearestScale m), markerBand (nearestScale m), Body.hardBand m, partnerBand s C]

private theorem band_separation (D : Separation s m C) :
    Pairwise (fun i j => Disjoint (bands s m C i) (bands s m C j)) := by
  have h02 : Disjoint (Body.filling (nearestScale m)) (Body.hardBand m) :=
    D.soft_hard.mono_left subset_union_left
  have h03 : Disjoint (Body.filling (nearestScale m)) (partnerBand s C) :=
    D.soft_partner.mono_left subset_union_left
  have h12 : Disjoint (markerBand (nearestScale m)) (Body.hardBand m) :=
    D.soft_hard.mono_left subset_union_right
  have h13 : Disjoint (markerBand (nearestScale m)) (partnerBand s C) :=
    D.soft_partner.mono_left subset_union_right
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact D.fill_marker
    | exact D.fill_marker.symm
    | exact h02
    | exact h02.symm
    | exact h03
    | exact h03.symm
    | exact h12
    | exact h12.symm
    | exact h13
    | exact h13.symm
    | exact D.hard_partner
    | exact D.hard_partner.symm

private abbrev travelTest (c : Constants) (s : IdleLaw.Setting) (m C : ℝ)
    (n : ℕ) (k : Shell n) (_ : Spins n) : Prop :=
  (n : ℝ) ≤ r s.1^4 ∧ Body.energy c k ≤ 6*r s.1 ∧
    (∀ j, frequency c (k j) ≤ C*r s.1^(-9/10:ℝ)) ∧
    ∀ j, frequency c (k j) ∉ BodyPlacement.occupiedBands s m C

private theorem bandLegs_map {n l : ℕ} (k : Shell n) (E : Fin l ↪ Fin n) (I : Set ℝ)
    (h : ∀ j, frequency c (k j) ∈ I → ∃ i, E i = j) :
    bandLegs c k I = (bandLegs c (k ∘ E) I).map E := by
  ext j
  simp only [bandLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.comp_apply]
  exact ⟨fun hj => let ⟨i, hi⟩ := h j hj; ⟨i, hi ▸ hj, hi⟩,
    fun ⟨i, hi, he⟩ => he ▸ hi⟩

private theorem bandSum_map {n l : ℕ} {k : Shell n} (E : Fin l ↪ Fin n) {I : Set ℝ}
    (h : bandLegs c k I = (bandLegs c (k ∘ E) I).map E) :
    Body.bandSum c k I = Body.bandSum c (k ∘ E) I := by
  simp only [Body.bandSum, ← Finset.sum_filter]
  change (∑ j ∈ bandLegs c k I, frequency c (k j)) = _
  rw [h, Finset.sum_map]
  rfl

private theorem bandMomentum_map {n l : ℕ} {k : Shell n} (E : Fin l ↪ Fin n) {I : Set ℝ}
    (h : bandLegs c k I = (bandLegs c (k ∘ E) I).map E) :
    bandMomentum c k I = bandMomentum c (k ∘ E) I := by
  simp only [bandMomentum, h, Finset.sum_map, Function.comp_apply]

private theorem bandLegs_full {n : ℕ} {k : Shell n} {I : Set ℝ}
    (h : ∀ j, frequency c (k j) ∈ I) : bandLegs c k I = Finset.univ := by
  simp [bandLegs, h]

private theorem read_high (D : Separation s m C) (hm : threshold s < m)
    {n : ℕ} {k : Shell n} {σ : Spins n}
    (h : SplitTest
      (SplitTest (SplitTest (FillingTest c p m τ C) (HardTest c m τ C))
        (PartnerTest c s e m τ C)) (travelTest c s m C) n k σ) :
    EmissionRest.High c p s e m τ C k σ := by
  obtain ⟨u, t, et, ⟨w, o, eo, ⟨l, a, ea, hL, hA⟩, hO⟩, hT⟩ := h
  let E := (Equiv.sumCongr ((Equiv.sumCongr ea (Equiv.refl (Fin o))).trans eo)
    (Equiv.refl (Fin t))).trans et
  let jL : Fin l ↪ Fin n := ⟨fun j => E (.inl (.inl (.inl j))), fun _ _ h => by
    simpa using E.injective h⟩
  let jA : Fin a ↪ Fin n := ⟨fun j => E (.inl (.inl (.inr j))), fun _ _ h => by
    simpa using E.injective h⟩
  let jO : Fin o ↪ Fin n := ⟨fun j => E (.inl (.inr j)), fun _ _ h => by
    simpa using E.injective h⟩
  let jT : Fin t ↪ Fin n := ⟨fun j => E (.inr j), fun _ _ h => by
    simpa using E.injective h⟩
  let F := bands s m C 0
  let M := bands s m C 1
  let A := bands s m C 2
  let O := bands s m C 3
  let L : Shell l := k ∘ jL
  let K : Shell a := k ∘ jA
  let P : Shell o := k ∘ jO
  let T : Shell t := k ∘ jT
  change FillingTest c p m τ C l L (σ ∘ jL) at hL
  change HardTest c m τ C a K (σ ∘ jA) at hA
  change PartnerTest c s e m τ C o P (σ ∘ jO) at hO
  change travelTest c s m C t T (σ ∘ jT) at hT
  obtain ⟨hl, hmarkers, hlCount, hlMark, hlFill⟩ := hL
  obtain ⟨haCount, ha, haPrice⟩ := hA
  obtain ⟨hoCount, ho, hoPrice⟩ := hO
  obtain ⟨htCount, htPrice, htLeg, htBands⟩ := hT
  have occupied (i : Fin 4) : bands s m C i ⊆ BodyPlacement.occupiedBands s m C := by
    rw [BodyPlacement.occupiedBands, ite_eq_left hm]
    fin_cases i
    · exact fun _ hh => Or.inl (Or.inl (Or.inl hh))
    · exact fun _ hh => Or.inl (Or.inl (Or.inr hh))
    · exact fun _ hh => Or.inl (Or.inr hh)
    · exact fun _ hh => Or.inr hh
  have baway (i j : Fin 4) (hij : i ≠ j) {z : ℝ} (hz : z ∈ bands s m C i) :
      z ∉ bands s m C j :=
    Set.disjoint_left.mp (band_separation D hij) hz
  have hF : bandLegs c k F = (bandLegs c L F).map jL := by
    apply bandLegs_map
    intro j hj
    obtain ⟨(((i | i) | i) | i), rfl⟩ := E.surjective j
    · exact ⟨i, rfl⟩
    · exact (baway 2 0 (by decide) (ha i).2 hj).elim
    · exact (baway 3 0 (by decide) (ho i).2 hj).elim
    · exact (htBands i (occupied 0 hj)).elim
  have hM : bandLegs c k M = (bandLegs c L M).map jL := by
    apply bandLegs_map
    intro j hj
    obtain ⟨(((i | i) | i) | i), rfl⟩ := E.surjective j
    · exact ⟨i, rfl⟩
    · exact (baway 2 1 (by decide) (ha i).2 hj).elim
    · exact (baway 3 1 (by decide) (ho i).2 hj).elim
    · exact (htBands i (occupied 1 hj)).elim
  have hA : bandLegs c k A = (bandLegs c K A).map jA := by
    apply bandLegs_map
    intro j hj
    obtain ⟨(((i | i) | i) | i), rfl⟩ := E.surjective j
    · exact ((hl i).elim (fun hz => baway 0 2 (by decide) hz hj)
        (fun hz => baway 1 2 (by decide) hz.1 hj)).elim
    · exact ⟨i, rfl⟩
    · exact (baway 3 2 (by decide) (ho i).2 hj).elim
    · exact (htBands i (occupied 2 hj)).elim
  have hO : bandLegs c k O = (bandLegs c P O).map jO := by
    apply bandLegs_map
    intro j hj
    obtain ⟨(((i | i) | i) | i), rfl⟩ := E.surjective j
    · exact ((hl i).elim (fun hz => baway 0 3 (by decide) hz hj)
        (fun hz => baway 1 3 (by decide) hz.1 hj)).elim
    · exact (baway 2 3 (by decide) (ha i).2 hj).elim
    · exact ⟨i, rfl⟩
    · exact (htBands i (occupied 3 hj)).elim
  have hunion : bandLegs c k F ∪ bandLegs c k M = Finset.univ.map jL := by
    rw [hF, hM, ← Finset.map_union]
    congr 1
    ext i
    simp only [Finset.mem_union, bandLegs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hl i).imp id And.left
  have hTravel : (bandLegs c k F ∪ bandLegs c k M ∪ bandLegs c k A ∪ bandLegs c k O)ᶜ =
      Finset.univ.map jT := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_union, bandLegs, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_map]
    obtain ⟨(((i | i) | i) | i), rfl⟩ := E.surjective j
    · constructor
      · exact fun h => (h (Or.inl (Or.inl ((hl i).imp id And.left)))).elim
      · rintro ⟨j, hj⟩
        exact (Sum.inr_ne_inl (E.injective hj)).elim
    · constructor
      · exact fun h => (h (Or.inl (Or.inr (ha i).2))).elim
      · rintro ⟨j, hj⟩
        exact (Sum.inr_ne_inl (E.injective hj)).elim
    · constructor
      · exact fun h => (h (Or.inr (ho i).2)).elim
      · rintro ⟨j, hj⟩
        exact (Sum.inr_ne_inl (E.injective hj)).elim
    · refine ⟨fun _ => ⟨i, rfl⟩, fun _ h => ?_⟩
      exact h.elim (fun h => h.elim (fun h => h.elim
        (fun hz => htBands i (occupied 0 hz)) (fun hz => htBands i (occupied 1 hz)))
        (fun hz => htBands i (occupied 2 hz))) (fun hz => htBands i (occupied 3 hz))
  have hAside : bandLegs c K A = Finset.univ := bandLegs_full (fun i => (ha i).2)
  have hOside : bandLegs c P O = Finset.univ := bandLegs_full (fun i => (ho i).2)
  have hAK : Body.bandSum c K A = Body.energy c K := by
    have hmem (i : Fin a) : frequency c (K i) ∈ A := (ha i).2
    simp [Body.bandSum, Body.energy, hmem]
  have hOP : Body.bandSum c P O = Body.energy c P := by
    have hmem (i : Fin o) : frequency c (P i) ∈ O := (ho i).2
    simp [Body.bandSum, Body.energy, hmem]
  change Pairwise (fun i j => Disjoint (bandLegs c k (bands s m C i))
      (bandLegs c k (bands s m C j))) ∧
    (∀ j ∈ bandLegs c k M ∪ bandLegs c k A ∪ bandLegs c k O, σ j = sc) ∧
    (bandLegs c k A).card = 8 ∧
    ((bandLegs c k O).card = 6 ∨ (bandLegs c k O).card = 7) ∧
    ((bandLegs c k M).card = 3 ∨ (bandLegs c k M).card = 6) ∧
    ((bandLegs c k F ∪ bandLegs c k M).card : ℝ) ≤ C*m^2 ∧
    |Body.bandSum c k A - m| + ‖bandMomentum c k A‖ ≤ C*m^(-1+τ) ∧
    |Body.bandSum c k O - e| + ‖bandMomentum c k O‖ ≤ C*m^(-1+τ) ∧
    ‖bandMomentum c k M‖ ≤ C*(nearestScale m)^(-1+τ) ∧
    ‖bandMomentum c k F‖ +
      |Body.bandSum c k F - (m/Body.kappa p true)^(8/3:ℝ)/nearestScale m| ≤ C*m^(-1+2*τ) ∧
    (((bandLegs c k F ∪ bandLegs c k M ∪ bandLegs c k A ∪ bandLegs c k O)ᶜ).card : ℝ) ≤ r s.1^4 ∧
    (∑ i ∈ (bandLegs c k F ∪ bandLegs c k M ∪ bandLegs c k A ∪ bandLegs c k O)ᶜ,
      frequency c (k i)) ≤ 6*r s.1 ∧
    ∀ i ∈ (bandLegs c k F ∪ bandLegs c k M ∪ bandLegs c k A ∪ bandLegs c k O)ᶜ,
      frequency c (k i) ≤ C*r s.1^(-9/10:ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [Finset.disjoint_left, bandLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ hi hj => baway i j hij hi hj
  · intro j hj
    rw [hM, hA, hO] at hj
    simp only [Finset.mem_union, Finset.mem_map] at hj
    rcases hj with (⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · have hi' : frequency c (L i) ∈ M := (Finset.mem_filter.mp hi).2
      exact ((hl i).resolve_left (fun h => baway 0 1 (by decide) h hi')).2
    · exact (ha i).1
    · exact (ho i).1
  · simpa only [hA, hAside, Finset.card_map, Finset.card_univ, Fintype.card_fin] using haCount
  · simpa only [hO, hOside, Finset.card_map, Finset.card_univ, Fintype.card_fin] using hoCount
  · rw [hM, Finset.card_map]; exact hmarkers
  · simpa only [hunion, Finset.card_map, Finset.card_univ, Fintype.card_fin] using hlCount
  · rwa [bandSum_map jA hA, hAK, bandMomentum_map jA hA, bandMomentum, hAside]
  · rwa [bandSum_map jO hO, hOP, bandMomentum_map jO hO, bandMomentum, hOside]
  · rwa [bandMomentum_map jL hM]
  · rwa [bandMomentum_map jL hF, bandSum_map jL hF]
  · simpa only [hTravel, Finset.card_map, Finset.card_univ, Fintype.card_fin] using htCount
  · rw [hTravel, Finset.sum_map]; exact htPrice
  · rw [hTravel]
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact htLeg i


section Feed

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {P : Opening B s}
variable (G : Feed p P)

private theorem stored_high (a : Fin 2) {j : ℕ} (k : Fin (dimension P.d j))
    (hj : 0 < j) (hh : threshold s < mass s j)
    (D : Separation s (mass s j) G.bodies.C) (l : P.partnerFrame.Index) (v : x.H.E) :
    BodyPlacement.Supported x (G.stored (.resident a j k.val) l v) (fun _ k σ =>
      EmissionRest.High c p s P.d.partner (mass s j) G.bodies.τ G.bodies.C k σ) := by
  let L := G.bodies.large j hj hh
  let z := Slot.resident a j k.val
  let t := G.permitted z v
  let hF := soft_region (L.filled k)
  let hH := hard_region L.phased
  let hP := partner_region (G.partner.stored j hj hh l)
  let hAway := outside hF D.soft_hard
  let u := join (hardMeas (mass s j)) hAway hH
  have hu := join_support (hardMeas (mass s j)) hAway hH (LargeBodyReads.filling_support (L.filled k))
    (LargeBodyReads.hard_support L.phased)
  have huRegion : InRegion x (region c (LargeBodyReads.soft (mass s j) ∪ Body.hardBand (mass s j))) u :=
    join_union (hardMeas (mass s j)) hAway hH hF hH
  let huAway := outside huRegion (disjoint_union_left.mpr ⟨D.soft_partner, D.hard_partner⟩)
  let y := G.partner.axis j k l
  have hy : y = join (partnerMeas s G.bodies.C) huAway hP := by
    apply eq_of_coherent
    intro f hf
    rw [G.partner.product j hj hh k l f hf, join_coherent _ _ _ hf,
      show ⟪x.F.expVec f,u⟫_ℂ = _ from join_coherent _ _ _ hf]
  have hySplit := join_support (partnerMeas s G.bodies.C) huAway hP hu
    (LargeBodyReads.partner_support (G.partner.stored j hj hh l))
  rw [← hy] at hySplit
  let I := BodyPlacement.occupiedBands s (mass s j) G.bodies.C
  have hI : MeasurableSet (region c I) :=
    region_measurable (PhysicalPostCut.occupiedBands_measurable s (mass s j) G.bodies.C)
  have hyRegion : InRegion x (region c I) y := by
    apply fully_in (G.partner.whole j hj hh k l)
    intro _ _ _ h i
    change _ ∈ BodyPlacement.occupiedBands s (mass s j) G.bodies.C
    rw [BodyPlacement.occupiedBands, ite_eq_left hh]
    rcases h.1 i with h | ⟨_, (h | h) | h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htRegion : InRegion x (region c I)ᶜ t := G.vacant a j k.val v hj
  have ht : BodyPlacement.HighTravel x s G.bodies.C t := by
    have h := G.cuts z v
    change (if threshold s < mass s j then _ else _) at h
    simpa only [ite_eq_left hh] using h
  have htSplit : BodyPlacement.Supported x t (travelTest c s (mass s j) G.bodies.C) := by
    intro n
    filter_upwards [ht n, htRegion n] with q hq hI σ hn
    exact ⟨(hq σ hn).1, (hq σ hn).2.1, (hq σ hn).2.2, hI σ hn⟩
  have hStored : G.stored z l v = join hI htRegion hyRegion := by
    apply eq_of_coherent
    intro f hf
    rw [(G.high a j k hj hh).2 l |>.2 v f hf, join_coherent _ _ _ hf, mul_comm]
  change BodyPlacement.Supported x (G.stored z l v) _
  rw [hStored]
  intro n
  filter_upwards [join_support hI htRegion hyRegion htSplit hySplit n] with q hq σ hn
  obtain ⟨t, u, E, ht, hu⟩ := hq σ hn
  exact read_high D hh ⟨u, t, (Equiv.sumComm _ _).trans E, hu, ht⟩

/-- Every coefficient of the actual pre-Fourier upper field obeys the
four occupied-band tests and the separate travelling bounds. -/
theorem fieldContinued_high_supported (a : Fin 2) {j : ℕ} (k : Fin (dimension P.d j))
    (hj : 0 < j) (hh : threshold s < mass s j)
    (D : Separation s (mass s j) G.bodies.C)
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    BodyPlacement.Supported x (QG.Canonical.BH.IdleLaw.fieldContinued G v g e (.resident a j k.val) q)
      (fun _ k σ => EmissionRest.High c p s P.d.partner (mass s j) G.bodies.τ G.bodies.C k σ) := by
  unfold QG.Canonical.BH.IdleLaw.fieldContinued
  apply PhysicalOrderedSameArmGram.restore_supported
  apply PhysicalOrderedFeedProduct.supported_sum
  intro l _
  cases l with
  | none =>
    have hz : G.place (.resident a j k.val) none = 0 := by
      simp [Feed.place, PartnerWalk.legal, not_le_of_gt hh, Slot.amount]
    rw [hz, zero_apply]
    intro n
    filter_upwards [QG.Scalar.Fields.wave_zero
      ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ n] with k hk σ hn
    exact (hn (congrFun hk σ)).elim
  | some l =>
    have he : G.place (.resident a j k.val) (some l) = G.stored (.resident a j k.val) l := by
      simp [Feed.place, PartnerWalk.legal, Slot.amount, hh]
    rw [he]
    exact stored_high G a k hj hh D l _

end Feed

end QG.Scalar.Microscopic.PhysicalHighRest
