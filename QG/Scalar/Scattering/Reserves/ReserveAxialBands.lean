import QG.Scalar.Scattering.Reserves.ReserveAxialGeometry

/-! Disjoint positive-measure shape bands in each fixed spatial fibre.
The largest leg is well defined and its transverse azimuth is nonsingular. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

def reserveAxialBand (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (P : Space3) (A : Set ℝ) :
    Set (Shell (m+4)) :=
  ((fun q => (P,q)) ⁻¹' reserveLargeOpen (c := c) C ϑ j m) ∩
    {q | (∀ k, |⟪P, q k⟫_ℝ| < ‖P‖ * ‖q k‖) ∧
      ∃ i, ‖q i‖ ∈ A ∧ ∀ k ≠ i, ‖q k‖ < ‖q i‖}

theorem isOpen_reserveAxialBand (C : Blocks M) (P : Space3) {A : Set ℝ} (hA : IsOpen A) :
    IsOpen (reserveAxialBand (c := c) C ϑ j m P A) := by
  refine ((isOpen_reserveLargeOpen C).preimage (continuous_const.prodMk continuous_id)).inter ?_
  have hT : IsOpen
      (⋂ k : Fin (m+4), {q : Shell (m+4) | |⟪P, q k⟫_ℝ| < ‖P‖ * ‖q k‖}) := by
    refine isOpen_iInter_of_finite fun k => isOpen_lt ?_ ?_
    · exact (continuous_const.inner (continuous_apply k)).abs
    · exact continuous_const.mul (continuous_apply k).norm
  have hL : IsOpen (⋃ i : Fin (m+4),
      (fun q : Shell (m+4) => ‖q i‖) ⁻¹' A ∩
        ⋂ k : Fin (m+4), ⋂ _ : k ≠ i, {q : Shell (m+4) | ‖q k‖ < ‖q i‖}) := by
    refine isOpen_iUnion fun i => (hA.preimage (continuous_apply i).norm).inter ?_
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply k).norm (continuous_apply i).norm
  convert hT.inter hL using 1
  ext q
  simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_preimage, mem_ofPred_eq]

theorem reserveAxialBand_disjoint (C : Blocks M) (P : Space3) {A B : Set ℝ}
    (hAB : Disjoint A B) :
    Disjoint (reserveAxialBand (c := c) C ϑ j m P A) (reserveAxialBand (c := c) C ϑ j m P B) := by
  refine Set.disjoint_left.mpr fun q hq hr => ?_
  obtain ⟨i, hiA, hi⟩ := hq.2.2
  obtain ⟨k, hkB, hk⟩ := hr.2.2
  by_cases h : k = i
  · subst k
    exact Set.disjoint_left.mp hAB hiA hkB
  · exact (lt_asymm (hi k h)) (hk i (fun e => h e.symm))

theorem reserveAxialBand_seed (C : Blocks M) {P : Space3} (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    {A : Set ℝ} {t : ℝ} (ht : t ∈ Ioo (29/100 : ℝ) (31/100)) (htA : t ∈ A) :
    (unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P A).Nonempty := by
  obtain ⟨q,hq,hs,i,hi,hm⟩ := reserveLargeShapes_axial_seed C hP hfloor ht
  refine ⟨q,hq.1,hq.2,fun k => ?_,i,hi.symm ▸ htA,fun k hk => hi.symm ▸ hm k hk⟩
  rw [hs, abs_zero]
  exact mul_pos (norm_pos_iff.mpr hP.1) (norm_pos_iff.mpr (hq.1.1 k))

/-- Each rest-length subinterval of the axial patch has positive measure
for the same physical rest disintegration used in the radial chart. -/
theorem reserveAxialBand_measure_pos (C : Blocks M) {P : Space3} (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    {A : Set ℝ} (hA : IsOpen A) {t : ℝ}
    (ht : t ∈ Ioo (29/100 : ℝ) (31/100)) (htA : t ∈ A) :
    0 < occupationRestMeasure (m+2) (cast (by congr 2; omega)
      (reserveAxialBand (c := c) C ϑ j m P A)) := by
  have h (n : ℕ) (N : ℕ) (he : N = 2 + n) (U : Set (Shell N))
      (hU : IsOpen U) (hs : (unitShapes N ∩ U).Nonempty) :
      0 < occupationRestMeasure n (cast (congrArg (fun k => Set (Shell k)) he) U) := by
    subst N
    exact reserve_restMeasure_open_pos c ϑ hU hs
  exact h (m+2) (m+4) (by omega) _ (isOpen_reserveAxialBand C P hA)
    (reserveAxialBand_seed C hP hfloor ht htA)

private def reserveAxialEdge (l : ℕ) : ℝ := 29/100 + (2/100) / (2 : ℝ)^l

private theorem reserveAxialEdge_strictAnti : StrictAnti reserveAxialEdge := by
  intro l k hlk
  unfold reserveAxialEdge
  have hpow : (2 : ℝ)^l < (2 : ℝ)^k :=
    pow_lt_pow_right₀ (by norm_num) hlk
  have hdiv : (2 : ℝ)/100 / (2 : ℝ)^k < (2 : ℝ)/100 / (2 : ℝ)^l :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpow
  linarith

/-- The rest-length intervals in the fixed-momentum multiplicity construction. -/
def reserveAxialInterval (l : ℕ) : Set ℝ :=
  Ioo (reserveAxialEdge (l+1)) (reserveAxialEdge l)

/-- The disjoint open bands have positive physical rest measure in every
eligible fixed spatial fibre. -/
theorem reserveAxialBand_sequence (C : Blocks M) {P : Space3} (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    let U := fun l => reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval l)
    (∀ l, IsOpen (U l) ∧ 0 < occupationRestMeasure (m+2) (cast (by congr 2; omega) (U l))) ∧
    Pairwise (fun l k => Disjoint (U l) (U k)) ∧
    ∀ l, unitShapes (m+4) ∩ U l ⊆ reserveLargeShapes (c := c) C ϑ j m P := by
  let B := reserveAxialInterval
  let U (l : ℕ) := reserveAxialBand (c := c) C ϑ j m P (B l)
  have hsub (l : ℕ) : B l ⊆ Ioo (29/100 : ℝ) (31/100) := by
    intro t ht
    have hlow : (29/100 : ℝ) ≤ reserveAxialEdge (l+1) := le_add_of_nonneg_right (by positivity)
    have hu : reserveAxialEdge l ≤ 31/100 :=
      (reserveAxialEdge_strictAnti.antitone (Nat.zero_le l)).trans (by norm_num [reserveAxialEdge])
    exact ⟨hlow.trans_lt ht.1, ht.2.trans_le hu⟩
  refine ⟨fun l => ?_, ?_, fun l q hq => ⟨hq.1,hq.2.1⟩⟩
  · obtain ⟨t,ht₁,ht₂⟩ := exists_between (reserveAxialEdge_strictAnti (Nat.lt_succ_self l))
    have ht : t ∈ B l := ⟨ht₁, ht₂⟩
    exact ⟨isOpen_reserveAxialBand C P isOpen_Ioo,
      reserveAxialBand_measure_pos C hP hfloor isOpen_Ioo (hsub l ht) ht⟩
  · have hd {l k : ℕ} (hlk : l < k) : Disjoint (U l) (U k) :=
      reserveAxialBand_disjoint C P (Set.disjoint_left.mpr fun t ht₁ ht₂ =>
        ht₁.1.not_ge (ht₂.2.le.trans (reserveAxialEdge_strictAnti.antitone hlk)))
    intro l k hne
    rcases lt_or_gt_of_ne hne with hlk | hkl
    · exact hd hlk
    · exact (hd hkl).symm

/-- A countable family of disjoint open bands in each eligible fixed spatial fibre. -/
theorem reserveAxialBand_countable (C : Blocks M) {P : Space3} (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∃ U : ℕ → Set (Shell (m+4)),
      (∀ l, IsOpen (U l) ∧ 0 < occupationRestMeasure (m+2) (cast (by congr 2; omega) (U l))) ∧
      Pairwise (fun l k => Disjoint (U l) (U k)) ∧
      ∀ l, unitShapes (m+4) ∩ U l ⊆ reserveLargeShapes (c := c) C ϑ j m P :=
  ⟨_, reserveAxialBand_sequence C (ϑ := ϑ) (m := m) hP hfloor⟩

end QG.Scalar.Scattering
