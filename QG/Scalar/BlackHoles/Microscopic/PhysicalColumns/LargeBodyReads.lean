import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

/-! Literal occupation, energy and momentum reads on the assembled large body. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic.LargeBodyReads

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {s : IdleLaw.Setting} {m e τ C Cf : ℝ}

abbrev soft (m : ℝ) := Body.filling (BodyPlacement.nearestScale m) ∪
  BodyPlacement.markerBand (BodyPlacement.nearestScale m)

/-- Frequency separation needed for the literal reads on the product. -/
structure Separation (s : IdleLaw.Setting) (m C : ℝ) : Prop where
  fill_marker : Disjoint (Body.filling (BodyPlacement.nearestScale m))
    (BodyPlacement.markerBand (BodyPlacement.nearestScale m))
  soft_hard : Disjoint (soft m) (Body.hardBand m)
  soft_partner : Disjoint (soft m) (BodyPlacement.partnerBand s C)
  hard_partner : Disjoint (Body.hardBand m) (BodyPlacement.partnerBand s C)

/-- Budget for the two narrow-band momenta, the marker recoil and the
combined filling momentum and energy error. -/
def MomentumRoom (m τ C Cf : ℝ) : Prop :=
  C*m^(-1+τ) + C*m^(-1+τ) +
    Cf*(BodyPlacement.nearestScale m)^(-1+τ) + Cf*m^(-1+2*τ) ≤ C*m^(-1+2*τ)

def HardTest (c : Constants) (m τ C : ℝ) (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  n = 8 ∧ (∀ j, σ j = sc ∧ frequency c (k j) ∈ Body.hardBand m) ∧
    |Body.energy c k-m| + ‖Body.momentum c k‖ ≤ C*m^(-1+τ)

def FillingTest (c : Constants) (p : Body.Calibration b) (m τ Cf : ℝ)
    (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  let a := BodyPlacement.nearestScale m
  let E := Body.bandSum c k (Body.filling a)
  let I := BodyPlacement.markerBand a
  (∀ j, frequency c (k j) ∈ Body.filling a ∨ (frequency c (k j) ∈ I ∧ σ j = sc)) ∧
    ((BodyPlacement.bandLegs c k I).card = 3 ∨ (BodyPlacement.bandLegs c k I).card = 6) ∧
    (n:ℝ) ≤ Cf*m^2 ∧
    ‖BodyPlacement.bandMomentum c k I‖ ≤ Cf*a^(-1+τ) ∧
    ‖BodyPlacement.bandMomentum c k (Body.filling a)‖ +
      |E-(m/Body.kappa p true)^(8/3:ℝ)/a| ≤ Cf*m^(-1+2*τ)

def PartnerTest (c : Constants) (s : IdleLaw.Setting) (e m τ C : ℝ)
    (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  (n = 6 ∨ n = 7) ∧ (∀ j, σ j = sc ∧ frequency c (k j) ∈ BodyPlacement.partnerBand s C) ∧
    |Body.energy c k-e| + ‖Body.momentum c k‖ ≤ C*m^(-1+τ)

theorem hard_support {v : x.H.E} (h : BodyPlacement.Hard x b m τ C v) :
    BodyPlacement.Supported x v (HardTest c m τ C) := by
  intro n
  by_cases hn : n = 8
  · subst n
    obtain ⟨g, _, _, hs, _, _, hw⟩ := h.2.2.2
    filter_upwards [hw] with k hk σ hσ
    have hsc : ∀ j, σ j = sc := by
      by_contra hne
      exact hσ ((hk σ).trans (ite_eq_right hne))
    have hg : g k ≠ 0 := by
      intro hg
      apply hσ
      rw [hk, ite_eq_left hsc]
      simp [ReferenceShell.coefficient, hg]
    exact ⟨rfl, fun j => ⟨hsc j, (hs k (subset_tsupport _ hg)).1 j⟩,
      (hs k (subset_tsupport _ hg)).2⟩
  · filter_upwards [h.2.2.1 n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

theorem filling_support {v : x.H.E} (h : BodyPlacement.Filling x p m τ Cf v) :
    BodyPlacement.Supported x v (FillingTest c p m τ Cf) :=
  h.2.2

theorem partner_support {v : x.H.E} (h : BodyPlacement.Partner x s e m τ C v) :
    BodyPlacement.Supported x v (PartnerTest c s e m τ C) :=
  h.2.2.2

private theorem sum_parts {n l h t : ℕ} (E : (Fin l ⊕ Fin h) ⊕ Fin t ≃ Fin n)
    {R : Type*} [AddCommMonoid R] (f : Fin n → R) :
    ∑ i, f i =
      (∑ j : Fin l, f (E (.inl (.inl j)))) +
      (∑ j : Fin h, f (E (.inl (.inr j)))) +
      ∑ j : Fin t, f (E (.inr j)) := by
  rw [← Equiv.sum_comp E f]
  simp [Fintype.sum_sum_type]

private theorem band_statistics {n l h t : ℕ} {k : Shell n}
    (E : (Fin l ⊕ Fin h) ⊕ Fin t ≃ Fin n) (I : Set ℝ) :
    let L : Shell l := fun j => k (E (.inl (.inl j)))
    let H : Shell h := fun j => k (E (.inl (.inr j)))
    let T : Shell t := fun j => k (E (.inr j))
    (BodyPlacement.bandLegs c k I).card =
        (BodyPlacement.bandLegs c L I).card + (BodyPlacement.bandLegs c H I).card +
          (BodyPlacement.bandLegs c T I).card ∧
    Body.bandSum c k I = Body.bandSum c L I + Body.bandSum c H I + Body.bandSum c T I ∧
    BodyPlacement.bandMomentum c k I = BodyPlacement.bandMomentum c L I +
      BodyPlacement.bandMomentum c H I + BodyPlacement.bandMomentum c T I := by
  dsimp only
  constructor
  · simpa only [BodyPlacement.bandLegs, Finset.sum_filter, Finset.card_eq_sum_ones] using
      sum_parts E (fun i => if frequency c (k i) ∈ I then (1 : ℕ) else 0)
  constructor
  · exact sum_parts E (fun i => if frequency c (k i) ∈ I then frequency c (k i) else 0)
  · simp only [BodyPlacement.bandMomentum, BodyPlacement.bandLegs, Finset.sum_filter, ← smul_add]
    exact congrArg (c.length • ·) (sum_parts E
      (fun i => if frequency c (k i) ∈ I then k i else 0))

private theorem band_empty {n : ℕ} {k : Shell n} {I : Set ℝ}
    (h : ∀ j, frequency c (k j) ∉ I) :
    (BodyPlacement.bandLegs c k I).card = 0 ∧ Body.bandSum c k I = 0 ∧
      BodyPlacement.bandMomentum c k I = 0 := by
  simp [BodyPlacement.bandLegs, BodyPlacement.bandMomentum, Body.bandSum, h]

private theorem band_full {n : ℕ} {k : Shell n} {I : Set ℝ}
    (h : ∀ j, frequency c (k j) ∈ I) :
    (BodyPlacement.bandLegs c k I).card = n ∧ Body.bandSum c k I = Body.energy c k ∧
      BodyPlacement.bandMomentum c k I = Body.momentum c k := by
  simp [BodyPlacement.bandLegs, BodyPlacement.bandMomentum,
    Body.bandSum, Body.energy, Body.momentum, h]

private theorem filling_momentum {n : ℕ} {k : Shell n} {I J : Set ℝ}
    (hd : Disjoint I J) (hk : ∀ j, frequency c (k j) ∈ I ∪ J) :
    Body.momentum c k = BodyPlacement.bandMomentum c k I + BodyPlacement.bandMomentum c k J := by
  simp only [Body.momentum, BodyPlacement.bandMomentum, BodyPlacement.bandLegs,
    Finset.sum_filter, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rcases hk j with hi | hj
  · have hj := Set.disjoint_left.mp hd hi
    simp [hi, hj]
  · have hi := Set.disjoint_right.mp hd hj
    simp [hj, hi]

/-- The component supports imply the actual whole-column price and
incoming-shell conditions after any partition of the occupied slots. -/
theorem read (D : Separation s m C) (room : MomentumRoom m τ C Cf)
    {n : ℕ} {k : Shell n} {σ : Spins n}
    (hh : BandFockProduct.SplitTest
      (BandFockProduct.SplitTest (FillingTest c p m τ Cf) (HardTest c m τ C))
      (PartnerTest c s e m τ C) n k σ) :
    ((∀ j, frequency c (k j) ∈ Body.filling (BodyPlacement.nearestScale m) ∨
      (σ j = sc ∧ frequency c (k j) ∈ BodyPlacement.markerBand (BodyPlacement.nearestScale m) ∪
        Body.hardBand m ∪ BodyPlacement.partnerBand s C)) ∧
      |Body.bandSum c k (BodyPlacement.partnerBand s C)-e| +
        ‖BodyPlacement.bandMomentum c k (BodyPlacement.partnerBand s C)‖ ≤ C*m^(-1+τ)) ∧
    incomingShell (c := c) p s m τ C n k σ := by
  obtain ⟨u, t, e₁, ⟨l, h, e₂, hL, hH⟩, hT⟩ := hh
  let E := (Equiv.sumCongr e₂ (Equiv.refl (Fin t))).trans e₁
  let L : Shell l := fun j => k (E (.inl (.inl j)))
  let H : Shell h := fun j => k (E (.inl (.inr j)))
  let T : Shell t := fun j => k (E (.inr j))
  let F := Body.filling (BodyPlacement.nearestScale m)
  let M := BodyPlacement.markerBand (BodyPlacement.nearestScale m)
  let K := Body.hardBand m
  let P := BodyPlacement.partnerBand s C
  change FillingTest c p m τ Cf l L (fun j => σ (E (.inl (.inl j)))) at hL
  change HardTest c m τ C h H (fun j => σ (E (.inl (.inr j)))) at hH
  change PartnerTest c s e m τ C t T (fun j => σ (E (.inr j))) at hT
  change _ ≤ _ at room
  obtain ⟨hL, _, _, hLm, hLf⟩ := hL
  obtain ⟨hn, hH, hprice⟩ := hH
  obtain ⟨ht, hT, htprice⟩ := hT
  have hS (j : Fin l) : frequency c (L j) ∈ soft m :=
    (hL j).elim Or.inl (fun hm => Or.inr hm.1)
  have hHK : ∀ j, frequency c (H j) ∈ K := fun j => (hH j).2
  have hTP : ∀ j, frequency c (T j) ∈ P := fun j => (hT j).2
  have hLK : ∀ j, frequency c (L j) ∉ K := fun j => Set.disjoint_left.mp D.soft_hard (hS j)
  have hLP : ∀ j, frequency c (L j) ∉ P := fun j => Set.disjoint_left.mp D.soft_partner (hS j)
  have hHP : ∀ j, frequency c (H j) ∉ P := fun j => Set.disjoint_left.mp D.hard_partner (hHK j)
  have hTK : ∀ j, frequency c (T j) ∉ K := fun j => Set.disjoint_right.mp D.hard_partner (hTP j)
  have hHF : ∀ j, frequency c (H j) ∉ F := fun j h =>
    Set.disjoint_right.mp D.soft_hard (hHK j) (Or.inl h)
  have hTF : ∀ j, frequency c (T j) ∉ F := fun j h =>
    Set.disjoint_right.mp D.soft_partner (hTP j) (Or.inl h)
  have hF := (band_statistics (c := c) (k := k) E F).2.1
  change Body.bandSum c k F = Body.bandSum c L F + Body.bandSum c H F + Body.bandSum c T F at hF
  have transport (I : Set ℝ) :
      (BodyPlacement.bandLegs c k I).card =
        (BodyPlacement.bandLegs c L I).card + (BodyPlacement.bandLegs c H I).card +
          (BodyPlacement.bandLegs c T I).card ∧
      Body.bandSum c k I = Body.bandSum c L I + Body.bandSum c H I + Body.bandSum c T I ∧
      BodyPlacement.bandMomentum c k I = BodyPlacement.bandMomentum c L I +
        BodyPlacement.bandMomentum c H I + BodyPlacement.bandMomentum c T I :=
    band_statistics E I
  have hK := transport K
  have hP := transport P
  obtain ⟨lc, le, lm⟩ := band_empty hLK
  obtain ⟨hc, he, hm⟩ := band_full hHK
  obtain ⟨tc, te, tm⟩ := band_empty hTK
  simp only [lc, le, lm, hc, he, hm, tc, te, tm, hn, zero_add, add_zero] at hK
  obtain ⟨lc, le, lm⟩ := band_empty hLP
  obtain ⟨hc, he, hm⟩ := band_empty hHP
  obtain ⟨tc, te, tm⟩ := band_full hTP
  simp only [lc, le, lm, hc, he, hm, tc, te, tm, zero_add] at hP
  rw [(band_empty hHF).2.1, (band_empty hTF).2.1, add_zero, add_zero] at hF
  have hmom : Body.momentum c k = Body.momentum c L + Body.momentum c H + Body.momentum c T := by
    simpa only [Body.momentum, smul_add] using congrArg (c.length • ·) (sum_parts E k)
  have hroom : ‖Body.momentum c k‖ +
      |Body.bandSum c k F - (m/Body.kappa p true)^(8/3:ℝ)/BodyPlacement.nearestScale m| ≤
        C*m^(-1+2*τ) := by
    rw [hmom, hF, filling_momentum D.fill_marker hS]
    have h₁ := norm_add_le
      (BodyPlacement.bandMomentum c L F + BodyPlacement.bandMomentum c L M + Body.momentum c H)
      (Body.momentum c T)
    have h₂ := norm_add_le (BodyPlacement.bandMomentum c L F + BodyPlacement.bandMomentum c L M)
      (Body.momentum c H)
    have h₃ := norm_add_le (BodyPlacement.bandMomentum c L F) (BodyPlacement.bandMomentum c L M)
    linarith only [h₁, h₂, h₃, hLm, hLf, hprice, htprice, room,
      abs_nonneg (Body.energy c H-m), abs_nonneg (Body.energy c T-e)]
  constructor
  · refine ⟨?_, ?_⟩
    · intro j
      obtain ⟨j, rfl⟩ := E.surjective j
      rcases j with (j | j) | j
      · exact (hL j).elim Or.inl (fun hj => Or.inr ⟨hj.2, Or.inl (Or.inl hj.1)⟩)
      · exact Or.inr ⟨(hH j).1, Or.inl (Or.inr (hH j).2)⟩
      · exact Or.inr ⟨(hT j).1, Or.inr (hT j).2⟩
    · rwa [hP.2.1, hP.2.2]
  · change _ ∧ _ ∧ _ ∧ _ ∧ ‖Body.momentum c k‖ +
      |Body.bandSum c k F - (m/Body.kappa p true)^(8/3:ℝ)/BodyPlacement.nearestScale m| ≤
        C*m^(-1+2*τ)
    refine ⟨hK.1, ?_, ?_, ?_, hroom⟩
    · intro j hj
      obtain ⟨j, rfl⟩ := E.surjective j
      rcases j with (j | j) | j
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact (hj.elim (hLK j) (hLP j)).elim
      · exact (hH j).1
      · exact (hT j).1
    · have ht' : (BodyPlacement.bandLegs c k P).card ∈ ({6, 7} : Set ℕ) := by
        simpa only [hP.1, Set.mem_insert_iff, Set.mem_singleton_iff] using ht
      convert ht' using 3
      ext i
      simp only [BodyPlacement.bandLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    · change |(∑ i ∈ BodyPlacement.bandLegs c k K, frequency c (k i))-m| +
        ‖BodyPlacement.bandMomentum c k K‖ ≤ C*m^(-1+τ)
      rw [show (∑ i ∈ BodyPlacement.bandLegs c k K, frequency c (k i)) =
          Body.bandSum c k K by simp [BodyPlacement.bandLegs, Finset.sum_filter, Body.bandSum],
        hK.2.1, hK.2.2]
      exact hprice

end QG.Scalar.Microscopic.LargeBodyReads
