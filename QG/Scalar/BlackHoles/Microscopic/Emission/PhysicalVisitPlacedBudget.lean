import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitCoherentBudget
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictIncidentGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut

/-! The actual Fock body placement preserves the coherent visit budget. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel.BH.IdleLaw (dimension mass restore threshold)
open QG.Canonical.BH.IdleLaw (Opening Feed Live fieldContinued travelling)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalVisitPlacedBudget

open QG.Boson QG.Recognition QG.Witness
open private frequencyProjection indicator_coherent complement_coherent split_eq_pair_of_probes
  high_level_pos residentField_zero from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
open private norm_sum_sq_of_orthogonal from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram
open private op_le_apply restore_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}
  {P : Opening B s} (G : Feed p P)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private def bodyMomenta (s : QG.ScalarModel.BH.IdleLaw.Setting) (m C : ℝ) : Set Space3 :=
  {k | frequency c k ∈ BodyPlacement.occupiedBands s m C}

private theorem bodyMomenta_measurable (s : QG.ScalarModel.BH.IdleLaw.Setting) (m C : ℝ) :
    MeasurableSet (bodyMomenta (c := c) s m C) :=
  (PhysicalPostCut.occupiedBands_measurable s m C).preimage
    (continuous_const.mul continuous_norm).measurable

/-- On a high resident row the original occupied bands split each
stored column into its stored body and the complementary travelling
column. This uses vacancy on the actual permitted input. -/
private theorem stored_split (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m))
    (hh : threshold s < mass s m) (l : P.partnerFrame.Index) (v : x.H.E) :
    let W := bodyMomenta (c := c) s (mass s m) G.bodies.C
    let hW : MeasurableSet W := bodyMomenta_measurable s _ _
    ∃ w, splitLift x.F G.divide (frequencyProjection hW) (G.stored (.resident a m j.val) l v) =
      G.divide.pair (G.partner.axis m j l) w := by
  let z := QG.ScalarModel.BH.IdleLaw.Slot.resident a m j.val
  let A := G.partner.axis m j l
  let T := G.permitted z v
  let W := bodyMomenta (c := c) s (mass s m) G.bodies.C
  let hW : MeasurableSet W := bodyMomenta_measurable s _ _
  have hm := high_level_pos hh
  have hbody : BodyPlacement.Supported x A (fun _ k _ => ∀ i, k i ∈ W) := by
    intro n
    filter_upwards [G.partner.whole m hm hh j l n] with k hk σ hne i
    change frequency c (k i) ∈ BodyPlacement.occupiedBands s (mass s m) G.bodies.C
    rw [BodyPlacement.occupiedBands, ite_eq_left hh]
    rcases (hk σ hne).1 i with h | ⟨_, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases h with (h | h) | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have htravel : BodyPlacement.Supported x T (fun _ k _ => ∀ i, k i ∉ W) := G.vacant a m j.val v hm
  have hnon : A ≠ 0 := by
    intro hz
    have h := G.partner.basis m hm hh m hm hh j j l l
    change ⟪A,A⟫_ℂ = _ at h
    rw [hz, inner_zero_left] at h
    simp at h
  apply split_eq_pair_of_probes hW G.divide hnon (fun g => ⟪x.F.expVec g,T⟫_ℂ)
  intro f g hf hg
  rw [((G.high a m j hm hh).2 l).2 v _ ((frequencyProjection hW).valid_merge hf hg),
    indicator_coherent hW hbody hf hg, complement_coherent hW htravel hf hg]

private theorem stored_apart (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m))
    (hh : threshold s < mass s m) {l l' : P.partnerFrame.Index} (hne : l ≠ l')
    (u v : x.H.E) : ⟪G.stored (.resident a m j.val) l u, G.stored (.resident a m j.val) l' v⟫_ℂ = 0 := by
  let E := splitLift x.F G.divide (frequencyProjection
    (bodyMomenta_measurable (c := c) s (mass s m) G.bodies.C))
  obtain ⟨u', hu⟩ := stored_split G a j hh l u
  obtain ⟨v', hv⟩ := stored_split G a j hh l' v
  change E (G.stored (.resident a m j.val) l u) = _ at hu
  change E (G.stored (.resident a m j.val) l' v) = _ at hv
  rw [← E.inner_map_map, hu, hv, G.divide.inner,
    G.partner.basis m (high_level_pos hh) hh m (high_level_pos hh) hh j j l l']
  simp [hne]

private theorem resident_place_apart (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m))
    {l l' : Option P.partnerFrame.Index} (hne : l ≠ l') (u v : x.H.E) :
    ⟪G.place (.resident a m j.val) l u, G.place (.resident a m j.val) l' v⟫_ℂ = 0 := by
  by_cases h : threshold s < mass s m
  · cases l with
    | none => simp [Feed.place, PartnerWalk.legal, QG.ScalarModel.BH.IdleLaw.Slot.amount, not_le_of_gt h]
    | some l =>
      cases l' with
      | none => simp [Feed.place, PartnerWalk.legal, QG.ScalarModel.BH.IdleLaw.Slot.amount, not_le_of_gt h]
      | some l' =>
        simpa only [Feed.place, PartnerWalk.legal, QG.ScalarModel.BH.IdleLaw.Slot.amount, h, ite_true] using
          stored_apart G a j h (show l ≠ l' from fun he => hne (congrArg some he)) u v
  · cases l with
    | none =>
      cases l' with
      | none => exact (hne rfl).elim
      | some l' => simp [Feed.place, PartnerWalk.legal, QG.ScalarModel.BH.IdleLaw.Slot.amount, h]
    | some l => simp [Feed.place, PartnerWalk.legal, QG.ScalarModel.BH.IdleLaw.Slot.amount, h]

/-- Legal stored body axes have orthogonal placed images on each
resident row. The body sum incurs no factor from the number of axes. -/
theorem resident_field_sq_le (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four)
    (a : Fin 2) (m k : ℕ) :
    ‖fieldContinued G v g e (.resident a m k) q‖ ^ 2 ≤
      ∑ l : Option P.partnerFrame.Index, ‖travelling G v g e (.resident a m k) l q‖ ^ 2 := by
  by_cases h : 0 < m ∧ k < dimension P.d m
  · let z := QG.ScalarModel.BH.IdleLaw.Slot.resident a m k
    let u (l : Option P.partnerFrame.Index) := travelling G v g e z l q
    let w (l : Option P.partnerFrame.Index) := G.place z l (u l)
    change ‖restore x 0 q.2 (∑ l, w l)‖ ^ 2 ≤ ∑ l, ‖u l‖ ^ 2
    calc
      _ ≤ ‖∑ l, w l‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (restore_le _ _) 2
      _ = ∑ l, ‖w l‖ ^ 2 := norm_sum_sq_of_orthogonal w fun i j hne =>
        resident_place_apart G a ⟨k, h.2⟩ hne (u i) (u j)
      _ ≤ _ := Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _)
        (op_le_apply _ (PhysicalStrictIncidentGram.resident_place_norm_le P G a h.1 ⟨k, h.2⟩ l) _) 2
  · rw [residentField_zero G a h]
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (Finset.sum_nonneg fun l _ => sq_nonneg ‖travelling G v g e (.resident a m k) l q‖)

/-- The empty branch uses only the vacuum partner index, including the
canonical undated outcome. -/
theorem departed_field_sq_le (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four)
    (a : Fin 3) (date : Option ℕ) :
    ‖fieldContinued G v g e (.departed a date) q‖ ^ 2 ≤
      ‖travelling G v g e (.departed a date) none q‖ ^ 2 := by
  let z := QG.ScalarModel.BH.IdleLaw.Slot.departed a date
  have hlo : mass s 0 ≤ threshold s := by
    simp only [QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul, threshold]
    exact Real.rpow_nonneg (by unfold r; positivity) _
  have hs (l : P.partnerFrame.Index) : G.place z (some l) = 0 := by
    simp [z, Feed.place, PartnerWalk.legal, QG.ScalarModel.BH.IdleLaw.Slot.amount, not_lt_of_ge hlo]
  have hn : G.place z none = G.pack z := by
    simp [z, Feed.place, PartnerWalk.legal, QG.ScalarModel.BH.IdleLaw.Slot.amount, hlo]
  unfold fieldContinued
  rw [Finset.sum_eq_single_of_mem none (Finset.mem_univ _) (fun l _ hl => by
    cases l with
    | none => exact (hl rfl).elim
    | some l => exact congrArg (fun A : Op x.H => A (travelling G v g e z (some l) q)) (hs l))]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((restore_le _ _).trans (op_le_apply _ (hn.symm ▸ (G.level z).2.1) _)) 2

/-- The whole placed continuation spends the single coherent visit
budget across the original resident and departed slots. -/
theorem stationary_field_budget (A : PhysicalStationaryOpening.Family B) (key : Live B)
    (G : Feed p (A.table.atKey key)) (v : x.H.E) {g : Mat3} (hg : spinFrame g)
    (e : PartnerFrame.Signs) (q : Four) (S : Fin 2 → Finset (ℕ × ℕ))
    (D : Fin 3 → Finset (Option ℕ)) :
    (∑ i : Fin 2, ∑ a ∈ S i, ‖fieldContinued G v g e (.resident i a.1 a.2) q‖ ^ 2) +
      (∑ i : Fin 3, ∑ a ∈ D i, ‖fieldContinued G v g e (.departed i a) q‖ ^ 2) ≤
        (1 / 4 : ℝ) * ∑ j, ‖G.precut.apply (G.old j v) q‖ ^ 2 := by
  let P := A.table.atKey key
  let append : ((ℕ × ℕ) × Option P.partnerFrame.Index) ↪ PhysicalVisitMovingBudget.ResidentIndex P :=
    (Equiv.prodAssoc _ _ _).toEmbedding
  let R (i : Fin 2) : Finset (PhysicalVisitMovingBudget.ResidentIndex P) :=
    ((S i).product Finset.univ).map append
  have hr (i : Fin 2) : (∑ a ∈ R i, ‖travelling G v g e (.resident i a.1 a.2.1) a.2.2 q‖ ^ 2) =
      ∑ a ∈ S i, ∑ l : Option P.partnerFrame.Index, ‖travelling G v g e (.resident i a.1 a.2) l q‖ ^ 2 := by
    rw [show R i = ((S i).product Finset.univ).map append from rfl, Finset.sum_map]
    change (∑ a ∈ (S i).product Finset.univ,
      ‖travelling G v g e (.resident i a.1.1 a.1.2) a.2 q‖ ^ 2) = _
    exact Finset.sum_product _ _ _
  have hR : (∑ i : Fin 2, ∑ a ∈ R i,
      ‖travelling G v g e (.resident i a.1 a.2.1) a.2.2 q‖ ^ 2) =
      ∑ i : Fin 2, ∑ a ∈ S i, ∑ l : Option P.partnerFrame.Index,
        ‖travelling G v g e (.resident i a.1 a.2) l q‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => hr i
  have h := PhysicalVisitCoherentBudget.stationary_travelling_budget A key G v hg e q R D
  calc
    _ ≤ (∑ i : Fin 2, ∑ a ∈ S i, ∑ l : Option P.partnerFrame.Index,
          ‖travelling G v g e (.resident i a.1 a.2) l q‖ ^ 2) +
        (∑ i : Fin 3, ∑ a ∈ D i, ‖travelling G v g e (.departed i a) none q‖ ^ 2) :=
      add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
        resident_field_sq_le G v g e q i a.1 a.2) (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun a _ => departed_field_sq_le G v g e q i a)
    _ ≤ _ := by
      rw [← hR]
      exact h

end QG.Scalar.Microscopic.PhysicalVisitPlacedBudget
