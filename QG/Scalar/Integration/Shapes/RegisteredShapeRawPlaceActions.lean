import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedBodyActions

/-! Scalar sign and rest rotation on the original finite raw placement sum. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open PhysicalMountedPostCutActions
open private rawPlaceAxis rawBasePlacement from QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace
open private CoherentInverse sign_coherentInverse rotation_coherentInverse coherent_product_action
  coherent_triple_action low_axis_sign hard_sign from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedBodyActions

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {b : Radius} {p : Body.Calibration b} {μ : Measure Mat3}
  {d : Mesh s} {D : PartnerFrame.Data s μ} {τ C : ℝ}
  {axis : ∀ m, Fin (dimension d m) → x.H.E}
  {large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (axis m)}

private theorem rawLow_occupied {m : ℕ} (hl : mass s m ≤ threshold s) {a : x.H.E}
    (hLow : BodyPlacement.Low x s a) :
    BodyPlacement.Supported x a (fun _ k _ =>
      ∀ j, frequency c (k j) ∈ BodyPlacement.occupiedBands s (mass s m) C) := by
  intro n
  filter_upwards [hLow.2.2 n] with k hk σ hn
  obtain ⟨hn, _, h⟩ := hk σ hn
  subst n
  obtain ⟨i₀, hi₀⟩ := h 1 (by simp)
  obtain ⟨i₁, hi₁⟩ := h 2 (by simp)
  have hne : i₀ ≠ i₁ := by
    intro he
    subst i₁
    linarith only [hi₀.2, hi₁.1]
  intro i
  have hi : i = i₀ ∨ i = i₁ := by
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i <;> simp_all
  rw [BodyPlacement.occupiedBands, ite_eq_right (not_lt_of_ge hl)]
  rcases hi with rfl | rfl
  · exact Or.inl (by norm_num at hi₀ ⊢; exact hi₀)
  · exact Or.inr (by norm_num at hi₁ ⊢; exact hi₁)

private theorem rawHigh_occupied {m : ℕ} (hh : threshold s < mass s m) {a : x.H.E}
    (hWhole : BodyPlacement.Whole x s d.partner (mass s m) τ C a) :
    BodyPlacement.Supported x a (fun _ k _ =>
      ∀ j, frequency c (k j) ∈ BodyPlacement.occupiedBands s (mass s m) C) := by
  intro n
  filter_upwards [hWhole n] with k hk σ hn j
  have hj := (hk σ hn).1 j
  simp only [BodyPlacement.occupiedBands, ite_eq_left hh, Set.mem_union] at hj ⊢
  tauto

private theorem rawPlaceAxis_coherent {m : ℕ} (hm : 0 < m) {a : x.H.E}
    (ha : BodyPlacement.Supported x a (fun _ k _ =>
      ∀ j, frequency c (k j) ∈ BodyPlacement.occupiedBands s (mass s m) C)) (v : x.H.E) :
    ∀ f, Amplitude f → ⟪x.F.expVec f, rawPlaceAxis x (s := s) C m a v⟫_ℂ =
      ⟪x.F.expVec f, a⟫_ℂ * ⟪x.F.expVec f, PhysicalPostCut.beforeCut x s C m v⟫_ℂ :=
  fun _ hf => PhysicalBodyPacking.withBody_coherent x _ _ ha
    (PhysicalPostCut.beforeCut_vacant x s C hm v) hf

private theorem rawBase_low_action (U : Unitary x.H x.H) (hU : CoherentInverse U)
    (hBefore : ∀ m v, PhysicalPostCut.beforeCut x s C m (U v) =
      U (PhysicalPostCut.beforeCut x s C m v))
    (low : ∀ m, 0 < m → mass s m ≤ threshold s → ∀ j, BodyPlacement.Low x s (axis m j))
    (fixed : ∀ m, 0 < m → mass s m ≤ threshold s → ∀ j, U (axis m j) = axis m j)
    (z : Slot) (hl : mass s z.amount ≤ threshold s) (v : x.H.E) :
    rawBasePlacement x d C axis z (U v) = U (rawBasePlacement x d C axis z v) := by
  cases z with
  | departed i outcome => exact hBefore (Slot.departed i outcome).amount v
  | resident i m k =>
    by_cases hk : k < dimension d m
    · by_cases hm : 0 < m
      · simp only [rawBasePlacement, dite_eq_left hk, ite_eq_left hm]
        let j : Fin (dimension d m) := ⟨k, hk⟩
        have hRead (w : x.H.E) :=
          rawPlaceAxis_coherent hm (rawLow_occupied (C := C) hl (low m hm hl j)) w
        apply BandFockProduct.eq_of_coherent
        intro f hf
        rw [hRead (U v) f hf, coherent_product_action hU (hRead v) f hf, fixed m hm hl j, hBefore]
      · simpa only [rawBasePlacement, dite_eq_left hk, ite_eq_right hm] using
          hBefore (Slot.resident i m k).amount v
    · simp [rawBasePlacement, hk]

private theorem rawPlace_sum_action (W : PartnerBody.Data x p d D τ C axis large)
    (U : Unitary x.H x.H) (hU : CoherentInverse U)
    (hBefore : ∀ m v, PhysicalPostCut.beforeCut x s C m (U v) =
      U (PhysicalPostCut.beforeCut x s C m v))
    (hAfter : ∀ m v, PhysicalPostCut.afterCut x s m (U v) =
      U (PhysicalPostCut.afterCut x s m v))
    (low : ∀ m, 0 < m → mass s m ≤ threshold s → ∀ j, BodyPlacement.Low x s (axis m j))
    (fixed : ∀ m, 0 < m → mass s m ≤ threshold s → ∀ j, U (axis m j) = axis m j)
    (z : Slot) (u v : Option D.Index → x.H.E) (hNone : u none = U (v none))
    (hHigh : ∀ m, 0 < m → threshold s < mass s m → ∀ j : Fin (dimension d m),
      (∑ l, rawPlaceAxis x (s := s) C m (W.axis m j l) (u (some l))) =
        U (∑ l, rawPlaceAxis x (s := s) C m (W.axis m j l) (v (some l)))) :
    (∑ l, rawPlace x d C axis W.axis z l (u l)) =
      U (∑ l, rawPlace x d C axis W.axis z l (v l)) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  by_cases hl : mass s z.amount ≤ threshold s
  · simp only [rawPlace, PartnerWalk.legal, hl, ite_true, not_lt_of_ge hl, ite_false,
      zero_apply, Finset.sum_const_zero, add_zero, ContinuousLinearMap.comp_apply]
    rw [hNone, rawBase_low_action U hU hBefore low fixed z hl, hAfter]
  · simp only [rawPlace, PartnerWalk.legal, hl, ite_false, zero_apply, zero_add,
      lt_of_not_ge hl, ite_true]
    cases z with
    | departed i outcome => simp
    | resident i m k =>
      by_cases h : 0 < m ∧ threshold s < mass s m ∧ k < dimension d m
      · simp only [dite_eq_left h]
        exact hHigh m h.1 h.2.1 ⟨k, h.2.2⟩
      · simp only [dite_eq_right h, zero_apply, Finset.sum_const_zero, map_zero]

local notation "S" => x.θ.boundary.symmetry.sign

/-- For the parity-even filling, the stored label supplies the only
scalar character in the raw placement sum. -/
theorem rawPlace_sum_sign (W : PartnerBody.Data x p d D τ C axis large)
    (low : ∀ m, 0 < m → mass s m ≤ threshold s → ∀ j, BodyPlacement.Low x s (axis m j))
    (hFill : ∀ m (hm : 0 < m) (hh : threshold s < mass s m) (j : Fin (dimension d m)),
      S ((large m hm hh).filling j) = (large m hm hh).filling j)
    (z : Slot) (u v : Option D.Index → x.H.E)
    (hNone : u none = S (v none))
    (hSome : ∀ l : D.Index, u (some l) =
      PartnerFrame.character l.2 (false, true) • S (v (some l))) :
    (∑ l, rawPlace x d C axis W.axis z l (u l)) =
      S (∑ l, rawPlace x d C axis W.axis z l (v l)) := by
  refine rawPlace_sum_action W S sign_coherentInverse (beforeCut_sign x s C) (afterCut_sign x s)
    low (fun m hm hl j => low_axis_sign (low m hm hl j)) z u v hNone ?_
  intro m hm hh j
  let A := large m hm hh
  have hAxis (l : D.Index) :
      S (W.axis m j l) = PartnerFrame.character l.2 (false, true) • W.axis m j l := by
    apply BandFockProduct.eq_of_coherent
    intro f hf
    rw [coherent_triple_action sign_coherentInverse (W.product m hm hh j l) f hf,
      hFill m hm hh j, hard_sign A.phased, (W.carries m hm hh).2.1,
      inner_smul_right, inner_smul_right, W.product m hm hh j l f hf]
    ring
  have hRead (l : D.Index) (w : x.H.E) :=
    rawPlaceAxis_coherent hm (rawHigh_occupied hh (W.whole m hm hh j l)) w
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hSome l, map_smul]
  apply BandFockProduct.eq_of_coherent
  intro f hf
  rw [inner_smul_right, hRead l (S (v (some l))) f hf,
    coherent_product_action sign_coherentInverse (hRead l (v (some l))) f hf,
    hAxis l, inner_smul_right, beforeCut_sign x s C m]
  ring

/-- The Fock rest rotation on each placed body acts by the original
stored-label matrix, yielding the action on the full raw sum. -/
theorem rawPlace_sum_rotation (W : PartnerBody.Data x p d D τ C axis large)
    (low : ∀ m, 0 < m → mass s m ≤ threshold s → ∀ j, BodyPlacement.Low x s (axis m j))
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (g : Mat3) (hg : spinFrame g)
    (hSpatial : ∀ a i, (L.L (0, a)).2 i = g.mulVec a i)
    (z : Slot) (u v : Option D.Index → x.H.E)
    (hNone : u none = x.F.boost L (v none))
    (hSome : ∀ l : D.Index, u (some l) =
      ∑ i, D.rotation g l i • x.F.boost L (v (some i))) :
    (∑ l, rawPlace x d C axis W.axis z l (u l)) =
      x.F.boost L (∑ l, rawPlace x d C axis W.axis z l (v l)) := by
  let U := x.F.boost L
  refine rawPlace_sum_action W U (rotation_coherentInverse L)
    (fun m => beforeCut_rotation x s C m L hL) (fun m => afterCut_rotation x s m L hL)
    low (fun m hm hl j => (low m hm hl j).1 L hL) z u v hNone ?_
  intro m hm hh j
  let A := large m hm hh
  have hAxis (l : D.Index) : U (W.axis m j l) = ∑ i, D.rotation g i l • W.axis m j i := by
    apply BandFockProduct.eq_of_coherent
    intro f hf
    rw [coherent_triple_action (rotation_coherentInverse L) (W.product m hm hh j l) f hf,
      (A.filled j).1 L hL, A.phased.1 L hL, (W.carries m hm hh).2.2.2 g L hg hL hSpatial l,
      inner_sum, Finset.mul_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right, inner_smul_right, W.product m hm hh j i f hf]
    ring
  have hRead (l : D.Index) (w : x.H.E) :=
    rawPlaceAxis_coherent hm (rawHigh_occupied hh (W.whole m hm hh j l)) w
  have hStored (l : D.Index) :
      U (rawPlaceAxis x (s := s) C m (W.axis m j l) (v (some l))) =
        ∑ i, D.rotation g i l • rawPlaceAxis x (s := s) C m (W.axis m j i) (U (v (some l))) := by
    apply BandFockProduct.eq_of_coherent
    intro f hf
    rw [coherent_product_action (rotation_coherentInverse L) (hRead l (v (some l))) f hf,
      ← beforeCut_rotation x s C m L hL, hAxis l, inner_sum, Finset.sum_mul, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right, inner_smul_right, hRead i (U (v (some l))) f hf]
    ring
  rw [map_sum]
  simp_rw [hSome, map_sum, map_smul, hStored]
  exact Finset.sum_comm

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
