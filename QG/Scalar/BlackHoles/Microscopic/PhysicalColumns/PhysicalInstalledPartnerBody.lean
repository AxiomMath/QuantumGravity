import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledStoredFrame

/-! The full canonical partner-body record obtained by extending the base
opening along its exact installed angular frame. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledPartnerBody

open PhysicalFillingOpening (HighLevel)
open PhysicalInstalledStoredFrame (Family mass_pos)
open PhysicalLargeBodyOpening (Geometry)
open PhysicalLargeBodyProduct (Inputs column column_inner incoming product)
open BandFockProduct (join_support eq_of_coherent)
open private softHard softHard_outside partnerMeas partner_region from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct
open private band_empty band_full from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}

/-- One actual character of the selected frame serves as the common base slice. -/
def fixedIndex (P : QG.Canonical.BH.IdleLaw.Opening B s) : P.partnerFrame.Index :=
  (⟨0, P.partnerFrame.positive⟩, false, false)

private theorem level_pos (i : HighLevel s) : 0 < i.1 := by
  by_contra! h
  have hz : i.1 = 0 := Nat.eq_zero_of_le_zero h
  have hm := mass_pos i
  simp [hz, IdleLaw.mass] at hm

variable (W : QG.Canonical.BH.IdleLaw.Bodies p P)

def level (i : HighLevel s) := W.large i.1 (level_pos i) i.2

/-- Common body data from the lead's base assembly. The hard and filling
factors are read directly from that base, and the match is only at the fixed slice. -/
structure Assembly (T : Family P W.τ W.C) (Cf : ℝ) where
  geometry : Geometry (s := s) W.τ W.C Cf
  narrow : Cf ≤ W.C
  filled : ∀ i j, BodyPlacement.Filling x p (mass s i.1) W.τ Cf ((level W i).filling j)
  same : ∀ i j k, ⟪(level W i).filling j, (level W i).filling k⟫_ℂ = if j = k then 1 else 0
  distinct : ∀ i i', i ≠ i' → ∀ j k, ⟪(level W i).filling j, (level W i').filling k⟫_ℂ = 0
  base_partner : ∀ i j, (level W i).partner j = T.column i (fixedIndex P)

variable {W} {T : Family P W.τ W.C} {Cf : ℝ}

/-- The high-level axes use the same physical filling and hard factors for
all angular indices. -/
def Assembly.inputs (A : Assembly W T Cf) (i : HighLevel s) (a : P.partnerFrame.Index) :
    Inputs (x := x) p s P.d.partner (mass s i.1) W.τ W.C Cf (dimension P.d i.1) where
  filling := (level W i).filling
  hard := (level W i).hard
  partner _ := T.column i a
  filled := A.filled i
  phased := (level W i).phased
  stored _ := T.stored i a
  separation := A.geometry.separation i
  room := A.geometry.room i

private theorem full_axis_count (A : Assembly W T Cf) (i : HighLevel s)
    (j : Fin (dimension P.d i.1)) (a : P.partnerFrame.Index) :
    BodyPlacement.Supported x (column (A.inputs i a) j) (fun _ k _ =>
      (BodyPlacement.bandLegs c k (BodyPlacement.partnerBand s W.C)).card = PartnerBody.scalarCount a) := by
  let I := A.inputs i a
  let V := BodyPlacement.partnerBand s W.C
  have hR : BodyPlacement.Supported x (I.partner j) (fun n k _ =>
      n = PartnerBody.scalarCount a ∧ ∀ t, frequency c (k t) ∈ V) := by
    intro n
    filter_upwards [T.sectors i a n, partner_region (I.stored j) n] with k hs hk σ hnz
    exact ⟨hs σ hnz, hk σ hnz⟩
  intro n
  refine (join_support (partnerMeas s W.C) (softHard_outside I j) (partner_region (I.stored j))
    (softHard_outside I j) hR n).mono ?_
  intro k hk σ hne
  obtain ⟨l, t, e, hL, ht, hT⟩ := hk σ hne
  change ∀ u : Fin l, frequency c (k (e (.inl u))) ∉ V at hL
  change ∀ u : Fin t, frequency c (k (e (.inr u))) ∈ V at hT
  change (BodyPlacement.bandLegs c k V).card = _
  rw [BodyPlacement.bandLegs, Finset.card_eq_sum_ones, Finset.sum_filter, ← e.sum_comp,
    Fintype.sum_sum_type]
  simp [hL, hT, ht]

/-- Extend the high branch to the stored frame, with the canonical base axis
at lower levels where only the fixed-slice condition is imposed. -/
def Assembly.axis (A : Assembly W T Cf) (m : ℕ) (j : Fin (dimension P.d m))
    (a : P.partnerFrame.Index) : x.H.E :=
  if hi : threshold s < mass s m then column (A.inputs ⟨m, hi⟩ a) j else W.axis m j

theorem Assembly.axis_high (A : Assembly W T Cf) (i : HighLevel s) (j : Fin (dimension P.d i.1))
    (a : P.partnerFrame.Index) : A.axis i.1 j a = column (A.inputs i a) j := by
  rw [axis, dite_eq_left i.2]

private theorem fixed_axis (A : Assembly W T Cf) (m : ℕ) (j : Fin (dimension P.d m)) :
    A.axis m j (fixedIndex P) = W.axis m j := by
  by_cases hi : threshold s < mass s m
  · let i : HighLevel s := ⟨m, hi⟩
    rw [A.axis_high i j]
    apply eq_of_coherent
    intro g hg
    rw [product (A.inputs i (fixedIndex P)) j g hg, (level W i).product j g hg, A.base_partner i j]
    rfl
  · rw [Assembly.axis, dite_eq_right hi]

private theorem high_gram (A : Assembly W T Cf) (i i' : HighLevel s)
    (j : Fin (dimension P.d i.1)) (k : Fin (dimension P.d i'.1)) (a a' : P.partnerFrame.Index) :
    ⟪A.axis i.1 j a, A.axis i'.1 k a'⟫_ℂ =
      if (i.1,j.val,a) = (i'.1,k.val,a') then 1 else 0 := by
  rw [A.axis_high i j, A.axis_high i' k,
    column_inner (A.inputs i a) (A.inputs i' a') (A.geometry.soft_hard i i') (A.geometry.soft_hard i' i)]
  change ⟪(level W i).filling j, (level W i').filling k⟫_ℂ *
    ⟪(level W i).hard, (level W i').hard⟫_ℂ * ⟪T.column i a, T.column i' a'⟫_ℂ = _
  by_cases hi : i = i'
  · subst i'
    rw [A.same i, inner_self_eq_norm_sq_to_K, (level W i).phased.2.1, (T.carries i).1 a a']
    by_cases hj : j = k <;> by_cases ha : a = a' <;>
      simp [hj, ha, Prod.mk.injEq, Fin.val_inj]
  · have hne : i.1 ≠ i'.1 := fun he => hi (Subtype.ext he)
    rw [A.distinct i i' hi]
    simp [hne]

/-- The canonical record, on the actual preinstalled base bodies and the full
literal stored angular family. -/
def Assembly.install (A : Assembly W T Cf) :
    PartnerBody.Data x p P.d P.partnerFrame W.τ W.C W.axis W.large where
  axis := A.axis
  partner m a := if hi : threshold s < mass s m then T.column ⟨m, hi⟩ a else 0
  slice := fixedIndex P
  fixedSlice := fixed_axis A
  basis m _ hm n _ hn j k a a' := high_gram A ⟨m, hm⟩ ⟨n, hn⟩ j k a a'
  carries m _ h := by simpa only [dite_eq_left h] using T.carries ⟨m, h⟩
  stored m _ h a := by simpa only [dite_eq_left h] using T.stored ⟨m, h⟩ a
  sectors m _ h a := by simpa only [dite_eq_left h] using T.sectors ⟨m, h⟩ a
  whole m _ h j a := by
    let i : HighLevel s := ⟨m, h⟩
    rw [A.axis_high i j]
    exact (PhysicalLargeBodyProduct.large (A.inputs i a) (mass_pos i).le A.narrow).whole j
  support m _ h j a := by
    let i : HighLevel s := ⟨m, h⟩
    rw [A.axis_high i j]
    intro n
    filter_upwards [incoming (A.inputs i a) j n, full_axis_count A i j a n] with k hk hC σ hnz
    exact ⟨hk σ hnz, hC σ hnz⟩
  product m _ h j a := by
    let i : HighLevel s := ⟨m, h⟩
    rw [A.axis_high i j, dite_eq_left h]
    exact product (A.inputs i a) j

@[simp] theorem Assembly.partner_high (A : Assembly W T Cf) (i : HighLevel s) (a : P.partnerFrame.Index) :
    A.install.partner i.1 a = T.column i a := by simp [install, i.2]

end QG.Scalar.Microscopic.PhysicalInstalledPartnerBody
