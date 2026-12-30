import QG.Canonical.BlackHoles.PartnerBody
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyOpening
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

/-! Install the stored partner factor on the original raw body axes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open PhysicalFillingOpening (HighLevel)
open PhysicalLargeBodyOpening (Geometry)
open PhysicalLargeBodyProduct (Inputs column column_inner incoming product)
open BandFockProduct (join_support eq_of_coherent)
open private softHard_outside partnerMeas partner_region from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct
open private mass_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyOpening
open private high_level_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

set_option autoImplicit false

variable {c : Constants} {s : QG.ScalarModel.BH.IdleLaw.Setting} {b : Radius} {μ : Measure Mat3}

/-- The same character index used by the fixed slice of the installed partner. -/
def rawPartnerFixedIndex (D : PartnerFrame.Data s μ) : D.Index :=
  (⟨0, D.positive⟩, false, false)

variable {x : Realized c} {p : Body.Calibration b} {d : Mesh s} {τ C : ℝ}
  {base : ∀ m, Fin (dimension d m) → x.H.E}

/-- Read the base body's factors on a high level of the raw mesh. -/
abbrev rawPartnerLevel (large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (base m)) (i : HighLevel s) :=
  large i.1 (high_level_pos i.2) i.2

/-- The original base factors and the physical stored columns on the raw mesh. -/
structure RawPartnerAssembly (x : Realized c) (p : Body.Calibration b) (d : Mesh s)
    (D : PartnerFrame.Data s μ) (τ C Cf : ℝ) (base : ∀ m, Fin (dimension d m) → x.H.E)
    (large : ∀ m, 0 < m → threshold s < mass s m →
      BodyPlacement.Large x p s d.partner (mass s m) τ C (base m)) where
  col : HighLevel s → D.Index → x.H.E
  carries : ∀ i, PartnerFrame.Carries D x (col i)
  stored : ∀ i a, BodyPlacement.Partner x s d.partner (mass s i.1) τ C (col i a)
  sectors : ∀ i a, BodyPlacement.Supported x (col i a) (fun n _ _ =>
    n = PartnerBody.scalarCount a)
  geometry : Geometry (s := s) τ C Cf
  narrow : Cf ≤ C
  filled : ∀ i j, BodyPlacement.Filling x p (mass s i.1) τ Cf ((rawPartnerLevel large i).filling j)
  same : ∀ i j k, ⟪(rawPartnerLevel large i).filling j, (rawPartnerLevel large i).filling k⟫_ℂ =
    if j = k then 1 else 0
  distinct : ∀ i i', i ≠ i' → ∀ j k,
    ⟪(rawPartnerLevel large i).filling j, (rawPartnerLevel large i').filling k⟫_ℂ = 0
  base_partner : ∀ i j, (rawPartnerLevel large i).partner j = col i (rawPartnerFixedIndex D)

variable {D : PartnerFrame.Data s μ} {Cf : ℝ}
  {large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (base m)}

/-- The hard and filling factors are unchanged across all stored labels. -/
def RawPartnerAssembly.inputs (A : RawPartnerAssembly x p d D τ C Cf base large)
    (i : HighLevel s) (a : D.Index) :
    Inputs (x := x) p s d.partner (mass s i.1) τ C Cf (dimension d i.1) where
  filling := (rawPartnerLevel large i).filling
  hard := (rawPartnerLevel large i).hard
  partner _ := A.col i a
  filled := A.filled i
  phased := (rawPartnerLevel large i).phased
  stored _ := A.stored i a
  separation := A.geometry.separation i
  room := A.geometry.room i

private theorem full_axis_count (A : RawPartnerAssembly x p d D τ C Cf base large)
    (i : HighLevel s) (j : Fin (dimension d i.1)) (a : D.Index) :
    BodyPlacement.Supported x (column (A.inputs i a) j) (fun _ k _ =>
      (BodyPlacement.bandLegs c k (BodyPlacement.partnerBand s C)).card = PartnerBody.scalarCount a) := by
  let I := A.inputs i a
  let V := BodyPlacement.partnerBand s C
  have hR : BodyPlacement.Supported x (I.partner j) (fun n k _ =>
      n = PartnerBody.scalarCount a ∧ ∀ t, frequency c (k t) ∈ V) := by
    intro n
    filter_upwards [A.sectors i a n, partner_region (I.stored j) n] with k hs hk σ hnz
    exact ⟨hs σ hnz, hk σ hnz⟩
  intro n
  refine (join_support (partnerMeas s C) (softHard_outside I j) (partner_region (I.stored j))
    (softHard_outside I j) hR n).mono ?_
  intro k hk σ hnz
  obtain ⟨l, t, e, hL, ht, hT⟩ := hk σ hnz
  change ∀ u : Fin l, frequency c (k (e (.inl u))) ∉ V at hL
  change ∀ u : Fin t, frequency c (k (e (.inr u))) ∈ V at hT
  change (BodyPlacement.bandLegs c k V).card = _
  rw [BodyPlacement.bandLegs, Finset.card_eq_sum_ones, Finset.sum_filter, ← e.sum_comp,
    Fintype.sum_sum_type]
  simp [hL, hT, ht]

/-- Use the normalized product on high levels and the base axis below threshold. -/
def RawPartnerAssembly.axis (A : RawPartnerAssembly x p d D τ C Cf base large)
    (m : ℕ) (j : Fin (dimension d m)) (a : D.Index) : x.H.E :=
  if hi : threshold s < mass s m then column (A.inputs ⟨m, hi⟩ a) j else base m j

private theorem axis_high (A : RawPartnerAssembly x p d D τ C Cf base large)
    (i : HighLevel s) (j : Fin (dimension d i.1)) (a : D.Index) :
    A.axis i.1 j a = column (A.inputs i a) j := by
  rw [RawPartnerAssembly.axis, dite_eq_left i.2]

private theorem fixed_axis (A : RawPartnerAssembly x p d D τ C Cf base large)
    (m : ℕ) (j : Fin (dimension d m)) :
    A.axis m j (rawPartnerFixedIndex D) = base m j := by
  by_cases hi : threshold s < mass s m
  · let i : HighLevel s := ⟨m, hi⟩
    rw [axis_high A i j]
    apply eq_of_coherent
    intro g hg
    rw [product (A.inputs i (rawPartnerFixedIndex D)) j g hg,
      (rawPartnerLevel large i).product j g hg, A.base_partner i j]
    rfl
  · rw [RawPartnerAssembly.axis, dite_eq_right hi]

private theorem high_gram (A : RawPartnerAssembly x p d D τ C Cf base large)
    (i i' : HighLevel s) (j : Fin (dimension d i.1)) (k : Fin (dimension d i'.1))
    (a a' : D.Index) :
    ⟪A.axis i.1 j a, A.axis i'.1 k a'⟫_ℂ =
      if (i.1, j.val, a) = (i'.1, k.val, a') then 1 else 0 := by
  rw [axis_high A i j, axis_high A i' k,
    column_inner (A.inputs i a) (A.inputs i' a') (A.geometry.soft_hard i i') (A.geometry.soft_hard i' i)]
  change ⟪(rawPartnerLevel large i).filling j, (rawPartnerLevel large i').filling k⟫_ℂ *
    ⟪(rawPartnerLevel large i).hard, (rawPartnerLevel large i').hard⟫_ℂ *
    ⟪A.col i a, A.col i' a'⟫_ℂ = _
  by_cases hi : i = i'
  · subst i'
    rw [A.same i, inner_self_eq_norm_sq_to_K, (rawPartnerLevel large i).phased.2.1, (A.carries i).1 a a']
    by_cases hj : j = k <;> by_cases ha : a = a' <;>
      simp [hj, ha, Prod.mk.injEq, Fin.val_inj]
  · have hne : i.1 ≠ i'.1 := fun he => hi (Subtype.ext he)
    rw [A.distinct i i' hi]
    simp [hne]

/-- Install the literal physical product and the specified fixed slice. -/
def RawPartnerAssembly.install (A : RawPartnerAssembly x p d D τ C Cf base large) :
    PartnerBody.Data x p d D τ C base large where
  axis := A.axis
  partner m a := if hi : threshold s < mass s m then A.col ⟨m, hi⟩ a else 0
  slice := rawPartnerFixedIndex D
  fixedSlice := fixed_axis A
  basis m _ hm n _ hn j k a a' := high_gram A ⟨m, hm⟩ ⟨n, hn⟩ j k a a'
  carries m _ h := by simpa only [dite_eq_left h] using A.carries ⟨m, h⟩
  stored m _ h a := by simpa only [dite_eq_left h] using A.stored ⟨m, h⟩ a
  sectors m _ h a := by simpa only [dite_eq_left h] using A.sectors ⟨m, h⟩ a
  whole m _ h j a := by
    let i : HighLevel s := ⟨m, h⟩
    rw [axis_high A i j]
    exact (PhysicalLargeBodyProduct.large (A.inputs i a) (mass_pos i).le A.narrow).whole j
  support m _ h j a := by
    let i : HighLevel s := ⟨m, h⟩
    rw [axis_high A i j]
    intro n
    filter_upwards [incoming (A.inputs i a) j n, full_axis_count A i j a n] with k hk hC σ hnz
    exact ⟨hk σ hnz, hC σ hnz⟩
  product m _ h j a := by
    let i : HighLevel s := ⟨m, h⟩
    rw [axis_high A i j, dite_eq_left h]
    exact product (A.inputs i a) j

theorem RawPartnerAssembly.install_axis_high (A : RawPartnerAssembly x p d D τ C Cf base large)
    (i : HighLevel s) (j : Fin (dimension d i.1)) (a : D.Index) :
    A.install.axis i.1 j a = column (A.inputs i a) j :=
  axis_high A i j a

@[simp] theorem RawPartnerAssembly.partner_high (A : RawPartnerAssembly x p d D τ C Cf base large)
    (i : HighLevel s) (a : D.Index) :
    A.install.partner i.1 a = A.col i a := by
  simp [install, i.2]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
