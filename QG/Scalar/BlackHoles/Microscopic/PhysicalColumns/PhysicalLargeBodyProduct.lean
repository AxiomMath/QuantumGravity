import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads
import QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale

/-! Install the actual large body by composing two physical band products. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalLargeBodyProduct

open BandFockProduct LargeBodyReads

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {s : IdleLaw.Setting} {e m τ C Cf : ℝ}

private abbrev region (c : Constants) (I : Set ℝ) := frequency c ⁻¹' I

private theorem region_measurable {I : Set ℝ} (h : MeasurableSet I) :
    MeasurableSet (region c I) :=
  h.preimage (continuous_const.mul continuous_norm).measurable

private theorem fully_in {I : Set ℝ} {v : x.H.E} {A : ∀ n, Shell n → Spins n → Prop}
    (h : BodyPlacement.Supported x v A)
    (hI : ∀ n k σ, A n k σ → ∀ j, frequency c (k j) ∈ I) :
    InRegion x (region c I) v := fun n => (h n).mono fun k hk σ hv => hI n k σ (hk σ hv)

private theorem outside {I J : Set ℝ} {v : x.H.E} (h : InRegion x (region c I) v)
    (hd : Disjoint I J) : InRegion x (region c J)ᶜ v :=
  InRegion.mono x h (fun _ hp => Set.disjoint_left.mp hd hp)

private theorem soft_region {v : x.H.E} (h : BodyPlacement.Filling x p m τ Cf v) :
    InRegion x (region c (soft m)) v :=
  fully_in (filling_support h) fun _ _ _ h i => (h.1 i).elim Or.inl (fun h => Or.inr h.1)

private theorem hard_region {v : x.H.E} (h : BodyPlacement.Hard x b m τ C v) :
    InRegion x (region c (Body.hardBand m)) v :=
  fully_in (hard_support h) fun _ _ _ h i => (h.2.1 i).2

private theorem partner_region {v : x.H.E} (h : BodyPlacement.Partner x s e m τ C v) :
    InRegion x (region c (BodyPlacement.partnerBand s C)) v :=
  fully_in (partner_support h) fun _ _ _ h i => (h.2.1 i).2

private theorem join_union {V L R : Set Space3} {v w : x.H.E}
    (hV : MeasurableSet V) (hv : InRegion x Vᶜ v) (hw : InRegion x V w)
    (hl : InRegion x L v) (hr : InRegion x R w) :
    InRegion x (L ∪ R) (join hV hv hw) := by
  intro n
  filter_upwards [join_support hV hv hw hl hr n] with k hk σ hσ j
  obtain ⟨_, _, E, h₁, h₂⟩ := hk σ hσ
  obtain ⟨j, rfl⟩ := E.surjective j
  rcases j with j | j
  · exact Or.inl (h₁ j)
  · exact Or.inr (h₂ j)

private theorem filling_widen {v : x.H.E} (hm : 0 ≤ m) (hC : Cf ≤ C)
    (h : BodyPlacement.Filling x p m τ Cf v) : BodyPlacement.Filling x p m τ C v := by
  have ha : 0 ≤ BodyPlacement.nearestScale m := by
    rw [QG.Scalar.Binding.nearestScale_eq hm]
    split <;> positivity
  refine ⟨h.1, h.2.1, fun n => ?_⟩
  filter_upwards [filling_support h n] with k hk σ hv
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hk σ hv
  exact ⟨h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg m)),
    h₄.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ha _)),
    h₅.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hm _))⟩

/-- Input columns for one level. The hard shell is common across the level. -/
structure Inputs (p : Body.Calibration b) (s : IdleLaw.Setting) (e m τ C Cf : ℝ) (d : ℕ) where
  filling : Fin d → x.H.E
  hard : x.H.E
  partner : Fin d → x.H.E
  filled : ∀ j, BodyPlacement.Filling x p m τ Cf (filling j)
  phased : BodyPlacement.Hard x b m τ C hard
  stored : ∀ j, BodyPlacement.Partner x s e m τ C (partner j)
  separation : Separation s m C
  room : MomentumRoom m τ C Cf

variable {d d' : ℕ} {m' : ℝ}

private theorem hardMeas (m : ℝ) : MeasurableSet (region c (Body.hardBand m)) :=
  region_measurable measurableSet_Ioo

private theorem partnerMeas (s : IdleLaw.Setting) (C : ℝ) :
    MeasurableSet (region c (BodyPlacement.partnerBand s C)) :=
  region_measurable measurableSet_Icc

private def softHard (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d) : x.H.E :=
  join (hardMeas m) (outside (soft_region (I.filled j)) I.separation.soft_hard)
    (hard_region I.phased)

private theorem softHard_region (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d) :
    InRegion x (region c (soft m ∪ Body.hardBand m)) (softHard I j) :=
  join_union _ _ _ (soft_region (I.filled j)) (hard_region I.phased)

private theorem softHard_outside (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d) :
    InRegion x (region c (BodyPlacement.partnerBand s C))ᶜ (softHard I j) :=
  outside (softHard_region I j)
    (disjoint_union_left.mpr ⟨I.separation.soft_partner, I.separation.hard_partner⟩)

/-- The normalized physical column on the original Fock carrier. -/
def column (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d) : x.H.E :=
  join (partnerMeas s C) (softHard_outside I j) (partner_region (I.stored j))

theorem product (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d) :
    BodyPlacement.Product x (column I j) (I.filling j) I.hard (I.partner j) := by
  intro f hf
  rw [column, join_coherent _ _ _ hf, softHard, join_coherent _ _ _ hf]

private theorem column_split (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d) :
    BodyPlacement.Supported x (column I j) (SplitTest
      (SplitTest (FillingTest c p m τ Cf) (HardTest c m τ C))
      (PartnerTest c s e m τ C)) :=
  join_support _ _ _ (join_support _ _ _ (filling_support (I.filled j)) (hard_support I.phased))
    (partner_support (I.stored j))

theorem incoming (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d) :
    BodyPlacement.Supported x (column I j) (fun n k σ => incomingShell (c := c) p s m τ C n k σ) :=
  fun n => (column_split I j n).mono fun _ hk σ hv => (read I.separation I.room (hk σ hv)).2

/-- The checked factors and their exact product, with the widened filling
budget used in the canonical record. -/
def large (I : Inputs (x := x) p s e m τ C Cf d) (hm : 0 ≤ m) (hC : Cf ≤ C) :
    BodyPlacement.Large x p s e m τ C (column I) where
  hard := I.hard
  filling := I.filling
  partner := I.partner
  phased := I.phased
  filled j := filling_widen hm hC (I.filled j)
  stored := I.stored
  whole j n := (column_split I j n).mono fun _ hk σ hv => (read I.separation I.room (hk σ hv)).1
  product := product I

private theorem softHard_coherent (I : Inputs (x := x) p s e m τ C Cf d) (j : Fin d)
    {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f,softHard I j⟫_ℂ = ⟪x.F.expVec f,I.filling j⟫_ℂ * ⟪x.F.expVec f,I.hard⟫_ℂ :=
  join_coherent _ _ _ hf

/-- The Gram factors exactly, also across levels when both hard shells
fit a common cut disjoint from both soft ranges. -/
theorem column_inner (I : Inputs (x := x) p s e m τ C Cf d)
    (I' : Inputs (x := x) p s e m' τ C Cf d')
    (h : Disjoint (soft m) (Body.hardBand m'))
    (h' : Disjoint (soft m') (Body.hardBand m)) (j : Fin d) (j' : Fin d') :
    ⟪column I j, column I' j'⟫_ℂ =
      ⟪I.filling j, I'.filling j'⟫_ℂ * ⟪I.hard, I'.hard⟫_ℂ * ⟪I.partner j, I'.partner j'⟫_ℂ := by
  let K := Body.hardBand m ∪ Body.hardBand m'
  have hK : MeasurableSet (region c K) := region_measurable (measurableSet_Ioo.union measurableSet_Ioo)
  have hL := outside (soft_region (I.filled j))
    (disjoint_union_right.mpr ⟨I.separation.soft_hard, h⟩ : Disjoint (soft m) K)
  have hL' := outside (soft_region (I'.filled j'))
    (disjoint_union_right.mpr ⟨h', I'.separation.soft_hard⟩ : Disjoint (soft m') K)
  have hR : InRegion x (region c K) I.hard := InRegion.mono x (hard_region I.phased) (fun _ => Or.inl)
  have hR' : InRegion x (region c K) I'.hard := InRegion.mono x (hard_region I'.phased) (fun _ => Or.inr)
  have he : softHard I j = join hK hL hR := eq_of_coherent fun f hf =>
    (softHard_coherent I j hf).trans (join_coherent hK hL hR hf).symm
  have he' : softHard I' j' = join hK hL' hR' := eq_of_coherent fun f hf =>
    (softHard_coherent I' j' hf).trans (join_coherent hK hL' hR' hf).symm
  rw [column, column, join_inner, he, he', join_inner]

theorem same_level_gram (I : Inputs (x := x) p s e m τ C Cf d)
    (hf : ∀ j k, ⟪I.filling j,I.filling k⟫_ℂ = if j = k then 1 else 0) (j k : Fin d) :
    ⟪column I j,column I k⟫_ℂ = if j = k then 1 else 0 := by
  rw [column_inner I I I.separation.soft_hard I.separation.soft_hard, hf]
  by_cases hj : j = k
  · subst k
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      I.phased.2.1, (I.stored j).1]
    norm_num
  · simp [hj]

end QG.Scalar.Microscopic.PhysicalLargeBodyProduct
