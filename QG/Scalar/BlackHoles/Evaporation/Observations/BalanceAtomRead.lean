import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceWindow
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAlternatives
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockSpectrum

/-! The detector-restricted polygon atoms for the canonical balance. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.BH.IdleLaw
  (Link Placement Table Live Chart detector priceWindow levelWeight)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D}

/-- The portion of a polygon slot that passes the apparatus detector. -/
def balanceSlotSpace (N : Link D L) (R : ℝ) (s : Live B) (z : QG.ScalarModel.BH.IdleLaw.Slot) :
    Submodule ℂ x.H.E :=
  balanceWindowSpace N R s ⊓ (((N.image s).part z) - 1).ker

private theorem balanceSlotSpace_mem (N : Link D L) (R : ℝ) (s : Live B)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : x.H.E) :
    v ∈ balanceSlotSpace N R s z ↔
      v ∈ balanceWindowSpace N R s ∧ (N.image s).part z v = v := by
  simp only [balanceSlotSpace, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero]

/-- An admitted atom lies in the kept space and has no component in any
slot whose amount differs from its level. Rejected levels have zero range. -/
def balanceAtomSpace (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) :
    Submodule ℂ x.H.E :=
  if priceWindow R s (T.atKey s) m then
    balanceWindowSpace N R s ⊓
      ⨅ z : {z : QG.ScalarModel.BH.IdleLaw.Slot // z.amount ≠ m}, ((N.image s).part z.val).ker
  else ⊥

theorem balanceAtomSpace_mem (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ)
    (hm : priceWindow R s (T.atKey s) m) (v : x.H.E) :
    v ∈ balanceAtomSpace N R s m ↔
      v ∈ balanceWindowSpace N R s ∧ ∀ z : QG.ScalarModel.BH.IdleLaw.Slot, z.amount ≠ m → (N.image s).part z v = 0 := by
  simp only [balanceAtomSpace, ite_eq_left hm, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.forall]

theorem balanceAtomSpace_closed (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) :
    IsClosed (balanceAtomSpace N R s m : Set x.H.E) := by
  by_cases hm : priceWindow R s (T.atKey s) m
  · rw [balanceAtomSpace, ite_eq_left hm, Submodule.coe_inf, Submodule.coe_iInf]
    exact (balanceWindowSpace_closed N R s).inter
      (isClosed_iInter fun z => ((N.image s).part z.val).isClosed_ker)
  · simp [balanceAtomSpace, hm]

private instance atomComplete (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) :
    CompleteSpace (balanceAtomSpace N R s m) :=
  (balanceAtomSpace_closed N R s m).completeSpace_coe

private theorem balanceAtomSpace_le_window (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) :
    balanceAtomSpace N R s m ≤ balanceWindowSpace N R s := by
  by_cases hm : priceWindow R s (T.atKey s) m
  · rw [balanceAtomSpace, ite_eq_left hm]
    exact inf_le_left
  · simp [balanceAtomSpace, hm]

/-- The canonical atom is the orthogonal projection onto its detector-restricted
polygon level. The dilation for these readings is the original field space. -/
def balanceAtom (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) : Op x.H :=
  (balanceAtomSpace N R s m).starProjection

theorem balanceAtom_rejected (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ)
    (hm : ¬priceWindow R s (T.atKey s) m) : balanceAtom N R s m = 0 := by
  unfold balanceAtom
  have h : balanceAtomSpace N R s m = ⊥ := ite_eq_right hm
  apply ContinuousLinearMap.ext
  intro v
  have hv := (balanceAtomSpace N R s m).starProjection_apply_mem v
  have hz : balanceAtomSpace N R s m ≤ ⊥ := h.le
  simpa only [Submodule.mem_bot, zero_apply] using hz hv

private theorem slot_into_window (N : Link D L) (R : ℝ) (s : Live B)
    (hpart : ∀ z, Commute ((N.image s).part z) (balanceKeep N R s))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) {u : x.H.E} (hu : u ∈ balanceWindowSpace N R s) :
    (N.image s).part z u ∈ balanceSlotSpace N R s z := by
  refine (balanceSlotSpace_mem N R s z _).2 ⟨?_, ?_⟩
  · exact Submodule.starProjection_eq_self_iff.mp
      ((DFunLike.congr_fun (hpart z).eq u).symm.trans
        (congrArg ((N.image s).part z) (Submodule.starProjection_eq_self_iff.mpr hu)))
  · exact DFunLike.congr_fun ((N.image s).parts.1 z).2 u

private theorem slotSpace_le_atomSpace (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ)
    (hm : priceWindow R s (T.atKey s) m) (z : QG.ScalarModel.BH.IdleLaw.Slot) (hz : z.amount = m) :
    balanceSlotSpace N R s z ≤ balanceAtomSpace N R s m := by
  intro u hu
  obtain ⟨hu, hzu⟩ := (balanceSlotSpace_mem N R s z u).1 hu
  refine (balanceAtomSpace_mem N R s m hm u).2 ⟨hu, fun q hq => ?_⟩
  have hqz : q ≠ z := fun eq => hq (eq ▸ hz)
  rw [← hzu]
  exact DFunLike.congr_fun ((N.image s).parts.2.1 hqz) u

/-- The kept level is precisely the closed sum of the kept slots of its amount. -/
theorem balanceAtomSpace_grouped (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ)
    (hm : priceWindow R s (T.atKey s) m)
    (hpart : ∀ z, Commute ((N.image s).part z) (balanceKeep N R s)) :
    balanceAtomSpace N R s m =
      (⨆ z : {z : QG.ScalarModel.BH.IdleLaw.Slot // z.amount = m}, balanceSlotSpace N R s z.val).topologicalClosure := by
  let U := (⨆ z : {z : QG.ScalarModel.BH.IdleLaw.Slot // z.amount = m}, balanceSlotSpace N R s z.val).topologicalClosure
  apply le_antisymm
  · intro v hv
    obtain ⟨hK, hzero⟩ := (balanceAtomSpace_mem N R s m hm v).1 hv
    have hf := ((balanceWindowSpace_mem N R s v).1 hK).1
    have hs := (N.image s).parts.2.2 v
    rw [hf] at hs
    rw [← hs.tsum_eq]
    apply tsum_mem (Submodule.isClosed_topologicalClosure _)
    intro z
    by_cases hz : z.amount = m
    · have hle : balanceSlotSpace N R s z ≤ U :=
        (le_iSup (fun q : {q : QG.ScalarModel.BH.IdleLaw.Slot // q.amount = m} => balanceSlotSpace N R s q.val)
          ⟨z,hz⟩).trans (Submodule.le_topologicalClosure _)
      exact hle (slot_into_window N R s hpart z hK)
    · rw [hzero z hz]
      exact U.zero_mem
  · change U ≤ balanceAtomSpace N R s m
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro z
      exact slotSpace_le_atomSpace N R s m hm z.val z.property
    · exact balanceAtomSpace_closed N R s m

/-- Off-setting orthogonality follows from `Link.separate` and focus inclusion. -/
private theorem windowSpace_apart (N : Link D L) (R : ℝ) {s t : Live B}
    (hst : s ≠ t) : balanceWindowSpace N R s ⟂ balanceWindowSpace N R t := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  intro u hu v hv
  have hfu := ((balanceWindowSpace_mem N R s u).1 hu).1
  have hfv := ((balanceWindowSpace_mem N R t v).1 hv).1
  calc
    ⟪u, v⟫_ℂ = ⟪(N.image s).focus u, v⟫_ℂ := by rw [hfu]
    _ = ⟪u, (N.image s).focus v⟫_ℂ := (N.image s).projection.1.isSymmetric _ _
    _ = 0 := by
      rw [← hfv]
      have hzero : (N.image s).focus ((N.image t).focus v) = 0 :=
        DFunLike.congr_fun (N.separate hst) v
      rw [hzero, inner_zero_right]

/-- Both different settings and different levels at the same setting are
orthogonal. The cross-setting input is exactly `Link.separate`. -/
theorem balanceAtomSpace_apart (N : Link D L) (R : ℝ) :
    Pairwise (fun a b : Live B × ℕ => balanceAtomSpace N R a.1 a.2 ⟂
      balanceAtomSpace N R b.1 b.2) := by
  rintro ⟨s,m⟩ ⟨t,n⟩ hdiff
  by_cases hst : s = t
  · subst t
    have hmn : m ≠ n := fun he => hdiff (Prod.ext rfl he)
    by_cases hn : priceWindow R s (T.atKey s) n
    · by_cases hm : priceWindow R s (T.atKey s) m
      · apply Submodule.isOrtho_iff_inner_eq.mpr
        intro u hu v hv
        obtain ⟨hK, hu⟩ := (balanceAtomSpace_mem N R s m hm u).1 hu
        obtain ⟨_, hv⟩ := (balanceAtomSpace_mem N R s n hn v).1 hv
        have hfocus := ((balanceWindowSpace_mem N R s u).1 hK).1
        have hsum := (N.image s).parts.2.2 u
        rw [hfocus] at hsum
        have hzero (z : QG.ScalarModel.BH.IdleLaw.Slot) : ⟪(N.image s).part z u, v⟫_ℂ = 0 := by
          by_cases hz : z.amount = m
          · calc
              _ = ⟪u, (N.image s).part z v⟫_ℂ := ((N.image s).parts.1 z).1.isSymmetric _ _
              _ = 0 := by rw [hv z (fun he => hmn (hz.symm.trans he)), inner_zero_right]
          · rw [hu z hz, inner_zero_left]
        apply inner_eq_zero_symm.mp
        have hsum' := hsum.mapL (innerSL ℂ v)
        have hzero' (z : QG.ScalarModel.BH.IdleLaw.Slot) : ⟪v, (N.image s).part z u⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp (hzero z)
        exact hsum'.unique (by simpa only [innerSL_apply_apply, hzero'] using
          (hasSum_zero (α := ℂ) (β := QG.ScalarModel.BH.IdleLaw.Slot)))
      · simp [balanceAtomSpace, hm]
    · simp [balanceAtomSpace, hn]
  · exact (windowSpace_apart N R hst).mono
      (balanceAtomSpace_le_window N R s m) (balanceAtomSpace_le_window N R t n)

/-- Assemble the canonical alternatives once the before range is supplied
orthogonal to the admitted polygon atoms. -/
def balanceRangesFromPolygon (N : Link D L) (R : ℝ)
    (beforeSpace : Submodule ℂ x.H.E) (hclosed : IsClosed (beforeSpace : Set x.H.E))
    (hbefore : ∀ s m, priceWindow R s (T.atKey s) m →
      beforeSpace ⟂ balanceAtomSpace N R s m) : BalanceRanges x.H (Live B) where
  beforeSpace := beforeSpace
  atomSpace q := balanceAtomSpace N R q.1 q.2
  beforeClosed := hclosed
  atomClosed q := balanceAtomSpace_closed N R q.1 q.2
  beforeApart q := by
    by_cases hm : priceWindow R q.1 (T.atKey q.1) q.2
    · exact hbefore q.1 q.2 hm
    · simp [balanceAtomSpace, hm]
  atomApart := balanceAtomSpace_apart N R

/-- Reduction and identification on the actual kept polygon section. The last
field identifies the L² slot view with the restriction to its declared part. -/
structure BalanceSlotReductions (N : Link D L) (R : ℝ) (s : Live B) : Prop where
  keepPart : ∀ z, Commute ((N.image s).part z) (balanceKeep N R s)
  keepEvent : ∀ S, MeasurableSet S →
    Commute (balanceKeep N R s) ((balanceClockSpectrum x R).P S)
  partEvent : ∀ z S, MeasurableSet S → ∀ v, balanceKeep N R s v = v →
    (N.image s).part z ((balanceClockSpectrum x R).P S v) =
      (balanceClockSpectrum x R).P S ((N.image s).part z v)
  isolates : ∀ z v, balanceKeep N R s v = v →
    (N.image s).view z ((N.image s).part z v) = (N.image s).view z v

section Follows

variable (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ)

private theorem kept_atom (v : x.H.E) : balanceKeep N R s (balanceAtom N R s m v) =
    balanceAtom N R s m v := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact balanceAtomSpace_le_window N R s m
    ((balanceAtomSpace N R s m).starProjection_apply_mem v)

/-- Projection to the atom keeps the original detected slot at its level
and annihilates all other slot projections. -/
theorem balanceAtom_part
    (hm : priceWindow R s (T.atKey s) m)
    (hpart : ∀ z, Commute ((N.image s).part z) (balanceKeep N R s))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : x.H.E) :
    (N.image s).part z (balanceAtom N R s m v) =
      if z.amount = m then (N.image s).part z (balanceKeep N R s v) else 0 := by
  let A := balanceAtom N R s m
  let K := balanceKeep N R s
  let P := (N.image s).part z
  by_cases hz : z.amount = m
  · rw [ite_eq_left hz]
    change P (A v) = P (K v)
    apply ext_inner_left ℂ
    intro u
    have hpart' (y : x.H.E) : P (K y) = K (P y) := DFunLike.congr_fun (hpart z).eq y
    have hPs (u v : x.H.E) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ :=
      ((N.image s).parts.1 z).1.isSymmetric _ _
    have hKs (u v : x.H.E) : ⟪K u, v⟫_ℂ = ⟪u, K v⟫_ℂ :=
      (balanceKeep_window N R s).1.1.isSymmetric _ _
    have hAs (u v : x.H.E) : ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ :=
      (balanceAtomSpace N R s m).starProjection_isSymmetric _ _
    have hslot : A (P (K u)) = P (K u) := Submodule.starProjection_eq_self_iff.mpr
      (slotSpace_le_atomSpace N R s m hm z hz
        (slot_into_window N R s hpart z ((balanceWindowSpace N R s).starProjection_apply_mem u)))
    calc
      ⟪u, P (A v)⟫_ℂ = ⟪P u, A v⟫_ℂ := (hPs _ _).symm
      _ = ⟪K (P u), A v⟫_ℂ := by rw [hKs, kept_atom]
      _ = ⟪P (K u), A v⟫_ℂ := by rw [hpart']
      _ = ⟪P (K u), v⟫_ℂ := by rw [← hAs, hslot]
      _ = ⟪u, P (K v)⟫_ℂ := by rw [hpart', hKs, hPs]
  · rw [ite_eq_right hz]
    exact ((balanceAtomSpace_mem N R s m hm (A v)).1
      ((balanceAtomSpace N R s m).starProjection_apply_mem v)).2 z hz

private theorem starProjection_commutes_of_preserves {U : Submodule ℂ x.H.E}
    [U.HasOrthogonalProjection] {E : Op x.H} (hE : IsSelfAdjoint E)
    (h : ∀ v ∈ U, E v ∈ U) : Commute U.starProjection E := by
  let P := U.starProjection
  have hfix : P * (E * P) = E * P := by
    apply ContinuousLinearMap.ext
    intro v
    exact Submodule.starProjection_eq_self_iff.mpr (h _ (U.starProjection_apply_mem v))
  have hPs : IsSelfAdjoint P := isSelfAdjoint_starProjection U
  have hleft := congrArg star hfix
  simp only [star_mul, hE.star_eq, hPs.star_eq] at hleft
  change P * E = E * P
  rw [← hleft, mul_assoc, hfix]

/-- Every clock event reduces the admitted atom, given the reductions on the
kept section. -/
theorem balanceAtom_clock_commutes (h : BalanceSlotReductions N R s)
    (hm : priceWindow R s (T.atKey s) m) {S : Set Four} (hS : MeasurableSet S) :
    Commute (balanceAtom N R s m) ((balanceClockSpectrum x R).P S) := by
  let E := (balanceClockSpectrum x R).P S
  apply starProjection_commutes_of_preserves ((balanceClockSpectrum x R).symm S hS)
  intro v hv
  obtain ⟨hK, hzero⟩ := (balanceAtomSpace_mem N R s m hm v).1 hv
  have hk : balanceKeep N R s v = v := Submodule.starProjection_eq_self_iff.mpr hK
  apply (balanceAtomSpace_mem N R s m hm (E v)).2
  refine ⟨Submodule.starProjection_eq_self_iff.mp ?_, fun z hz => ?_⟩
  · exact (DFunLike.congr_fun (h.keepEvent S hS).eq v).trans (congrArg E hk)
  · exact (h.partEvent z S hS v hk).trans (by rw [hzero z hz, map_zero])

private theorem slotZero_integral (μ : Measure Mat3)
    (g : Lp x.H.E 2 (QG.Canonical.BH.IdleLaw.polygonMeasure μ)) (hg : g = 0)
    (S : Set Four) :
    (∫ a, ∫ k, ∫ ζ, ∫ y, if (ζ,k) ∈ S then ‖g (a,k,ζ,y)‖^2 else 0
      ∂volume ∂volume ∂volume ∂μ) = 0 := by
  have hzero : ∀ᵐ q ∂QG.Canonical.BH.IdleLaw.polygonMeasure μ, g q = 0 := by
    rw [hg]
    exact Lp.coeFn_zero _ _ _
  have hrows := Measure.ae_ae_of_ae_prod hzero
  apply integral_eq_zero_of_ae
  filter_upwards [hrows] with a ha
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with k hk
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hk] with ζ hζ
  apply integral_eq_zero_of_ae
  filter_upwards [hζ] with y hy
  simp [hy]

/-- The exact `Balance.follows` clause for the identity field isometry and
the canonical detector projection. -/
theorem balanceAtom_follows (h : BalanceSlotReductions N R s)
    (hm : priceWindow R s (T.atKey s) m) {S : Set Four} (hS : MeasurableSet S) :
    Commute (balanceAtom N R s m) ((balanceClockSpectrum x R).P S) ∧
    ∀ v, ‖(balanceClockSpectrum x R).P S (balanceAtom N R s m v)‖^2 =
      levelWeight (N.image s) (balanceKeep N R s v) m S := by
  refine ⟨balanceAtom_clock_commutes N R s m h hm hS, fun v => ?_⟩
  let a := balanceAtom N R s m v
  let k := balanceKeep N R s v
  have hk : balanceKeep N R s k = k := Submodule.starProjection_eq_self_iff.mpr
    ((balanceWindowSpace N R s).starProjection_apply_mem v)
  have ha := kept_atom N R s m v
  obtain ⟨hfocus, hdetector⟩ := ((balanceKeep_window N R s).2 a).1 ha
  change ‖(balanceClockSpectrum x R).P S a‖^2 = levelWeight (N.image s) k m S
  rw [balanceClockSpectrum_polygon (T.atKey s) (N.image s) hS hdetector hfocus, levelWeight]
  apply tsum_congr
  intro z
  by_cases hz : z.amount = m
  · rw [ite_eq_left hz]
    have hview : (N.image s).view z a = (N.image s).view z k := by
      rw [← h.isolates z a ha, balanceAtom_part N R s m hm h.keepPart z v,
        ite_eq_left hz]
      exact h.isolates z k hk
    simp only [hview]
  · rw [ite_eq_right hz]
    have hview : (N.image s).view z a = 0 := by
      rw [← h.isolates z a ha, balanceAtom_part N R s m hm h.keepPart z v,
        ite_eq_right hz, map_zero]
    exact slotZero_integral _ _ hview S

end Follows

/-- The grouped ranges use precisely the individual admitted projections. -/
theorem balanceRangesFromPolygon_atom (N : Link D L) (R : ℝ)
    (beforeSpace : Submodule ℂ x.H.E) (hclosed : IsClosed (beforeSpace : Set x.H.E))
    (hbefore : ∀ s m, priceWindow R s (T.atKey s) m →
      beforeSpace ⟂ balanceAtomSpace N R s m) (s : Live B) (m : ℕ) :
    (balanceRangesFromPolygon N R beforeSpace hclosed hbefore).atom s m =
      balanceAtom N R s m := rfl


end QG.Scalar.Evaporation
