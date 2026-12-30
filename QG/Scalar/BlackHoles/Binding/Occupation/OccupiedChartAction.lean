import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChart
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterActions

/-! The travelling action on the actual coefficient rows of the occupied chart. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedChartAction

open MovingCellSections (curry)
open MovingCellInternal (internal split)
open MovingReleaseFibre (extension_onPair)
open MovingDigitSupply (digits)
open OccupiedSynthesis (E)
open GlobalTableSpectrum (floor)
open OccupiedChart (extend sectionRead sectionRead_ae row apart unindex_eq)
open OccupiedReindex (unindex unindex_ae ae_joint_iff)

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} (μ : Measure Front.Fine)
    (S : Split x.H x.H x.H) {n : ℕ} (G : OccupiedAnalysis.Ordered x.H μ n)
    (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)

local notation "base" => (volume : Measure (ℝ × Space3))
local notation "fibre" => (μ.prod (volume : Measure ℝ))
local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

/-- The spectator axis is unchanged by the travelling operator on the full fibre. -/
theorem extend_action (T : Op x.H) (u : (internal x.H (digits a.scaleIndex)).E) :
    (S.right.pull T).compLpL 2 fibre (extend μ S G a ha u) =
      extend μ S G a ha ((split x.H (digits a.scaleIndex)).left.pull T u) := by
  let J := split x.H (digits a.scaleIndex)
  let D := (G {a with parity := false} rfl ha.1 ha.2).read a.parity
  let F := (extend μ S G a ha).toContinuousLinearMap
  have he : ((S.right.pull T).compLpL 2 fibre).comp F = F.comp (J.left.pull T) := by
    apply ContinuousLinearMap.ext_on J.full
    rintro _ ⟨t,d,rfl⟩
    change (S.right.pull T).compLpL 2 fibre (extend μ S G a ha (J.pair t d)) =
      extend μ S G a ha (J.left.pull T (J.pair t d))
    rw [J.first]
    apply Lp.ext
    filter_upwards [(S.right.pull T).coeFn_compLpL (extend μ S G a ha (J.pair t d)),
      extension_onPair J S D t d, extension_onPair J S D (T t) d] with e hT ht hTd
    change (S.right.pull T).compLpL 2 fibre (extend μ S G a ha (J.pair t d)) e =
      extend μ S G a ha (J.pair (T t) d) e
    rw [hT]
    change extend μ S G a ha (J.pair t d) e = S.pair (D d e) t at ht
    change extend μ S G a ha (J.pair (T t) d) e = S.pair (D d e) (T t) at hTd
    rw [ht, hTd, S.second]
  exact DFunLike.congr_fun he u

variable [SFinite μ] (b : ℝ)

/-- A bounded coefficient action commutes with restoring the original order and phase. -/
private theorem unindex_action (T : Op x.H) (u : Lp (Lp x.H.E 2 fibre) 2 base) :
    (S.right.pull T).compLpL 2 joint (unindex μ x.H a b u) =
      unindex μ x.H a b (((S.right.pull T).compLpL 2 fibre).compLpL 2 base u) := by
  let _ : MeasurableSpace x.H.E := borel _
  let _ : BorelSpace x.H.E := ⟨rfl⟩
  let A := S.right.pull T
  let F := A.compLpL 2 fibre
  let U := unindex μ x.H a b u
  let L := A.compLpL 2 joint U
  let R := unindex μ x.H a b (F.compLpL 2 base u)
  have hL : ∀ᵐ z : ℝ × Space3 ∂base, ∀ᵐ e : Front.Fine × ℝ ∂fibre,
      L (e.1,z.1,e.2,z.2) = A (U (e.1,z.1,e.2,z.2)) := by
    have hm : Measurable (fun p : JointIndex => A (U p)) :=
      A.continuous.measurable.comp (Lp.stronglyMeasurable U).measurable
    exact (ae_joint_iff μ (measurableSet_eq_fun
      (Lp.stronglyMeasurable L).measurable hm).nullMeasurableSet).mp (A.coeFn_compLpL U)
  apply Lp.ext
  change ∀ᵐ p ∂joint, L p = R p
  apply (ae_joint_iff μ (measurableSet_eq_fun (Lp.stronglyMeasurable L).measurable
    (Lp.stronglyMeasurable R).measurable).nullMeasurableSet).mpr
  filter_upwards [hL, unindex_ae μ x.H a b u,
    unindex_ae μ x.H a b (F.compLpL 2 base u), F.coeFn_compLpL u] with z hl hu hr hF
  have hF' : ∀ᵐ e ∂fibre, (F.compLpL 2 base u) z e = A (u z e) := by
    rw [hF]
    exact A.coeFn_compLpL (u z)
  filter_upwards [hl, hu, hr, hF'] with e hl hu hr hFe
  change U (e.1,z.1,e.2,z.2) = _ at hu
  change R (e.1,z.1,e.2,z.2) = _ at hr
  rw [hl, hu, hr, hFe, map_smul]

/-- The travelling operator acts on the original curried moving product. -/
theorem movingProduct (T : Op x.H) (v w : (E c n a).E) :
    ⟪row μ S G a ha b v, ((S.right.pull T).compLpL 2 joint) (row μ S G a ha b w)⟫_ℂ =
      ⟪curry x v, OccupiedOuterActions.act (digits a.scaleIndex) T (curry x w)⟫_ℂ := by
  let F := (S.right.pull T).compLpL 2 fibre
  let T' := (split x.H (digits a.scaleIndex)).left.pull T
  let v₁ := sectionRead μ S G a ha v
  let w₁ := sectionRead μ S G a ha w
  let w₂ := F.compLpL 2 base w₁
  let u₁ := curry x v
  let u₂ := T'.compLpL 2 base (curry x w)
  let U := unindex μ x.H a b
  have hTransport : (S.right.pull T).compLpL 2 joint (U w₁) = U w₂ :=
    unindex_action μ S a b T w₁
  change ⟪U v₁, (S.right.pull T).compLpL 2 joint (U w₁)⟫_ℂ = ⟪u₁,u₂⟫_ℂ
  calc
    _ = ⟪U v₁, U w₂⟫_ℂ := congrArg (fun q => ⟪U v₁,q⟫_ℂ) hTransport
    _ = ⟪v₁,w₂⟫_ℂ := U.inner_map_map v₁ w₂
    _ = ∫ z, ⟪v₁ z,w₂ z⟫_ℂ ∂base := L2.inner_def v₁ w₂
    _ = ∫ z, ⟪u₁ z,u₂ z⟫_ℂ ∂base := by
      apply integral_congr_ae
      filter_upwards [sectionRead_ae μ S G a ha v, sectionRead_ae μ S G a ha w,
        F.coeFn_compLpL w₁, T'.coeFn_compLpL (curry x w)] with z hL hR hF hT
      change ⟪v₁ z, w₂ z⟫_ℂ = ⟪u₁ z,u₂ z⟫_ℂ
      change v₁ z = extend μ S G a ha (u₁ z) at hL
      change w₁ z = extend μ S G a ha (curry x w z) at hR
      change w₂ z = F (w₁ z) at hF
      change u₂ z = T' (curry x w z) at hT
      rw [hL, hF, hR, hT, extend_action μ S G a ha T]
      exact (extend μ S G a ha).inner_map_map _ _
    _ = _ := (L2.inner_def u₁ u₂).symm

/-- On one time sign, travelling operators preserve orthogonality of distinct cells. -/
theorem movingProduct_apart (T : Op x.H) (a' : Cell)
    (ha' : floor n ≤ a'.scaleIndex ∧ a'.band.Nonempty)
    (hs : a.positive = a'.positive) (hne : a ≠ a')
    (v : (E c n a).E) (w : (E c n a').E) :
    ⟪row μ S G a ha b v, ((S.right.pull T).compLpL 2 joint) (row μ S G a' ha' b w)⟫_ℂ = 0 := by
  let F := (S.right.pull T).compLpL 2 fibre
  change ⟪unindex μ x.H a b (sectionRead μ S G a ha v),
    ((S.right.pull T).compLpL 2 joint) (unindex μ x.H a' b (sectionRead μ S G a' ha' w))⟫_ℂ = 0
  rw [unindex_action μ S a' b, unindex_eq (x := x) μ a b a' hs,
    LinearIsometryEquiv.inner_map_map, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [sectionRead_ae μ S G a ha v, sectionRead_ae μ S G a' ha' w,
    F.coeFn_compLpL (sectionRead μ S G a' ha' w)] with z hL hR hF
  change
    ⟪sectionRead μ S G a ha v z, (F.compLpL 2 base (sectionRead μ S G a' ha' w)) z⟫_ℂ = 0
  rw [hL, hF, hR, extend_action μ S G a' ha' T]
  exact apart μ S G a ha a' ha' hs hne _ _

end QG.Scalar.Binding.OccupiedChartAction
