import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOrdering
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedUnindex

/-! Joint output of one physical occupied row on the common release measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedChart

open MovingCellSections (curry)
open MovingCellInternal (internal split)
open MovingReleaseFibre (extension extension_orthogonal extension_support)
open MovingDigitSupply (digits digits_pos)
open OccupiedSynthesis (E)
open GlobalTableSpectrum (floor)
open OccupiedReindex (unindex unindex_ae)
open private cellEvent cellEvent_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} (μ : Measure Front.Fine)
    (S : Split x.H x.H x.H) {n : ℕ} (G : OccupiedAnalysis.Ordered x.H μ n)
    (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)

local notation "base" => (volume : Measure (ℝ × Space3))
local notation "fibre" => (μ.prod (volume : Measure ℝ))
local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

def extend : (internal x.H (digits a.scaleIndex)).E →ₗᵢ[ℂ] Lp x.H.E 2 fibre :=
  extension (split x.H _) S
    ((G {a with parity := false} rfl ha.1 ha.2).read a.parity)

private def mapL2 {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : U →ₗᵢ[ℂ] V) :
    Lp U 2 base →ₗᵢ[ℂ] Lp V 2 base where
  toLinearMap := (T.toContinuousLinearMap.compLpL 2 base).toLinearMap
  norm_map' v := by
    let A := T.toContinuousLinearMap
    change ‖A.compLpL 2 base v‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable v) ?_)
    filter_upwards [A.coeFn_compLpL v] with z hz
    exact (congrArg norm hz).trans (T.norm_map (v z))

/-- The full complementary axis paired with the travelling state at fixed (d,P). -/
def sectionRead : (E c n a).E →ₗᵢ[ℂ] Lp (Lp x.H.E 2 fibre) 2 base :=
  (mapL2 (extend μ S G a ha)).comp (curryIsometry x a (floor n) (digits a.scaleIndex))

theorem sectionRead_ae (v : (E c n a).E) :
    ∀ᵐ z ∂base, sectionRead μ S G a ha v z = extend μ S G a ha (curry x v z) :=
  (extend μ S G a ha).toContinuousLinearMap.coeFn_compLpL (curry x v)

theorem support (u : (internal x.H (digits a.scaleIndex)).E) :
    ∀ᵐ e ∂fibre, extend μ S G a ha u e ≠ 0 → e.1.1.1 = a.dyad ∧ e.2 ∈ a.band := by
  let V := G {a with parity := false} rfl ha.1 ha.2
  exact extension_support (split x.H _) S (V.read a.parity) (cellEvent_measurable a)
    (OccupiedBasis.read_support V.vector V.ortho (cellEvent_measurable a) V.support a.parity) u

theorem apart (a' : Cell) (ha' : floor n ≤ a'.scaleIndex ∧ a'.band.Nonempty)
    (hs : a.positive = a'.positive) (hne : a ≠ a')
    (u : (internal x.H (digits a.scaleIndex)).E) (w : (internal x.H (digits a'.scaleIndex)).E) :
    ⟪extend μ S G a ha u, extend μ S G a' ha' w⟫_ℂ = 0 := by
  by_cases ht : a.dyad = a'.dyad ∧ a.index = a'.index
  · rcases a with ⟨j,s,p,i⟩
    rcases a' with ⟨j',s',p',i'⟩
    change s = s' at hs
    change j = j' ∧ i = i' at ht
    subst s'
    obtain ⟨rfl, rfl⟩ := ht
    let V := G ⟨j,s,false,i⟩ rfl ha.1 ha.2
    have hp : p ≠ p' := fun h => hne (by rw [h])
    cases p <;> cases p'
    · exact (hp rfl).elim
    · exact extension_orthogonal _ _ S _ _ (OccupiedBasis.read_orthogonal V.vector V.ortho) u w
    · exact inner_eq_zero_symm.mp
        (extension_orthogonal _ _ S _ _ (OccupiedBasis.read_orthogonal V.vector V.ortho) w u)
    · exact (hp rfl).elim
  · rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [support μ S G a ha u, support μ S G a' ha' w] with e he he'
    by_cases hu : extend μ S G a ha u e = 0
    · rw [hu, inner_zero_left, Pi.zero_apply]
    have hw : extend μ S G a' ha' w e = 0 := by
      by_contra h
      have hd := (he hu).1.symm.trans (he' h).1
      have hi := (MovingMesh.mem_band_iff.mp (he hu).2).2
      rw [hd] at hi
      exact ht ⟨hd, hi.symm.trans (MovingMesh.mem_band_iff.mp (he' h).2).2⟩
    rw [hw, inner_zero_right, Pi.zero_apply]

variable [SFinite μ] (b : ℝ)

/-- Restore the signed hard phase, both time variables and the original momentum. -/
def row : (E c n a).E →ₗᵢ[ℂ] Lp x.H.E 2 joint :=
  (unindex μ x.H a b).toLinearIsometry.comp (sectionRead μ S G a ha)

theorem row_ae (v : (E c n a).E) :
    ∀ᵐ z ∂base, ∀ᵐ e ∂fibre,
      row μ S G a ha b v (e.1,z.1,e.2,z.2) =
        a.phase b z.1 • extend μ S G a ha (curry x v z) e := by
  filter_upwards [unindex_ae μ x.H a b (sectionRead μ S G a ha v),
    sectionRead_ae μ S G a ha v] with z hz he
  rw [← he]
  exact hz

theorem row_supported (v : (E c n a).E) :
    ∀ᵐ p ∂joint, row μ S G a ha b v p ≠ 0 →
      0 < p.2.1 ∧ p.1.1.1 = a.dyad ∧ p.2.2.1 ∈ a.band := by
  let y := row μ S G a ha b v
  have hm : MeasurableSet {p : JointIndex | y p ≠ 0 →
      0 < p.2.1 ∧ p.1.1.1 = a.dyad ∧ p.2.2.1 ∈ a.band} := by
    simp only [ne_eq, imp_iff_not_or, not_not]
    have hzero : MeasurableSet {p | y p = 0} := (Lp.stronglyMeasurable y).measurableSet_eq_fun
      stronglyMeasurable_const
    have ht : MeasurableSet {p : JointIndex | 0 < p.2.1 ∧ p.1.1.1 = a.dyad ∧ p.2.2.1 ∈ a.band} :=
      ((measurable_fst.comp measurable_snd) measurableSet_Ioi).inter
        ((measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
          (cellEvent_measurable a))
    exact hzero.union ht
  apply (OccupiedReindex.ae_joint_iff μ hm.nullMeasurableSet).mpr
  filter_upwards [row_ae μ S G a ha b v, MovingSectionSupport.curry_zero_off_fibreDomain x v]
    with z hz hdom
  have hz0 : ∀ᵐ e ∂fibre, ¬a.fibreDomain (floor n) z.1 z.2 →
      extend μ S G a ha (curry x v z) e = 0 := by
    filter_upwards [Lp.coeFn_zero (E := x.H.E) 2 fibre] with e he h
    rw [hdom h, map_zero]
    exact he
  filter_upwards [hz, support μ S G a ha (curry x v z), hz0] with e he hs h0 hn
  have hv : extend μ S G a ha (curry x v z) e ≠ 0 := fun h =>
    hn (he.trans (by rw [h, smul_zero]))
  have hd : a.fibreDomain (floor n) z.1 z.2 := by
    by_contra h
    exact hv (h0 h)
  exact ⟨lt_trans (div_pos (OccupiedAnalysis.positive _) (by norm_num)) hd.2.2.1.1, hs hv⟩

/-- The phases agree across every mesh interval of a fixed time sign. -/
theorem unindex_eq (a' : Cell) (hs : a.positive = a'.positive) :
    unindex μ x.H a b = unindex μ x.H a' b := by
  rcases a with ⟨j,s,p,k⟩
  rcases a' with ⟨j',s',p',k'⟩
  change s = s' at hs
  subst s'
  rfl

theorem orthogonal (a' : Cell) (ha' : floor n ≤ a'.scaleIndex ∧ a'.band.Nonempty)
    (hs : a.positive = a'.positive) (hne : a ≠ a')
    (v : (E c n a).E) (w : (E c n a').E) :
    ⟪row μ S G a ha b v, row μ S G a' ha' b w⟫_ℂ = 0 := by
  change ⟪unindex μ x.H a b (sectionRead μ S G a ha v),
    unindex μ x.H a' b (sectionRead μ S G a' ha' w)⟫_ℂ = 0
  rw [unindex_eq (x := x) μ a b a' hs, LinearIsometryEquiv.inner_map_map, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [sectionRead_ae μ S G a ha v, sectionRead_ae μ S G a' ha' w] with z hz hz'
  rw [hz, hz']
  exact apart μ S G a ha a' ha' hs hne _ _

end QG.Scalar.Binding.OccupiedChart
