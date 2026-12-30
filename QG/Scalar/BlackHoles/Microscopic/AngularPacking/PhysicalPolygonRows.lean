import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCentre
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMirror
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonScalar
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonScale
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

/-! The full row domain and physical inverse. The odd and even rows use
exactly the same frame, energy and momentum bounds. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open scoped Matrix Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonRows

open PhysicalPolygonMirror (pairedPatch unsigned isMirror signed)
open PhysicalPolygonGauge (patchMargin legGap)

/-- The physical windows are uniform on a live setting and independent of
the arm, mirror sign, frame and particular row. -/
def Windows (s : QG.ScalarModel.BH.IdleLaw.Setting) : Prop :=
  ∀ a : Row, a.energy ∈ Icc (reserve s / 2) (2 * reserve s) →
    ‖a.momentum‖ ≤ r s.1 ^ (3 / 4 : ℝ) →
    ‖a.scalar‖ ≤ 2 * r s.1 ^ (11 / 20 : ℝ) →
    0 < PhysicalPolygonScale.energy a ∧
    ‖a.momentum - a.scalar‖ ≤ PhysicalPolygonScale.energy a / 2 ∧
    ‖PhysicalPolygonScale.center a‖ ≤ PhysicalPolygonScale.energy a * patchMargin / 8 ∧
    ‖PhysicalPolygonScale.center a‖ ≤ PhysicalPolygonScale.energy a * patchMargin / 8 ∧
    r s.1 ^ (4 / 5 : ℝ) < PhysicalPolygonScale.energy a * patchMargin / 4

theorem eventually_windows {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j → Windows l.val :=
  PhysicalPolygonScale.eventually_live_row_bounds patchMargin patchMargin
    PhysicalPolygonGauge.patchMargin_pos PhysicalPolygonGauge.patchMargin_pos

/-- The domain uses the entire scalar fibre at every allowed frame, total
momentum, energy and shape. -/
def domain (s : QG.ScalarModel.BH.IdleLaw.Setting) (U : Set Shape41) (oddAt : Shape41 → Bool) (odd : Bool) : Set Row :=
  {a | spinFrame a.frame ∧ a.energy ∈ Icc (reserve s / 2) (2 * reserve s) ∧
    ‖a.momentum‖ ≤ r s.1 ^ (3 / 4 : ℝ) ∧ a.shape ∈ pairedPatch U ∧
    oddAt a.shape = odd ∧
    (if odd then PhysicalPolygonScalar.wave s a.scalar ≠ 0 else a.scalar = 0)}

private theorem spinFrame_measurable : MeasurableSet {g : Mat3 | spinFrame g} := by
  unfold spinFrame
  exact (isClosed_eq (by fun_prop : Continuous (fun g : Mat3 => g.transpose * g))
    continuous_const).measurableSet.inter
    (isClosed_eq (by fun_prop : Continuous Matrix.det) continuous_const).measurableSet

theorem domain_measurable (s : QG.ScalarModel.BH.IdleLaw.Setting) {U : Set Shape41} (hU : IsOpen U)
    {oddAt : Shape41 → Bool} (ho : Measurable oddAt) (odd : Bool) :
    MeasurableSet (domain s U oddAt odd) := by
  have hg : Measurable Row.frame := measurable_fst
  have hP : Measurable Row.momentum := measurable_fst.comp measurable_snd
  have hE : Measurable Row.energy := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable Row.shape := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hξ : Measurable Row.scalar := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hscalar : MeasurableSet {a : Row |
      if odd then PhysicalPolygonScalar.wave s a.scalar ≠ 0 else a.scalar = 0} := by
    cases odd
    · exact hξ (measurableSet_singleton 0)
    · exact ((PhysicalPolygonScalar.wave_smooth s 0).continuous.measurable.comp hξ)
        (measurableSet_singleton 0).compl
  exact (hg spinFrame_measurable).inter ((hE measurableSet_Icc).inter
    ((measurableSet_le (hP.norm) measurable_const).inter
     ((hy (PhysicalPolygonMirror.pairedPatch_open hU).measurableSet).inter
      (((ho.comp hy) (measurableSet_singleton odd)).inter hscalar))))

theorem domain_reflect {s : QG.ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41} (hpos : ∀ y ∈ U, 0 < y 0)
    {oddAt : Shape41 → Bool} (ho : ∀ y, oddAt (PhysicalPolygonMirror.mirror y) = oddAt y)
    {odd : Bool} {a : Row} (ha : a ∈ domain s U oddAt odd) :
    reflect PhysicalPolygonMirror.mirror a ∈ domain s U oddAt odd := by
  obtain ⟨hg, hE, hP, hy, hodd, hξ⟩ := ha
  refine ⟨hg, hE, ?_, PhysicalPolygonMirror.mirror_mapsTo hpos hy, ?_, ?_⟩
  · simpa only [reflect, Row.momentum, norm_neg] using hP
  · exact (ho a.shape).trans hodd
  · cases odd
    · simpa only [reflect, Row.scalar, Bool.false_eq_true, ite_false, neg_eq_zero] using hξ
    · change PhysicalPolygonScalar.wave s (-a.scalar) ≠ 0
      rw [PhysicalPolygonScalar.wave_even s a.scalar]
      exact hξ

private theorem scalar_bound {s : QG.ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41} {oddAt : Shape41 → Bool}
    {odd : Bool} {a : Row} (ha : a ∈ domain s U oddAt odd) :
    ‖a.scalar‖ ≤ 2 * r s.1 ^ (11 / 20 : ℝ) := by
  have hr : 0 < r s.1 := by unfold r; positivity
  have hξ := ha.2.2.2.2.2
  cases odd
  · change a.scalar = 0 at hξ
    rw [hξ, norm_zero]
    positivity
  · change PhysicalPolygonScalar.wave s a.scalar ≠ 0 at hξ
    exact (PhysicalPolygonScalar.wave_support hr (subset_tsupport _ hξ)).2.le

private theorem shape_gauge {U : Set Shape41} (hU : U ⊆ PhysicalPolygonMirror.positivePatch)
    {y : Shape41} (hy : y ∈ pairedPatch U) : bodyGauge (isMirror y) (PhysicalPolygonMirror.shape y) := by
  have hu := PhysicalPolygonMirror.unsigned_mem (fun z hz => (hU hz).2) hy
  have h := (PhysicalPolygonGauge.patch_regular (hU hu).1).1
  unfold PhysicalPolygonMirror.shape
  cases isMirror y <;> simpa only [bodyGauge, Bool.false_eq_true, ite_false, ite_true, neg_neg] using h

theorem margins {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool}
    {odd : Bool} {a : Row} (ha : a ∈ domain s U oddAt odd) :
    PhysicalPolygonScale.Margins (PhysicalPolygonMirror.shape a.shape) a patchMargin patchMargin := by
  have hu := PhysicalPolygonMirror.unsigned_mem (fun z hz => (hU hz).2) ha.2.2.2.1
  have hg := PhysicalPolygonGauge.patch_regular (hU hu).1
  obtain ⟨hE, hP, hN, hG, _⟩ := hw a ha.2.1 ha.2.2.1 (scalar_bound ha)
  refine ⟨ha.1, PhysicalPolygonMirror.shape_perimeter _, PhysicalPolygonGauge.patchMargin_pos,
    PhysicalPolygonGauge.patchMargin_pos, ?_, ?_, hE, hP, hN, hG⟩
  · intro j
    have hj := (hg.2.2.2.2.1 j).1.le
    unfold PhysicalPolygonMirror.shape
    cases isMirror a.shape <;> simpa only [ite_true, Bool.false_eq_true, ite_false, Pi.neg_apply, norm_neg] using hj
  · intro j
    have hj := (hg.2.2.2.2.2.1 j).le
    have h := (le_sub_iff_add_le.mp hj)
    unfold PhysicalPolygonMirror.shape
    cases isMirror a.shape <;>
      simpa only [legGap, ite_true, Bool.false_eq_true, ite_false, Pi.neg_apply, norm_neg, add_comm] using h

/-- The existing scale solver, used on the signed normalized polygon. -/
def scale (a : Row) : ℝ := PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape a.shape) a

private def anyDomain (s : QG.ScalarModel.BH.IdleLaw.Setting) (U : Set Shape41) (oddAt : Shape41 → Bool) : Set Row :=
  domain s U oddAt false ∪ domain s U oddAt true

/-- The measurable extension of the solved scale has arbitrary values
only outside the two physical row domains. -/
def chartScale (s : QG.ScalarModel.BH.IdleLaw.Setting) (U : Set Shape41) (oddAt : Shape41 → Bool) : Row → ℝ :=
  PhysicalPolygonScale.chartScale (anyDomain s U oddAt) (fun a => PhysicalPolygonMirror.shape a.shape)

theorem chartScale_eq {s : QG.ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41} {oddAt : Shape41 → Bool} {odd : Bool}
    {a : Row} (ha : a ∈ domain s U oddAt odd) : chartScale s U oddAt a = scale a :=
  PhysicalPolygonScale.chartScale_eq (show a ∈ anyDomain s U oddAt from by
    cases odd; exact Or.inl ha; exact Or.inr ha)

theorem chartScale_measurable {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41} (hU : IsOpen U)
    (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool}
    (ho : Measurable oddAt) : Measurable (chartScale s U oddAt) := by
  apply PhysicalPolygonScale.chartScale_measurable
    ((domain_measurable s hU ho false).union (domain_measurable s hU ho true))
    ((PhysicalPolygonMirror.shape_continuousOn (fun z hz => (hp hz).2)).comp
      (show Continuous Row.shape from continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))).continuousOn (fun a ha => by
          rcases ha with h | h <;> exact h.2.2.2.1))
  intro a ha
  rcases ha with h | h <;> exact margins hw hp h

/-- The physical inverse uses the given unshifted ordered momenta.
Its energy is the actual TT sum plus the scalar leg's norm. -/
def read (p : CarrierMomenta) : Row :=
  let z := PhysicalPolygonCentre.withScalar p
  let k := Fin.snoc z.1.2 (-∑ j, z.1.2 j)
  let h := PhysicalPolygonFrame.read k
  (h.1, z.1.1, (∑ j, ‖p.1 j‖) + ‖p.2‖, signed h.2.1 h.2.2.2, z.2)

private theorem signed_measurable : Measurable (fun p : Bool × Shape41 => signed p.1 p.2) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true))
    (PhysicalPolygonMirror.mirror_measurable.comp measurable_snd) measurable_snd

theorem read_measurable : Measurable read := by
  have hz := PhysicalPolygonCentre.withScalar.measurable
  have hk : Measurable (fun z : (Space3 × PhysicalPolygonCentre.FreeLegs) × Space3 =>
      (Fin.snoc z.1.2 (-∑ j, z.1.2 j) : Order)) := by
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      fun_prop
  have hf := PhysicalPolygonFrame.read_measurable.comp (hk.comp hz)
  refine (measurable_fst.comp hf).prodMk ((measurable_fst.comp (measurable_fst.comp hz)).prodMk
    ((by fun_prop : Measurable (fun p : CarrierMomenta => (∑ j, ‖p.1 j‖) + ‖p.2‖)).prodMk
      ((signed_measurable.comp ((measurable_fst.comp (measurable_snd.comp hf)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hf))))).prodMk
      (measurable_snd.comp hz))))

private theorem centered_closed (g : Mat3) (t : ℝ) {y : Order} (h : ∑ j, y j = 0) :
    ∑ j, PhysicalPolygonFrame.centered g t y j = 0 := by
  change (∑ j, t • (g.toEuclideanLin (y j))) = 0
  rw [← Finset.smul_sum, ← map_sum, h, map_zero, smul_zero]

private theorem complete_centered {k : Order} (hk : ∑ j, k j = 0) :
    Fin.snoc (fun j : Fin 15 => k j.castSucc) (-∑ j : Fin 15, k j.castSucc) = k := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.snoc_last]
    rw [Fin.sum_univ_castSucc] at hk
    exact (eq_neg_of_add_eq_zero_right hk).symm
  · simp only [Fin.snoc_castSucc]

/-- The physical read recovers the original row, including its exact
energy and signed shape coordinates. -/
theorem read_coordinates {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} {odd : Bool}
    {a : Row} (ha : a ∈ domain s U oddAt odd) :
    read (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt) a) = a := by
  let y := PhysicalPolygonMirror.shape a.shape
  let t := chartScale s U oddAt a
  let k := PhysicalPolygonFrame.centered a.frame t y
  have hclosed : ∑ j, y j = 0 := PhysicalPolygonMirror.shape_closed _
  have hsplit : PhysicalPolygonCentre.withScalar (coordinates PhysicalPolygonMirror.shape
      (chartScale s U oddAt) a) = ((a.momentum, fun j : Fin 15 => k j.castSucc), a.scalar) :=
    PhysicalPolygonCentre.withScalar_coordinates _ _ a hclosed
  have hspec := PhysicalPolygonScale.scale_spec (margins hw hU ha)
  have ht : 0 < t := by simpa only [t, chartScale_eq ha, scale] using hspec.1
  have hheight : height y a t + ‖a.scalar‖ = a.energy := by
    rw [show height y a t = PhysicalPolygonScale.energy a from by
      simpa only [y, t, chartScale_eq ha, scale] using hspec.2]
    exact sub_add_cancel _ _
  have hu := PhysicalPolygonMirror.unsigned_mem (fun z hz => (hU hz).2) ha.2.2.2.1
  have hk : PhysicalPolygonFrame.read k = (a.frame, isMirror a.shape, t, unsigned a.shape) :=
    PhysicalPolygonFrame.read_shape ha.1 ht (isMirror a.shape) (hU hu).1
  unfold read
  rw [hsplit]
  dsimp only
  rw [complete_centered (centered_closed a.frame t hclosed), hk]
  simp only [PhysicalPolygonMirror.signed_unsigned]
  change (a.frame, a.momentum, height y a t + ‖a.scalar‖, a.shape, a.scalar) = a
  rw [hheight]
  rfl

/-- The read and the forward map are inverse on the physical image. -/
theorem read_inverse {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} (odd : Bool) :
    MapsTo read (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt) '' domain s U oddAt odd)
      (domain s U oddAt odd) ∧
    LeftInvOn read (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt))
      (domain s U oddAt odd) ∧
    RightInvOn read (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt))
      (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt) '' domain s U oddAt odd) := by
  have hl : LeftInvOn read (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt))
      (domain s U oddAt odd) := fun _ ha => read_coordinates hw hU ha
  refine ⟨?_, hl, hl.rightInvOn_image⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (hl ha).symm ▸ ha

theorem coordinates_measurable {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : IsOpen U) (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool}
    (ho : Measurable oddAt) :
    Measurable (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt)) := by
  have hy : Measurable (fun a : Row => PhysicalPolygonMirror.shape a.shape) :=
    PhysicalPolygonMirror.shape_measurable.comp (show Measurable Row.shape by
      exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hs := chartScale_measurable hw hU hp ho
  unfold coordinates legs rotate Row.frame Row.momentum Row.scalar
  refine (Measurable.of_eval fun j => ?_).prodMk ?_
  · have hj := (measurable_pi_apply j).comp hy
    have hmul : Measurable (fun a : Row => a.1.mulVec (PhysicalPolygonMirror.shape a.shape j)) := by
      apply Measurable.of_eval
      intro i
      unfold Matrix.mulVec dotProduct
      apply Finset.measurable_sum
      intro k _
      have hG : Measurable (fun a : Row => a.1 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
      have hbody : Measurable (fun a : Row => PhysicalPolygonMirror.shape a.shape j k) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).measurable.comp hj
      exact hG.mul hbody
    have hlp := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp hmul
    have hp : Measurable (fun a : Row => a.2.1 - a.2.2.2.2) :=
      (measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hmean : Measurable (fun a : Row => (16 : ℝ)⁻¹ • (a.2.1 - a.2.2.2.2)) :=
      hp.const_smul ((16 : ℝ)⁻¹)
    exact hmean.add (hs.smul hlp)
  · exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem image_measurable {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : IsOpen U) (hp : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool}
    (ho : Measurable oddAt) (odd : Bool) :
    MeasurableSet (coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt) '' domain s U oddAt odd) := by
  let f := coordinates PhysicalPolygonMirror.shape (chartScale s U oddAt)
  have hr := read_inverse hw hp (oddAt := oddAt) odd
  have he : f '' domain s U oddAt odd = read ⁻¹' domain s U oddAt odd ∩ {p | f (read p) = p} := by
    ext p
    constructor
    · intro hp'
      exact ⟨hr.1 hp', hr.2.2 hp'⟩
    · intro hp'
      exact ⟨read p, hp'.1, hp'.2⟩
  rw [he]
  exact (read_measurable (domain_measurable s hU ho odd)).inter
    (measurableSet_eq_fun ((coordinates_measurable hw hU hp ho).comp read_measurable) measurable_id)

/-- The full physical regularity field for a row of either character. -/
theorem regular {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool} {odd : Bool}
    {a : Row} (ha : a ∈ domain s U oddAt odd) :
    spinFrame a.frame ∧ a.energy ∈ Icc (reserve s / 2) (2 * reserve s) ∧
    ‖a.momentum‖ ≤ r s.1 ^ (3 / 4 : ℝ) ∧ oddAt a.shape = odd ∧
    (if odd then ‖a.scalar‖ ∈ Ioo (r s.1 ^ (11 / 20 : ℝ)) (2 * r s.1 ^ (11 / 20 : ℝ))
      else a.scalar = 0) ∧
    bodyGauge (isMirror a.shape) (PhysicalPolygonMirror.shape a.shape) ∧
    (∑ j, PhysicalPolygonMirror.shape a.shape j) = 0 ∧
    (∑ j, ‖PhysicalPolygonMirror.shape a.shape j‖) = 1 ∧
    0 < chartScale s U oddAt a ∧
    height (PhysicalPolygonMirror.shape a.shape) a (chartScale s U oddAt a) = a.energy - ‖a.scalar‖ ∧
    StrictMono (fun j => ‖legs (PhysicalPolygonMirror.shape a.shape) a (chartScale s U oddAt a) j‖) ∧
    ∀ j, r s.1 ^ (4 / 5 : ℝ) < ‖legs (PhysicalPolygonMirror.shape a.shape) a (chartScale s U oddAt a) j‖ := by
  have hm := margins hw hU ha
  have hhigh := (hw a ha.2.1 ha.2.2.1 (scalar_bound ha)).2.2.2.2
  have hsp := PhysicalPolygonScale.scale_spec hm
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2.1, ?_, shape_gauge hU ha.2.2.2.1,
    PhysicalPolygonMirror.shape_closed _, PhysicalPolygonMirror.shape_perimeter _, ?_⟩
  · have hξ := ha.2.2.2.2.2
    cases odd
    · exact hξ
    · have hr : 0 < r s.1 := by unfold r; positivity
      exact PhysicalPolygonScalar.wave_support hr (subset_tsupport _ hξ)
  · rw [chartScale_eq ha]
    exact ⟨hsp.1, hsp.2, PhysicalPolygonScale.scale_ordered hm, PhysicalPolygonScale.scale_high_legs hm hhigh⟩

theorem chartScale_reflect {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) {U : Set Shape41}
    (hU : U ⊆ PhysicalPolygonMirror.positivePatch) {oddAt : Shape41 → Bool}
    (ho : ∀ y, oddAt (PhysicalPolygonMirror.mirror y) = oddAt y) {odd : Bool}
    {a : Row} (ha : a ∈ domain s U oddAt odd) :
    chartScale s U oddAt (reflect PhysicalPolygonMirror.mirror a) = chartScale s U oddAt a := by
  rw [chartScale_eq (domain_reflect (fun y hy => (hU hy).2) ho ha), chartScale_eq ha]
  unfold scale
  change PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape (PhysicalPolygonMirror.mirror a.shape))
    (reflect PhysicalPolygonMirror.mirror a) = _
  rw [PhysicalPolygonMirror.shape_mirror]
  exact PhysicalPolygonScale.scale_reflect (margins hw hU ha)

theorem hasScalarFiber {s : QG.ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41}
    {oddAt : Shape41 → Bool} {g : Mat3} (hg : spinFrame g) {P : Space3}
    (hP : ‖P‖ ≤ r s.1 ^ (3 / 4 : ℝ)) {ζ : ℝ} (hζ : ζ ∈ Icc (reserve s / 2) (2 * reserve s))
    {y : Shape41} (hy : y ∈ pairedPatch U) :
    {ξ | (g, P, ζ, y, ξ) ∈ domain s U oddAt (oddAt y)} =
      if oddAt y then {ξ | PhysicalPolygonScalar.wave s ξ ≠ 0} else {0} := by
  ext ξ
  simp only [domain, mem_ofPred_eq, Row.frame, Row.momentum, Row.energy, Row.shape, Row.scalar,
    hg, hζ, hP, hy, eq_self, true_and]
  cases oddAt y <;> rfl

end QG.Scalar.Microscopic.PhysicalPolygonRows
