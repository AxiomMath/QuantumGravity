import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedTransfer
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalArrival
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureMeasured

/-! Measured arrival supplies the finite calendar and normalized entry tests. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding total
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH (atExhaustion origin sourceEnd startTime)
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table activeKey arrive stopped)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference PhysicalShiftedWindow

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

/-- The fitted clock origin is negligible in the calendar's (R^3) units. -/
theorem visit_origin_eventually (B : QG.Canonical.BH.System v f J F) (i : Bool)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, |origin B.Y i R / R ^ 3| ≤ δ := by
  have hcenter := QG.Scalar.Barriers.aperture_measured_center_ratio B.Y i
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((3 / 2 : ℝ) / δ),
    (B.Y.time i).2, B.Y.active 1 (by norm_num),
    hcenter.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with R hR hlarge htime hactive hcenterR
  have hOrigin : 0 < origin B.Y i R := htime.1.1
  have hstart : startTime B R ≤ R ^ 2 := (le_abs_self _).trans (by
    simpa only [QG.Canonical.BH.startTime, id_eq, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using hactive)
  have hCenter : 0 ≤ B.Y.center i R :=
    ((div_pos_iff_of_pos_right hR).mp hcenterR).le
  have hStar : 0 ≤ uStar B.clock.s (B.Y.center i R) := by
    unfold uStar
    refine mul_nonneg (by positivity) (tsum_nonneg fun j => mul_nonneg (sq_nonneg _) ?_)
    exact ((B.clock.s.slow _ (by simp)).2.2 j).le
  have htime' : origin B.Y i R + uStar B.clock.s (B.Y.center i R) < 3 * startTime B R / 2 :=
    htime.2.1.2
  have hopen : origin B.Y i R ≤ (3 / 2) * R ^ 2 := by
    linarith only [htime', hStar, hstart]
  rw [abs_of_nonneg (div_nonneg hOrigin.le (pow_nonneg hR.le _))]
  calc
    _ ≤ (3 / 2) * R ^ 2 / R ^ 3 := div_le_div_of_nonneg_right hopen (pow_nonneg hR.le _)
    _ = (3 / 2) / R := by field_simp [hR.ne']
    _ ≤ δ := (div_le_iff₀ hR).mpr (by
      have hmul := (div_le_iff₀ hδ).mp hlarge
      rwa [mul_comm] at hmul)

private theorem timeScale_error {u e η τ : ℝ}
    (hu : |u - 1| ≤ η) (hη : η ≤ 1) (he : 0 ≤ e) (hτ : e ≤ τ) :
    |(1 + e) * u ^ 3 - 1| ≤ 7 * η + 8 * τ := by
  have hu₀ : 0 ≤ u := by linarith only [(abs_le.mp hu).1, hη]
  have hu₂ : u ≤ 2 := by linarith only [(abs_le.mp hu).2, hη]
  have hu_sq : u ^ 2 ≤ 4 := by
    exact (pow_le_pow_left₀ hu₀ hu₂ 2).trans_eq (by norm_num)
  have hu_cub : u ^ 3 ≤ 8 := by
    exact (pow_le_pow_left₀ hu₀ hu₂ 3).trans_eq (by norm_num)
  rw [show (1 + e) * u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) + e * u ^ 3 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (u - 1), abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + u + 1),
    abs_of_nonneg (by positivity : 0 ≤ e * u ^ 3)]
  have h₁ : |u - 1| * (u ^ 2 + u + 1) ≤ η * 7 :=
    mul_le_mul hu (by linarith only [hu_sq, hu₂]) (by positivity) ((abs_nonneg _).trans hu)
  have h₂ : e * u ^ 3 ≤ τ * 8 :=
    mul_le_mul hτ hu_cub (by positivity) (he.trans hτ)
  linarith only [h₁, h₂]

/-- On a matched key the measured launch bounds give the normalized
calendar, clock scale and both entry inequalities. The compact finite
design and its rate cap remain explicit. -/
theorem visitRetained_of_arrival_errors (T : Table B) (i : Bool) (S : CompactDesign)
    (a : Live B) {R radius b m cap η ε τ : ℝ}
    (hR : 0 < R) (hη : η ≤ 1) (hm : 0 ≤ m)
    (hdate : |opens a.val / R ^ 3 - sourceEnd B.pair i| ≤ ε)
    (htotal : |a.val.2.1 / R - 1| ≤ η)
    (hentry : |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ ε)
    (horigin : |origin B.Y i R / R ^ 3| + ε ≤ radius)
    (hscale : 7 * η + 8 * τ ≤ radius)
    (hupper : atExhaustion B.pair F i + ε ≤ 2 * (1 - η))
    (hlower : m * (1 + η) ≤ atExhaustion B.pair F i - ε)
    (hε : (T.atKey a).d.ε ≤ τ) (hfit : VisitDesignFit S (T.atKey a))
    (hcut : (T.atKey a).d.x₀ + 2 * S.margin ≤ b)
    (hcap : ∀ z ∈ Icc b m, z ^ 2 * mainMassRate (T.atKey a).d F z ≤ cap) :
    VisitRetained T i R S radius b m cap a := by
  let P := T.atKey a
  let M := a.val.2.1
  let E₀ := mass a.val P.initial
  have hM : 0 < M := (mul_pos (by norm_num : (0 : ℝ) < 0.45) (by unfold r; positivity)).trans_le
    a.property.2.1.1
  have hbounded := abs_le.mp htotal
  have hentry' := abs_le.mp hentry
  have hupper' : E₀ / R ≤ 2 * (M / R) := by linarith only [hupper, hbounded.1, hentry'.2]
  have hlower' : m * (M / R) ≤ E₀ / R := by
    have hc := mul_le_mul_of_nonneg_left (show M / R ≤ 1 + η by linarith only [hbounded.2]) hm
    linarith only [hc, hlower, hentry'.1]
  have hε₀ : 0 ≤ P.d.ε := P.d.allowed.2.2.2.2.2.1.1.le
  refine ⟨?_, ?_, hfit, ?_, hcut, ?_, hcap⟩
  · rw [add_div, add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add_right hdate _).trans horigin)
  · rw [visitTimeScale, mul_div_assoc, ← div_pow]
    exact (timeScale_error htotal hη hε₀ hε).trans hscale
  · apply (div_le_div_iff_of_pos_right hR).mp
    rwa [mul_div_assoc]
  · apply (le_div_iff₀ hM).mpr
    apply (div_le_div_iff_of_pos_right hR).mp
    rwa [mul_div_assoc]

/-- Intersect measured arrival with its original source total-mass test
before passing to the same live key. Only the finite mesh and rate
conditions on that key are used as design inputs. -/
theorem visitLaunchWeight_excluded_le_of_arrive (Z : Sorted N Occ i h) (S : CompactDesign)
    (radius b m cap : ℝ) {η ε τ sourceLoss arrivalLoss : ℝ}
    (harrive : arrive (T := T) Occ i h arrivalLoss ε)
    (hsource : 1 - sourceLoss ≤ (B.Y.μ (startTime B R) (visitBareLaunch Occ i h)).real
      (PhysicalArrival.sourceLabels B i R η))
    (hη : η ≤ 1) (hm : 0 ≤ m)
    (horigin : |origin B.Y i R / R ^ 3| + ε ≤ radius)
    (hscale : 7 * η + 8 * τ ≤ radius)
    (hupper : atExhaustion B.pair F i + ε ≤ 2 * (1 - η))
    (hlower : m * (1 + η) ≤ atExhaustion B.pair F i - ε)
    (hdesign : ∀ a ∈ Z.settings, |a.val.2.1 / R - 1| ≤ η →
      |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ ε →
      let P := T.atKey a
      P.d.ε ≤ τ ∧ VisitDesignFit S P ∧ P.d.x₀ + 2 * S.margin ≤ b ∧
        ∀ z ∈ Icc b m, z ^ 2 * mainMassRate P.d F z ≤ cap) :
    visitLaunchWeight L Occ i h (Z.settings \ visitRetainedKeys Z S radius b m cap) ≤
      sourceLoss + arrivalLoss := by
  let μ := B.Y.μ (startTime B R) (visitBareLaunch Occ i h)
  have hlaw := B.Y.actualLaw (startTime B R) (visitBareLaunch Occ i h)
  let : IsFiniteMeasure μ := hlaw.1
  have hket : ‖ket (0 : Fin 3)‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  have hnorm : ‖visitBareLaunch Occ i h‖ = 1 :=
    (((Occ.cols i R h).atTime (startTime B R)).norm_map _).trans hket
  have huniv : μ.real univ ≤ 1 := by
    simpa only [hnorm, one_pow] using hlaw.2.1
  let C : Set Tag := {l | |BH.total l / R - 1| ≤ η}
  have hC : MeasurableSet C := by
    have hfun : Measurable (fun l : Tag => |BH.total l / R - 1|) := by unfold BH.total; fun_prop
    exact measurableSet_le hfun measurable_const
  have hmass : 1 - sourceLoss ≤ μ.real C := hsource.trans
    (measureReal_mono (fun l (hl : l ∈ PhysicalArrival.sourceLabels B i R η) => hl.2.2.2.1))
  let A : Set Tag := {l | selected l ∧ active R l.1 ∧ ∃ hk : activeKey B (key l),
    let P := T.atKey ⟨key l, hk⟩
    |opens (key l) / R ^ 3 - sourceEnd B.pair i| +
      |stopped B (key l) / R - (1 - atExhaustion B.pair F i)| +
      |mass (key l) P.initial / R - atExhaustion B.pair F i| ≤ ε ∧
    Real.log P.orient ≤ R ^ 2 * (QG.Canonical.BH.oldEntropy B.pair F i (sourceEnd B.pair i) + ε)}
  have harr : 1 - arrivalLoss ≤ μ.real A := harrive.2.2 (ket 0) hket
  have hG : 1 - (sourceLoss + arrivalLoss) ≤ μ.real (A ∩ C) := by
    have hsum := measureReal_union_add_inter (μ := μ) (s := A) hC
    have hunit := (measureReal_mono (μ := μ) (subset_univ (A ∪ C))).trans huniv
    linarith only [hsum, hunit, harr, hmass]
  refine visitLaunchWeight_excluded_le Z S radius b m cap hG ?_
  intro l hl a ha hk
  obtain ⟨⟨_, _, hlive, hdates, _⟩, htotal⟩ := hl
  have he : (⟨key l, hlive⟩ : Live B) = a := Subtype.ext hk
  change |opens (key l) / R ^ 3 - sourceEnd B.pair i| +
    |stopped B (key l) / R - (1 - atExhaustion B.pair F i)| +
    |mass (key l) (T.atKey ⟨key l, hlive⟩).initial / R - atExhaustion B.pair F i| ≤ ε at hdates
  rw [he, hk] at hdates
  have htotal' : |a.val.2.1 / R - 1| ≤ η := by
    change |(key l).2.1 / R - 1| ≤ η at htotal
    rwa [hk] at htotal
  have hentry : |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ ε := by
    linarith only [hdates, abs_nonneg (opens a.val / R ^ 3 - sourceEnd B.pair i),
      abs_nonneg (stopped B a.val / R - (1 - atExhaustion B.pair F i))]
  have hdate : |opens a.val / R ^ 3 - sourceEnd B.pair i| ≤ ε := by
    linarith only [hdates, abs_nonneg (mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i),
      abs_nonneg (stopped B a.val / R - (1 - atExhaustion B.pair F i))]
  obtain ⟨hτ, hfit, hcut, hcap⟩ := hdesign a ha htotal' hentry
  exact visitRetained_of_arrival_errors T i S a ((zero_lt_one.trans Occ.floor).trans_le h)
    hη hm hdate htotal' hentry horigin hscale hupper hlower hτ hfit hcut hcap

end QG.Scalar.Microscopic.PhysicalCutCenter
