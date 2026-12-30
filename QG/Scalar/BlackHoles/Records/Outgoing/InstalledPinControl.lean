import QG.Scalar.BlackHoles.Records.Outgoing.FieldGram
import QG.Scalar.BlackHoles.Records.OpticalTransport.PlacedArmingCommutation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The switched housing correction on the placed kit, with a coherent
bound for its restriction to the full empty soft sector. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace ContDiff ComplexOrder

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ}
variable {H : HousingTensor G} {P : PortBank T}

private def pinRise (a b q : ℝ) : ℝ :=
  Real.smoothTransition ((q - a) / (b - a))

/-- The correction rises in the scheduled entrance interval, remains
on throughout the return, and falls in the interval after the return. -/
def pinScale (on ready returned stop q : ℝ) : ℝ :=
  pinRise on ready q * pinRise (-stop) (-returned) (-q)

theorem pinScale_smooth (on ready returned stop : ℝ) :
    ContDiff ℝ ∞ (pinScale on ready returned stop) := by
  unfold pinScale pinRise
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem pinScale_mem (on ready returned stop q : ℝ) :
    pinScale on ready returned stop q ∈ Icc (0 : ℝ) 1 := by
  unfold pinScale pinRise
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

private theorem pinRise_one {a b q : ℝ} (hab : a < b) (h : b ≤ q) :
    pinRise a b q = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith))

private theorem pinRise_zero {a b q : ℝ} (hab : a < b) (h : q ≤ a) :
    pinRise a b q = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hab).le)

theorem pinScale_one {on ready returned stop q : ℝ} (hon : on < ready)
    (hstop : returned < stop) (hq : q ∈ Icc ready returned) :
    pinScale on ready returned stop q = 1 := by
  have hq' : -returned ≤ -q := neg_le_neg hq.2
  rw [pinScale, pinRise_one hon hq.1, pinRise_one (neg_lt_neg hstop) hq', one_mul]

theorem pinScale_zero_before {on ready returned stop q : ℝ}
    (hon : on < ready) (hq : q ≤ on) : pinScale on ready returned stop q = 0 := by
  rw [pinScale, pinRise_zero hon hq, zero_mul]

theorem pinScale_zero_after {on ready returned stop q : ℝ}
    (hstop : returned < stop) (hq : stop ≤ q) : pinScale on ready returned stop q = 0 := by
  rw [pinScale, pinRise_zero (neg_lt_neg hstop) (neg_le_neg hq), mul_zero]

theorem pinScale_support {on ready returned stop : ℝ} (hon : on < ready)
    (hstop : returned < stop) :
    tsupport (pinScale on ready returned stop) ⊆ Icc on stop := by
  apply closure_minimal _ isClosed_Icc
  intro q hq
  exact ⟨le_of_not_gt fun h => hq (pinScale_zero_before hon h.le),
    le_of_not_gt fun h => hq (pinScale_zero_after hstop h.le)⟩

theorem pinScale_antitone {on ready returned stop : ℝ} (hon : on < ready)
    (hr : ready ≤ returned) (hstop : returned < stop) :
    AntitoneOn (pinScale on ready returned stop) (Ici returned) := by
  intro a ha b hb hab
  rw [pinScale, pinScale, pinRise_one hon (hr.trans ha), pinRise_one hon (hr.trans hb),
    one_mul, one_mul]
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right (neg_le_neg hab) _) (by linarith))

/-- The field isometry for the entire empty sector, including every
allowed soft excitation. -/
def emptySoftIso (H : HousingTensor G) : Iso H.modes x.H :=
  x.J.toLinearIsometry.comp H.softIso

private theorem emptySoft_projector_field (a : JointColumn H P) :
    projector (emptySoftIso H) a.field = if a.level.isSome then 0 else a.field := by
  cases hl : a.level with
  | none =>
    have hf : a.field = (emptySoftIso H) a.soft := by
      simp [JointColumn.field, hl, emptySoftIso]
    rw [hf]
    change (emptySoftIso H) ((emptySoftIso H).toContinuousLinearMap.adjoint
      ((emptySoftIso H) a.soft)) = _
    rw [adjointIso]
    rfl
  | some r =>
    have horth : (emptySoftIso H).toContinuousLinearMap.adjoint a.field = 0 := by
      apply ext_inner_right ℂ
      intro w
      rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_adjoint]
      simp only [JointColumn.field, hl]
      change ⟪x.J (G.V r.1.val (ket r.2) (H.softIso a.soft)), x.J (H.softIso w)⟫_ℂ = 0
      rw [LinearIsometryEquiv.inner_map_map]
      exact housing_soft_inner_eq_zero H r a.soft w
    simp [projector, horth]

private abbrev placedSplit (E : Base x d R) := transportSplit E.kit.split E.placed.symm

/-- The actual field correction on the original placed carrier. -/
def installedPinControl (E : Base x d R) (G : Housing M d R s₀ C δ)
    (on returned stop q : ℝ) : Op E.kit.H :=
  pinScale on (loadTime R + 2) returned stop q • (placedSplit E).left.pull G.correction

theorem installedPinControl_smooth (E : Base x d R) (G : Housing M d R s₀ C δ)
    (on returned stop : ℝ) : ContDiff ℝ ∞ (installedPinControl E G on returned stop) :=
  (pinScale_smooth _ _ _ _).smul contDiff_const

theorem installedPinControl_zero_before (E : Base x d R) (G : Housing M d R s₀ C δ)
    {on returned stop q : ℝ} (hon : on < loadTime R + 2) (hq : q ≤ on) :
    installedPinControl E G on returned stop q = 0 := by
  rw [installedPinControl, pinScale_zero_before hon hq, zero_smul]

private theorem split_pull_nonneg (J : Split x.H E.kit.equipment E.kit.H) {U : Op x.H} (hU : 0 ≤ U) :
    0 ≤ J.left.pull U := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro v
  have hu := (ContinuousLinearMap.nonneg_iff_isPositive.mp hU).inner_nonneg_right
  have hp : MatrixPositive (fun _ _ : Fin 1 => U) := fun a => by simpa using hu (a 0)
  have h : 0 ≤ ⟪v, J.left.pull U v⟫_ℂ := by
    simpa using J.left.cp 1 (fun _ _ => U) hp (fun _ => v)
  have h' : 0 ≤ ⟪J.left.pull U v, v⟫_ℂ := by
    rw [← inner_conj_symm (J.left.pull U v) v]
    rw [Complex.nonneg_iff] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [Complex.conj_im, ← h.2, neg_zero]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h'
  exact ⟨Complex.ext rfl (by simp [him]), hre⟩

theorem installedPinControl_positive_norm (E : Base x d R) (G : Housing M d R s₀ C δ)
    (on returned stop q : ℝ) :
    0 ≤ installedPinControl E G on returned stop q ∧
      ‖installedPinControl E G on returned stop q‖ ≤ C * (loan d.ζ R) ^ (-3 / 2 : ℝ) := by
  let k := pinScale on (loadTime R + 2) returned stop q
  have hk : k ∈ Icc (0 : ℝ) 1 := pinScale_mem _ _ _ _ _
  constructor
  · change 0 ≤ (k : ℂ) • (placedSplit E).left.pull G.correction
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp (split_pull_nonneg (placedSplit E)
        G.tune.1)).smul_of_nonneg (by exact_mod_cast hk.1))
  · change ‖k • (placedSplit E).left.pull G.correction‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hk.2).trans
      (pullNorm (placedSplit E).left.toOperation _)).trans G.tune.2.1

private theorem pinCore_difference (a : JointColumn H P) :
    (placedSplit E).left.pull G.correction a.vector -
        (if a.level.isSome then a.pinTarget else 0) =
      (placedSplit E).left.pull (G.correction * projector (emptySoftIso H)) a.vector := by
  let J := placedSplit E
  let w := E.extras.pair (P.sector a.armed (loanUp d R a.level) a.number a.rest) a.rotor
  change J.left.pull G.correction (J.pair a.field w) -
      (if a.level.isSome then J.pair (G.correction a.field) w else 0) =
    J.left.pull (G.correction * projector (emptySoftIso H)) (J.pair a.field w)
  rw [J.first, J.first, mul_apply_eq_comp, emptySoft_projector_field]
  cases a.level.isSome
  · simp
  · simp only [ite_true, sub_self, map_zero]
    exact (map_zero (pairWith J w)).symm

/-- A single field norm bounds rejection coherently, including arbitrary
superpositions of the empty and occupied columns and all spectators. -/
theorem installedPinControl_tracks (H : HousingTensor G) (P : PortBank T)
    (hsoft : ‖G.correction * projector (emptySoftIso H)‖ ≤ δ)
    (on returned stop q : ℝ) (N : ℕ) (a : Fin N → JointColumn H P) (α : Fin N → ℂ) :
    let input := ∑ i, α i • (a i).vector
    let target := ∑ i, if (a i).level.isSome then α i • (a i).pinTarget else 0
    ‖installedPinControl E G on returned stop q input -
        pinScale on (loadTime R + 2) returned stop q • target‖ ≤ δ * ‖input‖ := by
  intro input target
  let J := placedSplit E
  let k := pinScale on (loadTime R + 2) returned stop q
  let A := J.left.pull G.correction
  let B := J.left.pull (G.correction * projector (emptySoftIso H))
  have he : A input - target = B input := by
    change A (∑ i, α i • (a i).vector) -
      (∑ i, if (a i).level.isSome then α i • (a i).pinTarget else 0) =
      B (∑ i, α i • (a i).vector)
    simp only [map_sum, map_smul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ht : (if (a i).level.isSome then α i • (a i).pinTarget else 0) =
        α i • (if (a i).level.isSome then (a i).pinTarget else 0) := by
      split <;> simp_all
    rw [ht, ← smul_sub, pinCore_difference]
  change ‖k • A input - k • target‖ ≤ _
  have hk : k ∈ Icc (0 : ℝ) 1 := pinScale_mem _ _ _ _ _
  rw [← smul_sub, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk.1]
  calc
    k * ‖B input‖ ≤ ‖B input‖ := mul_le_of_le_one_left (norm_nonneg _) hk.2
    _ ≤ ‖B‖ * ‖input‖ := B.le_opNorm _
    _ ≤ δ * ‖input‖ := mul_le_mul_of_nonneg_right
      ((pullNorm J.left.toOperation _).trans hsoft) (norm_nonneg _)

/-- The switched correction stays on during the actual return pulse
and yields the canonical installed pin certificate on the same kit. -/
theorem installedPinControl_certificate (H : HousingTensor G) (P : PortBank T)
    (reset : Pulse E.kit.H) {on stop : ℝ} (hon : on < loadTime R + 2)
    (hr : loadTime R + 2 ≤ reset.last) (hstop : reset.last < stop)
    (hsoft : ‖G.correction * projector (emptySoftIso H)‖ ≤ δ) :
    InstalledPin H P reset stop (installedPinControl E G on reset.last stop) := by
  refine ⟨pinScale on (loadTime R + 2) reset.last stop, pinScale_smooth _ _ _ _,
    fun q => ⟨pinScale_mem _ _ _ _ _, installedPinControl_positive_norm _ _ _ _ _ _⟩,
    fun q hq => pinScale_one hon hstop hq, pinScale_antitone hon hr hstop, ?_,
    installedPinControl_tracks H P hsoft on reset.last stop⟩
  intro q hq
  have hzero := pinScale_zero_after (on := on) (ready := loadTime R + 2) hstop hq
  exact ⟨by rw [installedPinControl, hzero, zero_smul], hzero⟩

/-- The pin acts on the field leg and the arming test acts on stock. -/
theorem installedPinControl_commute_arm (P : PortBank T) (G : Housing M d R s₀ C δ)
    (on returned stop q : ℝ) :
    Commute (canonicalArmingOperator P) (installedPinControl E G on returned stop q) := by
  unfold installedPinControl canonicalArmingOperator
  exact (split_commute (placedSplit E) G.correction
    (E.extras.left.pull (armedPortProjector P))).symm.smul_right _

section InstalledGuide

variable {w : ScalarModel.Field x} {J : ℝ} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε : ℝ}
variable {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem pin_placedGuide_eq (V : Run Q r) (u : Q.timing.Port) :
    (placedSplit Q.base).right.pull
      (Q.base.extras.left.pull (V.line.system.left.pull (guideCeiling V u))) =
      kitGuideCeiling V u := by
  let S := placedSplit Q.base
  let U := Q.base.extras.left.pull (V.line.system.left.pull (guideCeiling V u))
  calc
    S.right.pull U = placedGuideOperator V.line (guideCeiling V u) := by
      apply onTotal (pairTotal S)
      rintro ⟨v,w⟩
      rw [S.second]
      change Q.base.placed (Q.base.kit.split.pair v (U w)) =
        Q.base.placed (Q.base.kit.split.right.pull U
          (Q.base.placed.symm (Q.base.placed (Q.base.kit.split.pair v w))))
      rw [Q.base.placed.symm_apply_apply, Q.base.kit.split.second]
    _ = kitGuideCeiling V u := by
      apply placedGuideOperator_eq_stock Q.bank.pose
      exact (V.line.number u).symm _ measurableSet_Iic

/-- The whole-guide ceiling commutes with the switched pin on the
entire placed Hilbert space. -/
theorem installedPinControl_commute_guide (V : Run Q r) (u : Q.timing.Port)
    (on returned stop q : ℝ) :
    Commute (kitGuideCeiling V u)
      (installedPinControl Q.base Q.level on returned stop q) := by
  rw [← pin_placedGuide_eq]
  unfold installedPinControl
  exact (split_commute (placedSplit Q.base) Q.level.correction _).symm.smul_right _

end InstalledGuide

end QG.Scalar.Records
