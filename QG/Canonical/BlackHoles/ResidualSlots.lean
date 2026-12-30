import QG.Canonical.BlackHoles.MovingProduct
import QG.Witness.Dilation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Volumes V and IV · Reserve the seven TT intervals on the ambient positive product. The
physical comparison with the restricted original analysis is an applied rapid estimate. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace Classical ENNReal

namespace QG.Canonical.ResidualSlots

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Witness

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {reserve : Body.Reserve B.H}

private theorem leftMul {H K L : Hilbert} (S : Split H K L) (P Q : Op H) :
    S.left.pull (P * Q) = S.left.pull P * S.left.pull Q := by
  apply ContinuousLinearMap.ext_on S.full
  rintro _ ⟨v, z, rfl⟩
  simp only [mul_apply_eq_comp, S.first]

section Ambient

variable (a : QG.Canonical.BH.Inputs B) (T : Body.RegisterMap x reserve)

/-- Require a nonempty complement and a nonempty first scalar sample.
The incident vacuum is a separate test. -/
def sampled : Set ReleasedColumn.ReleaseIndex :=
  {p | p.1.1.2.2.2.2.2.1 = true ∧ p.1.2.1 = true}

theorem sampled_measurable : MeasurableSet sampled := by
  exact (measurable_fst.fst.snd.snd.snd.snd.snd.fst (measurableSet_singleton true)).inter
    (measurable_fst.snd.fst (measurableSet_singleton true))

abbrev Carrier (j : ℕ) :=
  Lp x.H.E 2 ((a.released.placement (r j)).labelMeasure.prod (volume : Measure (ℝ × Space3)))

/-- The physical register on the residual leg of the actual released
split. It leaves the incident leg untouched. -/
def residual (j k m : ℕ) : Op x.H :=
  a.released.spatial.split.left.pull (T.insert j k m)

theorem onPair (j k m : ℕ) (v z : x.H.E) :
    residual a T j k m (a.released.spatial.split.pair v z) =
      a.released.spatial.split.pair (T.insert j k m v) z :=
  a.released.spatial.split.first _ _ _

theorem incidentCommutes (j k m : ℕ) (P : Op x.H) :
    Commute (residual a T j k m) (a.released.spatial.split.right.pull P) := by
  let S := a.released.spatial.split
  change S.left.pull (T.insert j k m) * S.right.pull P =
    S.right.pull P * S.left.pull (T.insert j k m)
  apply ContinuousLinearMap.ext_on S.full
  rintro _ ⟨v, z, rfl⟩
  simp only [mul_apply_eq_comp, S.first, S.second]

theorem zeroLetter (j k : ℕ) :
    residual a T j k 0 = a.released.spatial.split.left.pull (T.Q j) := by
  rw [residual, T.zero]

theorem insertNorm (j k m : ℕ) (hk : k ∈ Body.neighbours j) : ‖T.insert j k m‖ ≤ 1 := by
  have hp := (T.clean j).1
  have hQ : ‖T.Q j‖ * ‖T.Q j‖ = ‖T.Q j‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.isSelfAdjoint_iff'.mp hp.1]
    change ‖T.Q j * T.Q j‖ = _
    rw [hp.2]
  have hinsert : ‖T.insert j k m‖ * ‖T.insert j k m‖ = ‖T.Q j‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self]
    change ‖(T.insert j k m).adjoint * T.insert j k m‖ = _
    rw [T.joint j k hk m m, ite_eq_left rfl]
  have hQ1 : ‖T.Q j‖ ≤ 1 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < ‖T.Q j‖ by positivity)
    linarith
  exact le_of_not_gt fun h => by
    have hh := mul_lt_mul_of_pos_right h (show 0 < ‖T.insert j k m‖ by positivity)
    linarith

private def retain {α : Type} [MeasurableSpace α] (μ : Measure α) {s : Set α}
    (hs : MeasurableSet s) : Lp x.H.E 2 μ →L[ℂ] Lp x.H.E 2 μ :=
  let L : Lp x.H.E 2 μ →ₗ[ℂ] Lp x.H.E 2 μ :=
    { toFun := fun v => ((Lp.memLp v).indicator hs.nullMeasurableSet).toLp (s.indicator v)
      map_add' := by
        intro v z
        apply Lp.ext
        filter_upwards [((Lp.memLp (v+z)).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp v).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp z).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add v z, Lp.coeFn_add
            (((Lp.memLp v).indicator hs.nullMeasurableSet).toLp (s.indicator v))
            (((Lp.memLp z).indicator hs.nullMeasurableSet).toLp (s.indicator z))] with p h h₁ h₂ h₃ h₄
        rw [h, h₄, Pi.add_apply, h₁, h₂]
        by_cases hp : p ∈ s
        · simpa only [Set.indicator_of_mem hp, Pi.add_apply] using h₃
        · simp only [Set.indicator_of_notMem hp, add_zero]
      map_smul' := by
        intro z v
        apply Lp.ext
        filter_upwards [((Lp.memLp (z • v)).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp v).indicator hs.nullMeasurableSet).coeFn_toLp, Lp.coeFn_smul z v,
          Lp.coeFn_smul z (((Lp.memLp v).indicator hs.nullMeasurableSet).toLp (s.indicator v))]
          with p h h₁ h₂ h₃
        rw [RingHom.id_apply, h, h₃, Pi.smul_apply, h₁]
        by_cases hp : p ∈ s
        · simpa only [Set.indicator_of_mem hp, Pi.smul_apply] using h₂
        · simp only [Set.indicator_of_notMem hp, smul_zero] }
  L.mkContinuous 1 fun v => by
    change ‖((Lp.memLp v).indicator hs.nullMeasurableSet).toLp (s.indicator v)‖ ≤ 1 * ‖v‖
    rw [Lp.norm_toLp, Lp.norm_def, one_mul]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
    exact eLpNorm_indicator_le v hs.nullMeasurableSet

private theorem retain_coe {α : Type} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (v : Lp x.H.E 2 μ) : retain μ hs v =ᵐ[μ] s.indicator v :=
  ((Lp.memLp v).indicator hs.nullMeasurableSet).coeFn_toLp

/-- Apply the same bounded map at every age, centre and old label
of the sampled branch, before the original-range restriction. -/
def ambient (j k m : ℕ) : Carrier a j →L[ℂ] Carrier a j :=
  (retain _ sampled_measurable).comp ((residual a T j k m).compLpL 2 _)

theorem ambientCoe (j k m : ℕ) (v : Carrier a j) :
    ambient a T j k m v =ᵐ[(a.released.placement (r j)).labelMeasure.prod volume]
      sampled.indicator (fun p => residual a T j k m (v p)) := by
  filter_upwards [retain_coe sampled_measurable ((residual a T j k m).compLpL 2 _ v),
    (residual a T j k m).coeFn_compLpL v] with p h h'
  rw [show ambient a T j k m v p =
    retain _ sampled_measurable ((residual a T j k m).compLpL 2 _ v) p from rfl, h]
  by_cases hp : p ∈ sampled
  · simpa only [Set.indicator_of_mem hp, Function.comp_apply] using h'
  · simp only [Set.indicator_of_notMem hp]

theorem ambientNorm (j k m : ℕ) (hk : k ∈ Body.neighbours j) :
    ‖ambient a T j k m‖ ≤ 1 := by
  have hretain : ‖retain (x := x)
      ((a.released.placement (r j)).labelMeasure.prod (volume : Measure (ℝ × Space3)))
      sampled_measurable‖ ≤ 1 := by
    unfold retain
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hres : ‖residual a T j k m‖ ≤ 1 :=
    (pullNorm a.released.spatial.split.left.toOperation _).trans (insertNorm T j k m hk)
  unfold ambient
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hretain (norm_nonneg _)).trans
      (by simpa only [one_mul] using ((residual a T j k m).norm_compLpL_le.trans hres)))

/-- Centre Fourier analysis does not move retained momentum support.
The integrability premise applies directly to the truncated centre sections
used for the L² Fourier definition. -/
theorem momentumFourier (j k m : ℕ) (v : ReleasedColumn.ReleaseIndex → x.H.E)
    (q : ScalarModel.BH.Front.Fine) (u : ℝ) (p : Space3)
    (hv : Integrable (fun X : Space3 => cis (-⟪X,p⟫_ℝ) • v (q,u,X))) :
    ReleasedColumn.momentumFourier (H := x.H)
      (fun X => sampled.indicator (fun y => residual a T j k m (v y)) (q,u,X)) p =
    sampled.indicator (fun _ => residual a T j k m (ReleasedColumn.momentumFourier (H := x.H)
      (fun X => v (q,u,X)) p)) (q,u,p) := by
  by_cases h : q.1.2.2.2.2.2.1 = true ∧ q.2.1 = true
  · simp only [sampled, Set.indicator, Set.mem_ofPred_eq, h.1, h.2, and_self, ite_true,
      ReleasedColumn.momentumFourier]
    rw [LinearMapClass.map_smul_of_tower (residual a T j k m)]
    congr 1
    rw [← (residual a T j k m).integral_comp_comm hv]
    apply integral_congr_ae
    exact ae_of_all _ fun X => ((residual a T j k m).map_smul (cis (-⟪X,p⟫_ℝ)) _).symm
  · by_cases hl : q.1.2.2.2.2.2.1 = true
    · have hs : q.2.1 ≠ true := fun hs => h ⟨hl, hs⟩
      simp [sampled, hs, ReleasedColumn.momentumFourier]
    · simp [sampled, hl, ReleasedColumn.momentumFourier]

/-- On the other added patch the positive analysis has the same zero
output before insertion. -/
private theorem unusedPatch (j : ℕ) (hj : B.clock.s.floor ≤ j) (k m : ℕ) (v : (B.clock.H j).E)
    (hv : ClockEntry.originalJoined B.clock j v = 0)
    (hp : (B.clockEntry.reversal j hj).positiveJoined v = 0) :
    ambient a T j k m ((a.released.completed j hj).positive true v) = 0 := by
  have hn := (a.released.completed j hj).norm v
  rw [add_apply, hv, hp, add_zero, norm_zero] at hn
  change ambient a T j k m ((a.released.completed j hj).coefficient v) = 0
  rw [norm_eq_zero.mp hn, map_zero]

theorem unusedAddition (j : ℕ) (hj : B.clock.s.floor ≤ j) (k m : ℕ) (v : (B.clock.H j).E) :
    ambient a T j k m ((a.released.completed j hj).positive true
      ((B.clockEntry.reversal j hj).negativeJoined v)) = 0 := by
  let K := B.clockEntry.reversal j hj
  apply unusedPatch
  · change ((B.clock.join j).left.pull (BH.bandProject B.clock.data j) *
      (B.clock.join j).left.pull K.negative) v = 0
    rw [← leftMul, K.negativeOriginal, map_zero, zero_apply]
  · change ((B.clock.join j).left.pull K.positive *
      (B.clock.join j).left.pull K.negative) v = 0
    rw [← leftMul, K.apart, map_zero, zero_apply]

/-- The reversal exchanges the additions and uses the same ambient
insertion on the reflected positive coefficient. -/
theorem reflectedAddition (j : ℕ) (hj : B.clock.s.floor ≤ j) (k m : ℕ) (v : (B.clock.H j).E) :
    ambient a T j k m ((a.released.completed j hj).positive false
      ((B.clockEntry.reversal j hj).negativeJoined v)) =
    ambient a T j k m ((a.released.completed j hj).positive true
      ((B.clockEntry.reversal j hj).positiveJoined (ClockEntry.blockMate B.clock j v))) := by
  simp only [ReleasedColumn.CompletedInput.positive, Bool.false_eq_true, ite_false, ite_true,
    (B.clockEntry.reversal j hj).exchangeBack]

end Ambient

/-- The bare block on the actual launch at the reference observation time.
The original projection is used before taking its line coordinates. -/
def bareOriginal (R : ℝ) (i : Bool) (j : ℕ) : (B.clock.H j).E :=
  ClockEntry.originalJoined B.clock j (BH.blockVector B.clock j
    (QG.Canonical.BH.actual B.pair w i R (QG.Canonical.BH.startTime B R)))

def unwind (j : ℕ) (y : ℝ → x.H.E) (u : ℝ) : x.H.E :=
  let speed := clockSpeed B.clock.s j
  Real.sqrt speed • B.clock.data.C.bounded (forward 1 (-u)) (y (speed*u))

def window (B : QG.Canonical.BH.System w f J F) (R : ℝ) (j : ℕ) : Prop :=
  B.clock.s.floor ≤ j ∧ r j ∈ Set.Icc (R/4) (4*R)

/-- Both the contributing dyad and the reserved interval use the same
three-step distance cutoff. -/
theorem neighbours_iff (j k : ℕ) : j ∈ Body.neighbours k ↔ j ≤ k + 3 ∧ k ≤ j + 3 := by
  rw [Body.neighbours, Finset.mem_Icc]
  omega

/-- At large radius the clock floor does not remove any dyad in the
fixed-ratio window. -/
theorem window_eventually (B : QG.Canonical.BH.System w f J F) :
    ∀ᶠ R in atTop, ∀ j, window B R j ↔ r j ∈ Set.Icc (R/4) (4*R) := by
  filter_upwards [eventually_ge_atTop (4 * r B.clock.s.floor)] with R hR j
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  by_contra! h
  have hlt : r j < r B.clock.s.floor := pow_lt_pow_right₀ (by norm_num) h
  have hlo := hj.1
  linarith

variable (a : QG.Canonical.BH.Inputs B) (T : Body.RegisterMap x reserve)

/-- Clock blocks representing the projected physical insertion on the
unwound line. The equation takes place before either energy wait. -/
structure InsertedLines where
  first : ℝ
  radius : 0 < first
  inserted : ∀ (R : ℝ), first ≤ R → Bool → ∀ j, window B R j →
    ∀ k, k ∈ Body.neighbours j → ℕ → (B.clock.H j).E
  original : ∀ R hr i j hj k hk m,
    ClockEntry.originalJoined B.clock j (inserted R hr i j hj k hk m) =
      inserted R hr i j hj k hk m
  onUnwind : ∀ R hr i j hj k hk m (y z : ℝ → x.H.E),
    BH.LineFibre B.clock j (bareOriginal (B := B) R i j) y →
    BH.LineFibre B.clock j (inserted R hr i j hj k hk m) z →
    unwind (B := B) j z =ᵐ[volume] fun u =>
      BH.bandProject B.clock.data j (T.insert j k m (unwind (B := B) j y u))

variable {T}

/-- Read the inserted original block in the actual completed positive chart. -/
def physical (S : InsertedLines (B := B) T) (R : ℝ) (hr : S.first ≤ R) (i : Bool)
    (j : ℕ) (hj : window B R j) (k : ℕ) (hk : k ∈ Body.neighbours j) (m : ℕ) :
    Carrier a j :=
  (a.released.completed j hj.1).positive true (S.inserted R hr i j hj k hk m)

def error (S : InsertedLines (B := B) T) (R : ℝ) (hr : S.first ≤ R) (i : Bool)
    (j : ℕ) (hj : window B R j) (k : ℕ) (hk : k ∈ Body.neighbours j) (m : ℕ) :
    Carrier a j :=
  physical a S R hr i j hj k hk m -
    ambient a T j k m ((a.released.completed j hj.1).positive true (bareOriginal (B := B) R i j))

/-- The square norm sums all idle coordinates after a coherent input
superposition. The same estimate applies to arbitrary finite registers. -/
def squaredError (S : InsertedLines (B := B) T) (R : ℝ) (hr : S.first ≤ R) (i : Bool)
    (k : ℕ) (letters : Finset ℕ) {Idle : Type} (z : ℕ → Idle → ℂ) : ℝ≥0∞ :=
  ∑ j ∈ (Body.neighbours k).attach, if hj : window B R j then
    ∑' e : Idle, ENNReal.ofReal
      (‖∑ m ∈ letters, z m e • error a S R hr i j hj k
        ((neighbours_iff k j).2 ((neighbours_iff j k).1 j.property).symm) m‖ ^ 2)
  else 0

/-- Rapid integrated original-summand comparison on the actual bare
lines, uniform over either launch, overlapping dyads, the full finite
register unit ball and all countable idles. -/
structure Comparison (T : Body.RegisterMap x reserve) where
  insertions : InsertedLines (B := B) T
  rapid : ∀ (q : ℝ), 0 < q → ∃ C > (0 : ℝ), ∀ᶠ R in atTop,
    ∀ (hr : insertions.first ≤ R) (i : Bool) (k : ℕ) (letters : Finset ℕ) (Idle : Type) [Countable Idle]
      (z : ℕ → Idle → ℂ), Summable (fun e => ∑ m ∈ letters, ‖z m e‖ ^ 2) →
      (∑' e, ∑ m ∈ letters, ‖z m e‖ ^ 2) ≤ 1 →
      squaredError a insertions R hr i k letters z ≤ ENNReal.ofReal ((C * R ^ (-q)) ^ 2)

end QG.Canonical.ResidualSlots
