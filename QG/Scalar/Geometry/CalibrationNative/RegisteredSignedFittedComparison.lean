import QG.Scalar.Integration.Calibration.RegisteredReceiverLatePrice
import QG.Scalar.Geometry.Normalization.CalibrationInversePrior
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpClockBin

/-! The guarded principal comparison on the original calibration inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open QG.Spectral
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private damping norm_damping damping_bb damping_norm_le from QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpClockBin
open private schedule_sq_partial from QG.Scalar.Fields.Occupation.LocalizerSum
open private boundedNormSq boundedSmul boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {F : Factors x} {J : ℝ}

/-- The true-energy coordinates of the shortened map used by `wholeClock`. -/
def principalTrueProduct (F : Factors x) : Unitary x.H x.H :=
  (F.placement.trans F.regular).trans F.particle

theorem principalTrueProduct_transport (hA : Assigned x F) (v : x.H.E) :
    x.energyMap (principalTrueProduct F v) = registeredPrincipalProduct F v := by
  rw [hA.1]
  change F.radial (F.particle.symm (F.particle (F.regular (F.placement v)))) = _
  rw [F.particle.symm_apply_apply]
  rfl

/-- The scheduled active entrance of the first-count compression of the literal
prepared column. The input to the window is still the original smooth row. -/
def principalActiveEntry (d : Canonical.BH.HighClock x F J) (v : x.H.E) (j : ℕ) :
    (d.H j).E :=
  (d.join j).pair (Canonical.BH.window d.data j (d.data.guard.rows 0 (d.data.P v))) (d.y j)

/-- The joined-bin damping is controlled by a single spectral multiplier of
the installed corrected compression on the original first-row input.
The exponent uses the upper edge (2r_j) of the native window and
the lower edge (r_j/3) of the joined block. -/
theorem principalActiveEntry_damped_le (d : Canonical.BH.HighClock x F J) (v : x.H.E) :
    Real.sqrt (damped d.block (principalActiveEntry d v)) ≤
      ‖d.data.C.bounded (fun e => damping (e / 6)) (d.data.guard.rows 0 (d.data.P v))‖ := by
  let C := d.data.C
  let u := d.data.guard.rows 0 (d.data.P v)
  let f (j : ℕ) (e : ℝ) : ℂ := d.s.χ j e
  let g (e : ℝ) : ℂ := damping (e / 6)
  let a (j : ℕ) := Real.exp (-(r j / 3))
  let b (j : ℕ) := ‖(d.block j).bounded damping (principalActiveEntry d v j)‖ ^ 2
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hWindow (I : Finset ℕ) (e : ℝ) : ∑ j ∈ I, d.s.χ j e ^ 2 ≤ 1 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (schedule_sq_partial d.s I e)
  have hf (j : ℕ) : IsBoundedBorel (f j) := by
    refine ⟨((d.s.support j).1 0).continuous.measurable.complex_ofReal, 1, fun e => ?_⟩
    have h := hWindow {j} e
    rw [Finset.sum_singleton] at h
    change ‖(d.s.χ j e : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg ((d.s.support j).2.2 e)]
    exact (sq_le_sq₀ ((d.s.support j).2.2 e) zero_le_one).mp (by simpa using h)
  have hg : IsBoundedBorel g := by
    obtain ⟨hMeas, M, hM⟩ := damping_bb
    exact ⟨hMeas.comp (measurable_id.div_const _), M, fun e => hM (e / 6)⟩
  have hJoin (j : ℕ) : ‖principalActiveEntry d v j‖ ^ 2 = ‖C.bounded (f j) u‖ ^ 2 := by
    have hn := d.initial.2.2.2.2.2.2.2 j
    have h := congrArg Complex.re ((d.join j).inner (C.bounded (f j) u) (d.y j)
      (C.bounded (f j) u) (d.y j))
    simpa only [principalActiveEntry, Canonical.BH.window, hn.1, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, one_pow, Complex.ofReal_one, mul_one,
      Complex.ofReal_re] using h
  have hBlock (j : ℕ) : b j ≤ a j ^ 2 * ‖C.bounded (f j) u‖ ^ 2 := by
    by_cases hj : d.s.floor ≤ j
    · have h := pow_le_pow_left₀ (norm_nonneg _)
        (damping_norm_le d j hj (principalActiveEntry d v j)) 2
      rwa [mul_pow, hJoin] at h
    · have hzero : C.bounded (f j) u = 0 := by
        have hz : f j = 0 := by
          funext e
          simp [f, d.s.inactive.1 j (lt_of_not_ge hj)]
        rw [hz]
        simpa only [zero_smul] using boundedSmul C 0 bbOne u
      have hzero' : principalActiveEntry d v j = 0 := by
        have h := hJoin j
        rw [hzero, norm_zero, zero_pow two_ne_zero] at h
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h)
      simp [b, hzero, hzero']
  have hPoint (I : Finset ℕ) (e : ℝ) : ∑ j ∈ I, a j ^ 2 * ‖f j e‖ ^ 2 ≤ ‖g e‖ ^ 2 := by
    calc
      _ ≤ ∑ j ∈ I, ‖g e‖ ^ 2 * d.s.χ j e ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : d.s.χ j e = 0
        · simp [f, hj]
        have he : e ≤ 2 * r j := ((d.s.support j).2.1 (subset_tsupport _ hj)).2
        have hExp : a j ≤ ‖g e‖ := by
          rw [show ‖g e‖ = Real.exp (-(max 0 (e / 6))) from norm_damping _]
          apply Real.exp_le_exp.mpr
          exact neg_le_neg (max_le (div_nonneg (hr j).le (by norm_num)) (by linarith))
        change _ * ‖(d.s.χ j e : ℂ)‖ ^ 2 ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) hExp 2) (sq_nonneg _)
      _ = ‖g e‖ ^ 2 * ∑ j ∈ I, d.s.χ j e ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ ‖g e‖ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hWindow I e)
  change Real.sqrt (∑' j, b j) ≤ ‖C.bounded g u‖
  calc
    _ ≤ Real.sqrt (‖C.bounded g u‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Real.tsum_le_of_sum_le (fun j => sq_nonneg _)
      intro I
      refine (Finset.sum_le_sum (fun j _ => hBlock j)).trans ?_
      simp_rw [boundedNormSq C (hf _), ← integral_const_mul]
      rw [boundedNormSq C hg, ← integral_finsetSum]
      · refine integral_mono (integrable_finsetSum _ fun j _ =>
            ((C.domain _ (hf j).1 u).mp (graphBounded C (hf j) u).choose).const_mul _)
          ((C.domain _ hg.1 u).mp (graphBounded C hg u).choose) (hPoint I)
      · intro j _
        exact ((C.domain _ (hf j).1 u).mp (graphBounded C (hf j) u).choose).const_mul _
    _ = _ := Real.sqrt_sq (norm_nonneg _)

/-- A centered graph of the same installed corrected spectrum controls the
bin damping. The positive center is in (C_0/R) units. -/
theorem principalActiveEntry_damped_le_of_centered (d : Canonical.BH.HighClock x F J)
    (v z : x.H.E) {R center : ℝ} (hR : 0 < R) (hc : 0 < center) (m : ℕ)
    (hMoment : Graph (d.data.C.mult fun e => ((e / R - center : ℝ) : ℂ) ^ m)
      (d.data.guard.rows 0 (d.data.P v)) z) :
    Real.sqrt (damped d.block (principalActiveEntry d v)) ≤
      Real.exp (-(R * center / 12)) * ‖d.data.guard.rows 0 (d.data.P v)‖ +
        (2 / center) ^ m * ‖z‖ := by
  let C := d.data.C
  let u := d.data.guard.rows 0 (d.data.P v)
  let g (e : ℝ) : ℂ := damping (e / 6)
  let t := R * center / 2
  let lo : ℝ → ℂ := (Iio t).indicator g
  let hi : ℝ → ℂ := (Ici t).indicator g
  have hg : IsBoundedBorel g := by
    obtain ⟨hMeas, M, hM⟩ := damping_bb
    exact ⟨hMeas.comp (measurable_id.div_const _), M, fun e => hM (e / 6)⟩
  have hlo : IsBoundedBorel lo := bbInd measurableSet_Iio hg
  have hhi : IsBoundedBorel hi := bbInd measurableSet_Ici hg
  have hSplit : g = hi + lo := by
    funext e
    by_cases he : t ≤ e
    · simp [hi, lo, he, not_lt_of_ge he]
    · simp [hi, lo, he, lt_of_not_ge he]
  have hHigh : ‖C.bounded hi u‖ ≤ Real.exp (-(R * center / 12)) * ‖u‖ := by
    apply (C.bounded hi).le_of_opNorm_le
    apply boundedNorm C hhi (Real.exp_nonneg _)
    intro e
    change ‖(Ici t).indicator g e‖ ≤ _
    by_cases he : t ≤ e
    · rw [indicator_of_mem (show e ∈ Ici t from he),
        show ‖g e‖ = Real.exp (-(max 0 (e / 6))) from norm_damping _]
      have hb : R * center / 12 ≤ e / 6 := by dsimp [t] at he; linarith
      exact Real.exp_le_exp.mpr (neg_le_neg (hb.trans (le_max_right _ _)))
    · rw [indicator_of_notMem (show e ∉ Ici t from he), norm_zero]
      exact Real.exp_nonneg _
  have hLow : ‖C.bounded lo u‖ ≤ (2 / center) ^ m * ‖z‖ := by
    obtain ⟨z', hz', hzN⟩ := graphOfDomination hlo.1 (by fun_prop) hMoment
      (show 0 ≤ (2 / center) ^ m by positivity) (Eventually.of_forall fun e => by
        change ‖(Iio t).indicator g e‖ ≤ _
        by_cases he : e < t
        · have hE : e / R ≤ center / 2 := by
            apply (div_le_iff₀ hR).mpr
            exact he.le.trans_eq (by unfold t; ring)
          have hMargin : center / 2 ≤ |e / R - center| := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          have hBase : 1 ≤ (2 / center) * |e / R - center| := by
            have hh := mul_le_mul_of_nonneg_left hMargin (by positivity : 0 ≤ 2 / center)
            rwa [show (2 / center) * (center / 2) = 1 by field_simp] at hh
          rw [indicator_of_mem (show e ∈ Iio t from he),
            show ‖g e‖ = Real.exp (-(max 0 (e / 6))) from norm_damping _,
            norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
          exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))).trans (one_le_pow₀ hBase)
        · rw [indicator_of_notMem (show e ∉ Iio t from he), norm_zero]
          positivity)
    rwa [graphUnique (graphBounded C hlo u) hz']
  refine (principalActiveEntry_damped_le d v).trans ?_
  change ‖C.bounded g u‖ ≤ _
  rw [hSplit, boundedAdd C hhi hlo]
  exact (norm_add_le _ _).trans (add_le_add hHigh hLow)

/-- Data identifying the active clock action of one guarded column. The source
graph uses the corrected compressed spectrum fixed by the installed clock.
The discarded column is measured in the true physical energy graph. -/
structure PrincipalClockColumn (d : Canonical.BH.HighClock x F J) (v w : x.H.E) where
  corrected : Graph d.data.C.operator (d.data.P v) w
  blockApplied : ∀ j, (d.H j).E
  blockGraph : blockGraph d.block (principalActiveEntry d v) blockApplied d.s.floor
  entered : x.H.E
  applied : x.H.E
  enteredBins : inBins F d.put (principalActiveEntry d v) entered
  appliedBins : inBins F d.put blockApplied applied
  tail : x.H.E
  tailGraph : Graph x.D.energy.operator (principalTrueProduct F v - entered) tail

/-- Choose the single constant of the original installed whole-clock estimate. -/
def principalClockConstant (d : Canonical.BH.HighClock x F J) : ℝ :=
  Classical.choose d.moves

/-- The damped active block price, the error in reconstructing the actual
corrected applied column and the applied physical tail, in physical energy units. -/
def principalClockColumnPrice {d : Canonical.BH.HighClock x F J} {v w : x.H.E}
    (Q : PrincipalClockColumn d v w) : ℝ :=
  c.mass * (principalClockConstant d * Real.sqrt (damped d.block (principalActiveEntry d v)) +
    ‖Q.applied - principalTrueProduct F w‖) + ‖Q.tail‖

/-- The existing active-bin estimate acts on the literal shortened map and on
its actual applied column. The error is measured against the guarded source
action supplied by the corrected (C_0) graph. -/
theorem registeredPrincipalClockColumn_le (hA : Assigned x F)
    {d : Canonical.BH.HighClock x F J} {v w z : x.H.E}
    (Q : PrincipalClockColumn d v w)
    (hZ : Graph x.F.energy.operator (registeredPrincipalProduct F v) z) :
    ‖z - c.mass • registeredPrincipalProduct F w‖ ≤ principalClockColumnPrice Q := by
  let K := principalClockConstant d
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hK : 0 < K := (Classical.choose_spec d.moves).1
  obtain ⟨a, b, h, ha, hb, hg, he, _⟩ := (Classical.choose_spec d.moves).2 _ _ Q.blockGraph
  have ha' : a = Q.entered := ha.unique Q.enteredBins
  have hb' : b = Q.applied := hb.unique Q.appliedBins
  rw [ha'] at hg
  have hD : 0 ≤ damped d.block (principalActiveEntry d v) := tsum_nonneg fun _ => sq_nonneg _
  have hBin : ‖c.mass⁻¹ • h - Q.applied‖ ≤ K * Real.sqrt (damped d.block (principalActiveEntry d v)) := by
    rw [hb'] at he
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK.le (Real.sqrt_nonneg _))).mp
    rwa [mul_pow, Real.sq_sqrt hD]
  have hsum : Graph x.D.energy.operator (principalTrueProduct F v) (h + Q.tail) := by
    have hp : Graph x.D.energy.operator
        (Q.entered + (principalTrueProduct F v - Q.entered)) (h + Q.tail) :=
      graphMem.mpr (x.D.energy.operator.graph.add_mem (graphMem.mp hg) (graphMem.mp Q.tailGraph))
    simpa only [add_sub_cancel] using hp
  have hOut := (transportGraph (QG.Scalar.Binding.BindingTrueGraph.energyTransport x)
    freqMeas _ _).mp hsum
  rw [principalTrueProduct_transport hA] at hOut
  have hEq := graphUnique hZ hOut
  rw [hEq, ← principalTrueProduct_transport hA w, ← Complex.coe_smul, ← map_smul, ← map_sub,
    x.energyMap.norm_map, Complex.coe_smul]
  have heq : h + Q.tail - c.mass • principalTrueProduct F w =
      c.mass • ((c.mass⁻¹ • h - Q.applied) + (Q.applied - principalTrueProduct F w)) + Q.tail := by
    rw [sub_add_sub_cancel, smul_sub, smul_inv_smul₀ hm.ne']
    abel
  rw [heq]
  unfold principalClockColumnPrice
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_of_nonneg hm.le]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hBin le_rfl)) hm.le


section Calibration

variable {w : Field x} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ}
    {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (R : ℝ) (s₀ : Amp)

local notation "M" => calibrationMovedInput T E sectors basis R s₀
local notation "G" => calibrationFreshInput E sectors basis R (A.y a)

/-- The same corrected spectrum and one common scalar on the moved carrier
density and the actual prepared Fock vacuum. All applied columns are in
the original carrier coordinates. -/
structure CalibrationPrincipalClockColumns (d : Canonical.BH.HighClock x F J) where
  state : State x.H
  same : SameState (calibrationUnloaded T R s₀) state
  actualMoved : Idle x.H ℕ
  actualFresh : x.H.E
  movedGraph : calibrationMovedEnergyGraphVia (registeredPrincipalProduct F)
    T E sectors basis R s₀ state.vec actualMoved
  freshGraph : let V := (G).trans (registeredPrincipalProduct F)
    Graph x.F.energy.operator (V x.F.o) (V actualFresh)
  fittedMoved : Idle x.H ℕ
  fittedFresh : x.H.E
  scalar : ℝ
  moved : ∀ j, PrincipalClockColumn d (M (state.vec j))
    (c.mass⁻¹ • M (fittedMoved j + (scalar : ℂ) • state.vec j))
  fresh : PrincipalClockColumn d (G x.F.o)
    (c.mass⁻¹ • G (fittedFresh + (scalar : ℂ) • x.F.o))
  movedBudget : lp (fun _ : ℕ => ℝ) 2
  movedBound : ∀ j, principalClockColumnPrice (moved j) ≤ ‖movedBudget j‖

theorem calibrationPrincipalError_le_of_clockColumns (hA : Assigned x F) (hR : 0 ≤ R)
    {d : Canonical.BH.HighClock x F J} (Q : CalibrationPrincipalClockColumns T E sectors basis R s₀ d) :
    |calibrationPrincipalError F T E sectors basis R s₀| ≤
      |calibrationColumnCharge T R Q.state Q.fittedMoved Q.fittedFresh| +
        length c R * (‖Q.movedBudget‖ + principalClockColumnPrice Q.fresh) := by
  let V := registeredPrincipalProduct F
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have compare (U : Unitary x.H x.H) (v b z : x.H.E)
      (D : PrincipalClockColumn d (U v) (c.mass⁻¹ • U b))
      (h : Graph x.F.energy.operator (V (U v)) (V (U z))) :
      ‖z - b‖ ≤ principalClockColumnPrice D := by
    have hBound := registeredPrincipalClockColumn_le hA D h
    have hScaled : c.mass • V (c.mass⁻¹ • U b) = V (U b) := by
      rw [← Complex.coe_smul c.mass⁻¹, map_smul, Complex.coe_smul, smul_inv_smul₀ hm.ne']
    change ‖V (U z) - c.mass • V (c.mass⁻¹ • U b)‖ ≤ _ at hBound
    rwa [hScaled, ← map_sub, V.norm_map, ← map_sub, U.norm_map] at hBound
  have hmoved : ‖Q.actualMoved - Q.fittedMoved - (Q.scalar : ℂ) • densityColumns Q.state‖ ≤
      ‖Q.movedBudget‖ := by
    apply lp.norm_mono (by norm_num)
    intro j
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
    change ‖Q.actualMoved j - Q.fittedMoved j - (Q.scalar : ℂ) • Q.state.vec j‖ ≤ _
    rw [sub_sub]
    exact (compare M _ _ _ (Q.moved j) (Q.movedGraph j)).trans (Q.movedBound j)
  have hfresh : ‖Q.actualFresh - Q.fittedFresh - (Q.scalar : ℂ) • x.F.o‖ ≤
      principalClockColumnPrice Q.fresh := by
    rw [sub_sub]
    exact compare G _ _ _ Q.fresh Q.freshGraph
  rw [calibrationPrincipalError_eq_columnCharge F T E sectors basis R s₀ Q.state Q.same
    Q.actualMoved Q.actualFresh Q.movedGraph Q.freshGraph]
  have hCharge := calibrationColumnCharge_sub_le T hR Q.state
    Q.actualMoved Q.fittedMoved Q.actualFresh Q.fittedFresh (Q.scalar : ℂ)
  let L := length c R
  have hLen : 0 ≤ L := mul_nonneg hR (Real.sqrt_nonneg _)
  let x₁ := calibrationColumnCharge T R Q.state Q.actualMoved Q.actualFresh
  let x₂ := calibrationColumnCharge T R Q.state Q.fittedMoved Q.fittedFresh
  change |x₁| ≤ |x₂| + _
  calc
    |x₁| = |x₂ + (x₁ - x₂)| := by rw [add_sub_cancel]
    _ ≤ |x₂| + |x₁ - x₂| := abs_add_le _ _
    _ ≤ |x₂| + L * (‖Q.movedBudget‖ + principalClockColumnPrice Q.fresh) :=
      add_le_add le_rfl (hCharge.trans (mul_le_mul_of_nonneg_left (add_le_add hmoved hfresh) hLen))

end Calibration

section Selected

open QG.Approximation

variable {P : WeightedAxes} {m k : ℕ → ℕ}
  {family : FactorFamily (elementaryBoundary c)}
  {p : CutPlan family.finalLaws P m} {q : CutPlan family.stopLaws P k}
  {o s : OperatingData completedHilbert} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field family.finalLaws p o) (registeredFactors family p o) J barrier)
  (reg : ∀ (i : Bool) (a : ℝ) (n : ℕ), ∀ j : Fin (Geometry.prior.count n),
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Geometry.prior.e j))) ∧
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Complex.I • Geometry.prior.e j))))
  (h : RegisteredPair family p q o s)

local notation "F₀" => registeredFactors family p o
local notation "T₀" => RegisteredPair.selectedReceiverControls B reg h
local notation "s₁" => RegisteredPair.selectedReceiverRecentering B reg h

/-- At the selected receiver, a corrected-column expansion and affordable
active-clock comparisons suffice on each compact set at a fixed prior stage.
The two inverse prices follow from the common continuation and prior. -/
theorem RegisteredPair.selectedReceiverFittedError_of_clockColumns
    (hLate : ∀ n i (K : Set ℝ), IsCompact K → ∀ m : ℕ, ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K, R ^ m *
        calibrationLateDefect F₀ (T₀ i a n) (lateShear c) completedSectors whiteBasis R
          (s₁ i a n R) ≤ ε)
    (hClock : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K,
        ∃ Q : CalibrationPrincipalClockColumns (T₀ i a n) (lateShear c)
            completedSectors whiteBasis R (s₁ i a n R) B.clock,
          |calibrationColumnCharge (T₀ i a n) R Q.state Q.fittedMoved Q.fittedFresh| ≤ ε ∧
          length c R * (‖Q.movedBudget‖ + principalClockColumnPrice Q.fresh) ≤ ε) :
    ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      |calibrationComovingFittedError (T₀ i a n) (lateShear c) completedSectors whiteBasis
        R (s₁ i a n R)| ≤ ε := by
  have hInverse (n : ℕ) (i : Bool) (K : Set ℝ) (hK : IsCompact K) (l : ℕ) :
      registeredInversePrice B n i K l := by
    obtain ⟨C, hC, hPrice⟩ := (paired_calibration_inverse_prior B.pair).2
      (fun _ => K) (fun _ => hK) n l
    exact ⟨C, hC, hPrice i⟩
  apply RegisteredPair.selectedReceiverFittedError_of_principal B reg h
    (fun n i K hK => ⟨hInverse n i K hK 6, fun l => hInverse n i K hK (2*l+1)⟩) hLate
  intro n i K hK ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), hClock n i K hK (ε / 2) (half_pos hε)]
    with R hR hQ a ha
  obtain ⟨Q, hFitted, hPrice⟩ := hQ a ha
  exact (calibrationPrincipalError_le_of_clockColumns _ _ _ _ _ _ h.1.2.2 hR Q).trans
    ((add_le_add hFitted hPrice).trans_eq (add_halves ε))

end Selected

end QG.Scalar.Geometry
