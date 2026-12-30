import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedNorms
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentOccupiedTransfer
import QG.Scalar.BlackHoles.Microscopic.Clocks.AgeMultipliers

/-! The four terms of the installed release test on the occupied letters. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration QG.Canonical.ReleasedColumn QG.Scalar.Barriers
open QG.ScalarModel.BH (Barrier Letters Radius ordinary)
open scoped ENNReal Topology

namespace QG.Scalar.Binding

private def restrictValue {Y G : Type*} [MeasurableSpace Y] [NormedAddCommGroup G]
    {μ : Measure Y} (S : Set Y) (g : Lp G 2 μ) : Lp G 2 (μ.restrict S) :=
  ((Lp.memLp g).restrict S).toLp g

private theorem restrictValue_ae {Y G : Type*} [MeasurableSpace Y] [NormedAddCommGroup G]
    {μ : Measure Y} (S : Set Y) (g : Lp G 2 μ) :
    restrictValue S g =ᵐ[μ.restrict S] g :=
  MemLp.coeFn_toLp _

private def restrictLp {Y G : Type*} [MeasurableSpace Y] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {μ : Measure Y} (S : Set Y) : Lp G 2 μ →ₗ[ℂ] Lp G 2 (μ.restrict S) where
  toFun := restrictValue S
  map_add' g h := by
    apply Lp.ext
    filter_upwards [restrictValue_ae S (g+h), restrictValue_ae S g, restrictValue_ae S h,
      ae_restrict_of_ae (s := S) (Lp.coeFn_add g h),
      Lp.coeFn_add (restrictValue S g) (restrictValue S h)] with y hgh hg hh ha hb
    rw [hgh, hb, ha]
    simp only [Pi.add_apply, hg, hh]
  map_smul' z g := by
    apply Lp.ext
    filter_upwards [restrictValue_ae S (z • g), restrictValue_ae S g,
      ae_restrict_of_ae (s := S) (Lp.coeFn_smul z g),
      Lp.coeFn_smul z (restrictValue S g)] with y hzg hg ha hb
    change restrictValue S (z • g) y = (z • restrictValue S g) y
    rw [hzg, hb, ha]
    simp only [Pi.smul_apply, hg]

private theorem sq_norm_eq_lintegral {Y G : Type*} [MeasurableSpace Y] [NormedAddCommGroup G]
    {μ : Measure Y} (g : Lp G 2 μ) :
    ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ y, ENNReal.ofReal (‖g y‖ ^ 2) ∂μ := by
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def]
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable g))

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- The section used by the release test admits a joint linear representative
on the occupied letters in the placement's product measure. -/
structure OccupiedIncidentInput (a : QG.Canonical.BH.Inputs B) (R t : ℝ)
    (U : Iso Letters x.H) where
  read : Letters.E →ₗ[ℂ] Lp x.H.E 2
    ((a.released.placement R).labelMeasure.prod (volume : Measure (ℝ × Space3)))
  agrees : ∀ u : Letters.E, ‖u‖ ≤ 1 →
    read u =ᵐ[(a.released.placement R).labelMeasure.prod volume] incidentTransferInput a R t (U u)

namespace OccupiedIncidentInput

variable {R t : ℝ} {U : Iso Letters x.H}

/-- Basis square integrability suffices given the superposition law for the
exact joint input in the product measure. -/
def ofBasis
    (hBasis : ∀ j : Fin 3, MemLp (incidentTransferInput a R t (U (ket j))) 2
      ((a.released.placement R).labelMeasure.prod volume))
    (hSum : ∀ u : Letters.E, ‖u‖ ≤ 1 →
      incidentTransferInput a R t (U u) =ᵐ[(a.released.placement R).labelMeasure.prod volume]
        fun y => ∑ j : Fin 3, (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.equivFun u j •
          incidentTransferInput a R t (U (ket j)) y) :
    OccupiedIncidentInput a R t U := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis
  let column (j : Fin 3) := (hBasis j).toLp (incidentTransferInput a R t (U (ket j)))
  refine ⟨b.constr ℂ column, fun u hu => ?_⟩
  rw [Module.Basis.constr_apply_fintype]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  apply EventuallyEq.trans _ (hSum u hu).symm
  have h : ∀ᵐ y ∂((a.released.placement R).labelMeasure.prod volume), ∀ j,
      ((b.equivFun u j • column j : Lp x.H.E 2 _) : ReleaseIndex → x.H.E) y =
        b.equivFun u j • incidentTransferInput a R t (U (ket j)) y :=
    ae_all_iff.mpr fun j => (Lp.coeFn_smul _ _).trans ((hBasis j).coeFn_toLp.const_smul _)
  filter_upwards [h] with y hy
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hy j

theorem memLp (L : OccupiedIncidentInput a R t U) (u : Letters.E) (hu : ‖u‖ ≤ 1) :
    MemLp (incidentTransferInput a R t (U u)) 2
      ((a.released.placement R).labelMeasure.prod volume) :=
  (Lp.memLp (L.read u)).ae_eq (L.agrees u hu)

theorem toLp_eq (L : OccupiedIncidentInput a R t U) (u : Letters.E) (hu : ‖u‖ ≤ 1) :
    (L.memLp u hu).toLp (incidentTransferInput a R t (U u)) = L.read u :=
  Lp.ext ((L.memLp u hu).coeFn_toLp.trans (L.agrees u hu).symm)

private abbrev outMeasure (a : QG.Canonical.BH.Inputs B) (R : ℝ) : Measure JointIndex :=
  (a.released.placement R).labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))

private def stopped (U : Iso Letters x.H) : Letters.E →ₗ[ℂ] x.H.E :=
  f.stopped.symm.toLinearIsometry.toLinearMap.comp U.toLinearMap

private def output (R : ℝ) (U : Iso Letters x.H) :
    Letters.E →ₗ[ℂ] Lp x.H.E 2 (outMeasure a R) :=
  let P := a.released.placement R
  (coefficientIso P.output).toLinearMap.comp (P.working.toLinearMap.comp (stopped (f := f) U))

private def target (L : OccupiedIncidentInput a R t U) (hR : 0 < R) :
    Letters.E →ₗ[ℂ] Lp x.H.E 2 (outMeasure a R) :=
  (a.released.whole R hR t true).toLinearMap.comp L.read

private def good (L : OccupiedIncidentInput a R t U) (hR : 0 < R) :
    Letters.E →ₗ[ℂ] Lp x.H.E 2 ((outMeasure a R).restrict incidentGoodSet) :=
  (restrictLp incidentGoodSet).comp (output (a := a) R U - L.target hR)

private def outputTail (a : QG.Canonical.BH.Inputs B) (R : ℝ) (U : Iso Letters x.H) :
    Letters.E →ₗ[ℂ] Lp x.H.E 2 ((outMeasure a R).restrict incidentGoodSetᶜ) :=
  (restrictLp incidentGoodSetᶜ).comp (output (a := a) R U)

private def targetTail (L : OccupiedIncidentInput a R t U) (hR : 0 < R) :
    Letters.E →ₗ[ℂ] Lp x.H.E 2 ((outMeasure a R).restrict incidentGoodSetᶜ) :=
  (restrictLp incidentGoodSetᶜ).comp (L.target hR)

private def working (a : QG.Canonical.BH.Inputs B) (R : ℝ) (U : Iso Letters x.H) :
    Letters.E →ₗ[ℂ] x.H.E :=
  stopped (f := f) U - (a.released.placement R).working.toLinearMap.comp (stopped (f := f) U)

/-- Squared norms of the two restricted output errors, the released tail,
and the working projection loss, in the canonical transfer budget. -/
def budget (L : OccupiedIncidentInput a R t U) (hR : 0 < R) (u : Letters.E) : ℝ :=
  ‖L.good hR u‖^2 + ‖outputTail a R U u‖^2 + ‖L.targetTail hR u‖^2 + ‖working a R U u‖^2

private theorem output_ae (u : Letters.E) :
    output (a := a) R U u =ᵐ[outMeasure a R]
      (a.released.placement R).output.read ((a.released.placement R).working (f.stopped.symm (U u))) :=
  ((a.released.placement R).output.square _).coeFn_toLp

private theorem budget_eq (L : OccupiedIncidentInput a R t U) (hR : 0 < R) (u : Letters.E) :
    let P := a.released.placement R
    let v := U u
    let z := f.stopped.symm v
    let p := P.output.read (P.working z)
    let q := a.released.whole R hR t true (L.read u)
    let μ := outMeasure a R
    ENNReal.ofReal (L.budget hR u) =
      (∫⁻ y in incidentGoodSet, ENNReal.ofReal (‖p y - q y‖^2) ∂μ) +
      (∫⁻ y in incidentGoodSetᶜ, ENNReal.ofReal (‖p y‖^2) ∂μ) +
      (∫⁻ y in incidentGoodSetᶜ, ENNReal.ofReal (‖q y‖^2) ∂μ) +
      ENNReal.ofReal (‖z - P.working z‖^2) := by
  dsimp only
  rw [budget, ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ENNReal.ofReal_add (by positivity) (sq_nonneg _), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    sq_norm_eq_lintegral, sq_norm_eq_lintegral, sq_norm_eq_lintegral]
  congr 1
  congr 1
  · congr 1
    · apply lintegral_congr_ae
      filter_upwards [restrictValue_ae incidentGoodSet ((output (a := a) R U - L.target hR) u),
        ae_restrict_of_ae (s := incidentGoodSet) (Lp.coeFn_sub (output (a := a) R U u) (L.target hR u)),
        ae_restrict_of_ae (s := incidentGoodSet) (output_ae (a := a) (R := R) (U := U) u)]
        with y hy hd hp
      rw [show L.good hR u y = _ from hy, show ((output (a := a) R U - L.target hR) u) y = _ from hd,
        Pi.sub_apply, hp]
      rfl
    · apply lintegral_congr_ae
      filter_upwards [restrictValue_ae incidentGoodSetᶜ (output (a := a) R U u),
        ae_restrict_of_ae (s := incidentGoodSetᶜ) (output_ae (a := a) (R := R) (U := U) u)]
        with y hy hp
      rw [show outputTail a R U u y = _ from hy, hp]
  · apply lintegral_congr_ae
    filter_upwards [restrictValue_ae incidentGoodSetᶜ (L.target hR u)] with y hy
    rw [show L.targetTail hR u y = _ from hy]
    rfl

/-- The real budget is exactly the transfer test on the installed release,
including its prescribed compact age and centre limit. -/
theorem transfers_iff_budget (L : OccupiedIncidentInput a R t U) (hR : 0 < R) (m : ℕ)
    (u : Letters.E) (hu : ‖u‖ ≤ 1) :
    a.released.transfers R hR t (U u) m ↔ L.budget hR u ≤ (R^m)⁻¹ := by
  have hb := L.budget_eq hR u
  dsimp only at hb
  constructor
  · intro hT
    have h := transfer_budget_of_incidentInput R hR t (U u) m (L.memLp u hu) hT
    dsimp only at h
    rw [L.toLp_eq u hu, ← hb, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  · intro h
    apply transfers_of_incidentInput a R hR t (U u) m (L.memLp u hu)
    dsimp only
    rw [L.toLp_eq u hu, ← hb]
    exact ENNReal.ofReal_le_ofReal h

/-- Control the actual transfer on the occupied unit ball by the three
occupied letter transfers at twice the enlarged norm order. -/
theorem transfers_of_columns (L : OccupiedIncidentInput a R t U) (hR : 0 < R)
    (hLarge : 2 ≤ R) (m : ℕ)
    (hColumns : ∀ k : Fin 3, a.released.transfers R hR t (U (ket k)) (2*(m+2))) :
    ∀ u : Letters.E, ‖u‖ ≤ 1 → a.released.transfers R hR t (U u) m := by
  have hKet (k : Fin 3) : ‖ket k‖ ≤ 1 := ((EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.norm_eq_one k).le
  have hCol (k : Fin 3) := (L.transfers_iff_budget hR _ (ket k) (hKet k)).1 (hColumns k)
  have hPow : (R^(2*(m+2)))⁻¹ = ((R^(m+2))⁻¹)^2 := by
    rw [inv_pow, ← pow_mul, mul_comm (m+2) 2]
  simp only [budget, hPow] at hCol
  have hg (k : Fin 3) : ‖L.good hR (ket k)‖ ≤ (R^(m+2))⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hCol k, sq_nonneg ‖outputTail a R U (ket k)‖,
      sq_nonneg ‖L.targetTail hR (ket k)‖, sq_nonneg ‖working a R U (ket k)‖]
  have hp (k : Fin 3) : ‖outputTail a R U (ket k)‖ ≤ (R^(m+2))⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hCol k, sq_nonneg ‖L.good hR (ket k)‖,
      sq_nonneg ‖L.targetTail hR (ket k)‖, sq_nonneg ‖working a R U (ket k)‖]
  have hq (k : Fin 3) : ‖L.targetTail hR (ket k)‖ ≤ (R^(m+2))⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hCol k, sq_nonneg ‖L.good hR (ket k)‖,
      sq_nonneg ‖outputTail a R U (ket k)‖, sq_nonneg ‖working a R U (ket k)‖]
  have hw (k : Fin 3) : ‖working a R U (ket k)‖ ≤ (R^(m+2))⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hCol k, sq_nonneg ‖L.good hR (ket k)‖,
      sq_nonneg ‖outputTail a R U (ket k)‖, sq_nonneg ‖L.targetTail hR (ket k)‖]
  intro u hu
  apply (L.transfers_iff_budget hR m u hu).2
  have hsq {r : ℝ} (hr : 0 ≤ r) (h : r ≤ (R^(m+1))⁻¹) : r^2 ≤ ((R^(m+1))⁻¹)^2 :=
    pow_le_pow_left₀ hr h 2
  have hone : (R^m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith) (n := m))
  have hScale : 4 * ((R^(m+1))⁻¹)^2 ≤ (R^m)⁻¹ := by
    have hR2 : 4 * (R⁻¹)^2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      nlinarith
    rw [show R^(m+1) = R^m * R from pow_succ R m, mul_inv_rev, mul_pow, ← mul_assoc]
    calc
      _ ≤ 1 * ((R^m)⁻¹)^2 := mul_le_mul_of_nonneg_right hR2 (sq_nonneg _)
      _ ≤ (R^m)⁻¹ := by
        rw [one_mul, pow_two]
        exact mul_le_of_le_one_left (by positivity) hone
  unfold budget
  linarith only [hScale,
    hsq (norm_nonneg _) (occupied_next_order (L.good hR) hLarge (m+1) hg u hu),
    hsq (norm_nonneg _) (occupied_next_order (outputTail a R U) hLarge (m+1) hp u hu),
    hsq (norm_nonneg _) (occupied_next_order (L.targetTail hR) hLarge (m+1) hq u hu),
    hsq (norm_nonneg _) (occupied_next_order (working a R U) hLarge (m+1) hw u hu)]

end OccupiedIncidentInput

/-- Uniformity on the occupied time window of the frozen incident test. -/
def OccupiedEstimate (A : QG.Canonical.BH.Occupation B)
    (P : Bool → ∀ (R : ℝ), A.first ≤ R → ℝ → ℕ → Prop) : Prop :=
  ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
    ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
      (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      P i R h t m

/-- The three physical transfer tests and their joint input identification
on the same installed release. -/
def OccupiedReleaseColumns (a : QG.Canonical.BH.Inputs B) (A : QG.Canonical.BH.Occupation B) : Prop :=
  OccupiedEstimate A fun i R h t m =>
    Nonempty (OccupiedIncidentInput a R t ((A.cols i R h).atTime t)) ∧
      ∀ j : Fin 3,
        a.released.transfers R (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) t
          ((A.cols i R h).atTime t (ket j)) m

/-- The untruncated release budget on each basis column supplies its
canonical transfer test. -/
theorem occupied_release_columns_of_budget (A : QG.Canonical.BH.Occupation B)
    (hBudget : OccupiedEstimate A fun i R h t m =>
      ∃ L : OccupiedIncidentInput a R t ((A.cols i R h).atTime t),
        ∀ j : Fin 3, L.budget (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) (ket j) ≤ (R^m)⁻¹) :
    OccupiedReleaseColumns a A := by
  intro i m δ hδ
  filter_upwards [hBudget i m δ hδ] with R hL
  intro h t ht
  obtain ⟨L, hB⟩ := hL h t ht
  refine ⟨⟨L⟩, fun j => (L.transfers_iff_budget
    (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) m (ket j) ?_).2 (hB j)⟩
  exact ((EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.norm_eq_one j).le

/-- The two remaining recovery comparisons on the supplied return chart.
The working-projection comparison comes from the transfer test. -/
def OccupiedRecoveryColumns (I : OnInputs a) (A : QG.Canonical.BH.Occupation B) : Prop :=
  OccupiedEstimate A fun i R h t m =>
    ∀ j : Fin 3,
      let v := (A.cols i R h).atTime t (ket j)
      let y := I.terminal.decode R t v
      incidentReapplicationError (I.chart R t) (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) v ≤
        (R^m)⁻¹ ∧ ‖y - I.terminal.live y‖ ≤ (R^m)⁻¹

/-- The basis comparisons of the two physical inverses while the source is
in the loading window. -/
def OccupiedInverseColumns (A : QG.Canonical.BH.Occupation B) : Prop :=
  OccupiedEstimate A fun i R h t m =>
    t ≤ 120*R^3 → ∀ j : Fin 3,
      let v := (A.cols i R h).atTime t (ket j)
      ‖ordinary x v - f.stopped.symm v‖ ≤ (R^m)⁻¹

/-- The transfers and early inverse comparison on precisely the occupied
letters, for both pulses and every inverse-power order. -/
theorem occupied_transfers_of_column_bounds (A : QG.Canonical.BH.Occupation B)
    (hRelease : OccupiedReleaseColumns a A) (hInverse : OccupiedInverseColumns A) :
    OccupiedEstimate A fun i R h t m =>
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        let v := (A.cols i R h).atTime t u
        a.released.transfers R (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) t v m ∧
          (t ≤ 120*R^3 → ‖ordinary x v - f.stopped.symm v‖ ≤ (R^m)⁻¹) := by
  intro i m δ hδ
  have hStopped := occupied_stopped_of_column_bounds A hInverse i m δ hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ), hRelease i (2*(m+2)) δ hδ, hStopped] with R hR hL hS
  intro h t ht u hu
  obtain ⟨⟨L⟩, hT⟩ := hL h t ht
  exact ⟨L.transfers_of_columns (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) hR m hT u hu,
    hS h t ht u hu⟩

/-- Assemble the frozen occupation test with the same calibration and the
same return chart, from physical comparisons on the three basis columns. -/
theorem onOccupation_of_column_bounds (I : OnInputs a) (A : QG.Canonical.BH.Occupation B)
    (b : Radius) (hCal : a.released.calibrated b.b)
    (hRelease : OccupiedReleaseColumns a A) (hInverse : OccupiedInverseColumns A)
    (hRecovery : OccupiedRecoveryColumns I A) :
    a.onOccupation A b := by
  refine ⟨⟨I, occupied_return_of_column_bounds I A ?_⟩, hCal,
    occupied_transfers_of_column_bounds A hRelease hInverse⟩
  intro i m δ hδ
  filter_upwards [hRelease i (2*m) δ hδ, hRecovery i m δ hδ] with R hT hC
  intro h t ht j
  let hR := lt_of_lt_of_le (zero_lt_one.trans A.floor) h
  let v := (A.cols i R h).atTime t (ket j)
  exact ⟨(hC h t ht j).1, (hC h t ht j).2,
    working_error_le_of_transfers a R hR t v m ((hT h t ht).2 j)⟩

section AgeGuard

open QG.Canonical.BH.IdleLaw (Table activated)
open QG.ScalarModel.BH.IdleLaw (opens)
open QG.ScalarModel.BH (r)

/-- Compare the physical inverses by the rotation bound on the same
stopped coordinate, with the support supplied by the physical spectral law. -/
theorem occupied_inverse_le_of_activation_tail
    (T : Table B) (S : Spectral x.H (QG.ScalarModel.BH.IdleLaw.Setting × ℝ))
    (hFix : ∀ z, S.P {y | activated B T y.1 y.2 ≠ 0} z = 0 →
      (f.stopped.trans x.J.symm) z = z) (v : x.H.E) :
    ‖ordinary x v - f.stopped.symm v‖ ≤
      2 * ‖S.P {y | activated B T y.1 y.2 ≠ 0} (f.stopped.symm v)‖ := by
  have h := (QG.Scalar.Microscopic.rotation_tail_bound S (QG.Scalar.Microscopic.activated_tail_measurable T)
    (f.stopped.trans x.J.symm) hFix (f.stopped.symm v)).1
  simpa only [ordinary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using h

/-- The relative inverse on each actual early column is controlled by the
exceptional mass for the installed age spectral law. -/
theorem occupied_inverse_columns_of_activation_tail (A : QG.Canonical.BH.Occupation B)
    (T : Table B) (S : ℝ → ℝ → Spectral x.H (QG.ScalarModel.BH.IdleLaw.Setting × ℝ))
    (hGuard : OccupiedEstimate A fun i R h t m =>
      t ≤ 120*R^3 →
        (∀ z, (S R t).P {y | activated B T y.1 y.2 ≠ 0} z = 0 →
          (f.stopped.trans x.J.symm) z = z) ∧
        ∀ j : Fin 3, ‖(S R t).P {y | activated B T y.1 y.2 ≠ 0}
          (f.stopped.symm ((A.cols i R h).atTime t (ket j)))‖ ≤ (R^m)⁻¹) :
    OccupiedInverseColumns A := by
  intro i m δ hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ), hGuard i (m+1) δ hδ] with R hR h
  intro hMin t ht hTime j
  obtain ⟨hFix, hTail⟩ := h hMin t ht hTime
  refine (occupied_inverse_le_of_activation_tail T (S R t) hFix _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hTail j) (by norm_num)).trans ?_
  have h : 2 * R⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < R), one_mul]
    exact hR
  rw [show R^(m+1) = R^m * R from pow_succ R m, mul_inv_rev, ← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (R^m)⁻¹)

/-- A measurable exceptional region in the supplied spectral law suffices
if the remaining physical ages have the cubic margin on their own dyad. -/
theorem activation_tail_le_of_age_margin
    (T : Table B) (S : Spectral x.H (QG.ScalarModel.BH.IdleLaw.Setting × ℝ))
    {E : Set (QG.ScalarModel.BH.IdleLaw.Setting × ℝ)} (hE : MeasurableSet E)
    {R δ : ℝ} (hR : 1 ≤ R) (hδ : 2 ≤ δ*R^2)
    (hMargin : ∀ y ∉ E, r y.1.1 ≤ 4*R ∧ y.2 + δ*R^3 < opens y.1)
    (v : x.H.E) :
    ‖S.P {y | activated B T y.1 y.2 ≠ 0} v‖ ≤ ‖S.P E v‖ := by
  let K := {y : QG.ScalarModel.BH.IdleLaw.Setting × ℝ | activated B T y.1 y.2 ≠ 0}
  have hK : MeasurableSet K := QG.Scalar.Microscopic.activated_tail_measurable T
  have hSub : K ⊆ E := by
    intro y hy
    by_contra hn
    obtain ⟨hr, hm⟩ := hMargin y hn
    exact hy (QG.Scalar.Microscopic.activated_zero T y.1
      (QG.Scalar.Microscopic.protected_age_of_margin y.1 hR hr hδ hm).le)
  let := S.finite v
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← S.mass v _ hK, ← S.mass v _ hE]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)

end AgeGuard

end QG.Scalar.Binding
