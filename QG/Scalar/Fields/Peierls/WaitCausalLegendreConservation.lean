import QG.Scalar.Fields.Peierls.WaitPeierlsLateSlice

/-! Conservation of the canonical pairing against a compactly carried homogeneous variation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048

/-- The full Legendre pairing is independent of the interior date. Only
the second homogeneous variation needs a compact spatial carrier on each
closed interior time slab. -/
theorem wait_homogeneousLegendreForm_eq {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) :
    let I := interior d i
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    ∀ {u v : Source},
      (∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' I) ∧ ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' I)) →
      (∀ n : ℕ, ContDiffOn ℝ n v.1 (Prod.fst ⁻¹' I) ∧ ContDiffOn ℝ n v.2 (Prod.fst ⁻¹' I)) →
      (∀ p : Four, p.1 ∈ I → (u.1 p).IsSymm ∧
        HasDerivAt (fun z : ℝ => fieldEq c (g + z • u.1) (φ + z • u.2) p) 0 0) →
      (∀ p : Four, p.1 ∈ I → (v.1 p).IsSymm ∧
        HasDerivAt (fun z : ℝ => fieldEq c (g + z • v.1) (φ + z • v.2) p) 0 0) →
      (∀ {a b : ℝ}, Icc a b ⊆ I → ∃ R : ℝ,
        ∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ → ZeroPerturbationGerm v p) →
      ∀ s ∈ I, ∀ t ∈ I,
        fullCanonicalForm (fun r => boundaryLegendreDirection c g φ u (s,r))
          (fun r => boundaryLegendreDirection c g φ v (s,r)) =
        fullCanonicalForm (fun r => boundaryLegendreDirection c g φ u (t,r))
          (fun r => boundaryLegendreDirection c g φ v (t,r)) := by
  intro I g φ u v hu hv huEq hvEq hCarry s hs t ht
  let D := (Prod.fst : Four → ℝ) ⁻¹' I
  have hI : IsOpen I := isOpen_Ioo
  have hD : IsOpen D := hI.preimage continuous_fst
  have hg (a b : Index) : ContDiffOn ℝ ∞ (fun p => g p a b) D :=
    (waitWaveCoefficient_smooth e hd hi (.metric a b)).mono fun _ hp => ⟨hp,mem_univ _⟩
  have hreg := (actualWait_metric_regularity (e := e) hd hi).2.2
  have hφ : ContDiffOn ℝ ∞ φ D :=
    (waitWaveCoefficient_smooth e hd hi .scalar).mono fun _ hp => ⟨hp,mem_univ _⟩
  have hentries {m : Metric4} (hm : ContDiffOn ℝ ∞ m D) (a b : Index) :
      ContDiffOn ℝ ∞ (fun p => m p a b) D := fun p hp =>
    (contDiffAt_metric_iff.mp (hm.contDiffAt (hD.mem_nhds hp)) a b).contDiffWithinAt
  have hgs : ContDiffOn ℝ ∞ g D := fun p hp =>
    (contDiffAt_metric_iff.mpr fun a b => (hg a b).contDiffAt (hD.mem_nhds hp)).contDiffWithinAt
  have hUm : ContDiffOn ℝ ∞ u.1 D := contDiffOn_infty.mpr fun n => (hu n).1
  have hUs : ContDiffOn ℝ ∞ u.2 D := contDiffOn_infty.mpr fun n => (hu n).2
  have hVm : ContDiffOn ℝ ∞ v.1 D := contDiffOn_infty.mpr fun n => (hv n).1
  have hVs : ContDiffOn ℝ ∞ v.2 D := contDiffOn_infty.mpr fun n => (hv n).2
  let j := einsteinScalarLagrangeCurrent c g φ u v
  have hj (k : Index) : ContDiffOn ℝ ∞ (j k) D :=
    einsteinScalarLagrangeCurrent_smooth hD hg (fun p hp => (hreg p hp).2) hφ
      (hentries hUm) hUs (hentries hVm) hVs k
  have hDiv (p : Four) (hp : p ∈ D) : (∑ k, d4 (j k) k p) = 0 := by
    have hEulerUm : (covariantEulerVariation c g φ u).1 p = 0 := congrArg Prod.fst (huEq p hp).2.deriv
    have hEulerUs : (covariantEulerVariation c g φ u).2 p = 0 := congrArg Prod.snd (huEq p hp).2.deriv
    have hEulerVm : (covariantEulerVariation c g φ v).1 p = 0 := congrArg Prod.fst (hvEq p hp).2.deriv
    have hEulerVs : (covariantEulerVariation c g φ v).2 p = 0 := congrArg Prod.snd (hvEq p hp).2.deriv
    have h := einsteinScalar_euler_lagrange_at_solution hD hg
      (fun p hp => (hreg p hp).1) (fun p hp => (hreg p hp).2) hφ
      (hentries hUm) hUs (fun p hp => (huEq p hp).1)
      (hentries hVm) hVs (fun p hp => (hvEq p hp).1) hp (wait_fieldEq_interior e hd hi hp)
    simpa [j,reciprocityPairDensity,hEulerUm,hEulerUs,hEulerVm,hEulerVs,contract] using h.symm
  let B (t : ℝ) := ∫ r, j 0 (t,r)
  have hDeriv (t : ℝ) (ht : t ∈ I) : HasDerivAt B 0 t := by
    obtain ⟨ε,hε,hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
    let a := t - ε / 2
    let b := t + ε / 2
    have hab : Icc a b ⊆ I := by
      intro s hs
      apply hεI
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by dsimp [a] at hs; linarith [hs.1],by dsimp [b] at hs; linarith [hs.2]⟩
    obtain ⟨R,hR⟩ := hCarry hab
    have hStrip := Ioo_subset_Icc_self.trans hab
    have hJ (k : Index) : ContDiffOn ℝ 1 (j k) (Prod.fst ⁻¹' Ioo a b) :=
      ((hj k).of_le (by simp)).mono (preimage_mono hStrip)
    have hComp (s : ℝ) (hs : s ∈ Ioo a b) (r : Space3)
        (hr : r ∉ Metric.closedBall 0 R) (k : Index) : j k (s,r) = 0 := by
      have hr' : R < ‖r‖ := by
        simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hr
      exact einsteinScalarLagrangeCurrent_zero_of_germ
        (Or.inr (hR (s,r) (Ioo_subset_Icc_self hs) hr')) k
    have hF := wait_current_timeFlux isOpen_Ioo hJ (isCompact_closedBall _ _) hComp
      (t := t) ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
    have hz : (∫ r, ∑ k, d4 (j k) k (t,r)) = 0 :=
      integral_eq_zero_of_ae (.of_forall fun r => hDiv (t,r) ht)
    rwa [hz] at hF
  have hSpan : uIcc s t ⊆ I := (convex_Ioo ..).ordConnected.uIcc_subset hs ht
  have hB : B s = B t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q hq => hDeriv q (hSpan hq))
      (by simp : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume s t)
    exact (sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using h.symm)).symm
  obtain ⟨hPoint,hShift⟩ := einsteinScalarLagrangeCurrent_time_legendre (c := c) hD hgs hφ
    hUm hUs hVm hVs (fun p hp => ⟨(hreg p hp).1,(huEq p hp).1,(hvEq p hp).1⟩)
    (fun _ hp => actualWait_positive_blocks hd hi hp)
  have hSlice (q : ℝ) (hq : q ∈ I) : B q =
      -fullCanonicalForm (fun r => boundaryLegendreDirection c g φ u (q,r))
        (fun r => boundaryLegendreDirection c g φ v (q,r)) := by
    obtain ⟨R,hR⟩ := hCarry (show Icc q q ⊆ I by simpa using hq)
    have hZero (r : Space3) (hr : r ∉ Metric.closedBall 0 R) :
        ZeroPerturbationGerm v (q,r) := by
      apply hR (q,r) (by simp)
      simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hr
    have hCont : Continuous (fun r => j 0 (q,r)) :=
      continuousOn_univ.mp ((hj 0).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => hq))
    exact integral_einsteinScalarLagrangeCurrent_time_legendre hI hq (isCompact_closedBall _ _)
      hZero (fun r => hPoint (q,r) hq) (fun k => (hShift k).of_le (by simp)) hCont
  exact neg_injective ((hSlice s hs).symm.trans (hB.trans (hSlice t ht)))

/-- Against any smooth homogeneous test, the source pairing equals the
negative Legendre boundary form of the causal difference at every interior
date, including dates inside the source's time support. -/
theorem wait_causalDifferenceLegendre_allSlices {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) :
    let I := interior d i
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    ∀ {J ret adv u : Source}, CompleteSource g φ I J →
      Green c g φ I J ret true → Green c g φ I J adv false →
      WaitSpatialCarrier d i ret → WaitSpatialCarrier d i adv →
      (∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' I) ∧ ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' I)) →
      (∀ p : Four, p.1 ∈ I → (u.1 p).IsSymm ∧
        HasDerivAt (fun z : ℝ => fieldEq c (g + z • u.1) (φ + z • u.2) p) 0 0) →
      ∀ t ∈ I, sourcePair g J u =
        -fullCanonicalForm (fun r => boundaryLegendreDirection c g φ u (t,r))
          (fun r => boundaryLegendreDirection c g φ (ret - adv) (t,r)) := by
  intro I g φ J ret adv u hJ hRet hAdv hRetCarry hAdvCarry hU hUEq t ht
  let v := ret - adv
  have hV (n : ℕ) : ContDiffOn ℝ n v.1 (Prod.fst ⁻¹' I) ∧
      ContDiffOn ℝ n v.2 (Prod.fst ⁻¹' I) :=
    ⟨(hRet.1 n).1.sub (hAdv.1 n).1,(hRet.1 n).2.sub (hAdv.1 n).2⟩
  have hVEq (p : Four) (hp : p.1 ∈ I) : (v.1 p).IsSymm ∧
      HasDerivAt (fun z : ℝ => fieldEq c (g + z • v.1) (φ + z • v.2) p) 0 0 := by
    refine ⟨(hRet.2 p hp).1.sub (hAdv.2 p hp).1,?_⟩
    simpa only [movePoints_zero] using
      wait_causalDifference_movePoints_homogeneous e hd hi hRet hAdv
        (X := (0 : Four → Four)) contDiffOn_const p hp
  have hCarry {a b : ℝ} (hab : Icc a b ⊆ I) : ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ → ZeroPerturbationGerm v p := by
    obtain ⟨Rr,hRr⟩ := hRetCarry hab
    obtain ⟨Ra,hRa⟩ := hAdvCarry hab
    refine ⟨max Rr Ra,fun p hp hR => ?_⟩
    have hr := hRr p hp ((le_max_left ..).trans_lt hR)
    have ha := hRa p hp ((le_max_right ..).trans_lt hR)
    exact ⟨(hr.1.and ha.1).mono fun q h => by simp [v,h.1,h.2],
      (hr.2.and ha.2).mono fun q h => by simp [v,h.1,h.2]⟩
  obtain ⟨s,hs,_,_,hLate⟩ :=
    wait_causalDifferenceLegendre_lateSlice e hd hi ⟨t,ht⟩ hJ hRet hAdv hRetCarry hAdvCarry
  exact (hLate u hU hUEq).trans (congrArg Neg.neg
    (wait_homogeneousLegendreForm_eq e hd hi hU hV hUEq hVEq hCarry s hs t ht))

end QG.Scalar.Fields
