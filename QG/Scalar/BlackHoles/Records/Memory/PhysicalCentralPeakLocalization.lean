import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralLiveDates
import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralLiveEntropy
import QG.Scalar.BlackHoles.Records.Memory.Peak

/-! The same measured density supplies the live comparison and excludes
later near maxima using the final live cap. -/

noncomputable section
open Filter Set
open scoped Classical ComplexOrder InnerProductSpace Matrix Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Canonical.BH.Page (curve pageDate z)

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}

private theorem centralPageCurve_continuous : Continuous (curve B.pair F i) := by
  have hz : Continuous (z B.pair F i) := by
    unfold z
    apply (Real.continuous_rpow_const (by norm_num)).comp
    fun_prop
  unfold curve QG.Canonical.BH.Page.h QG.Canonical.BH.Page.capacity
  fun_prop

set_option maxHeartbeats 1200000 in
/-- A deterministic live prefix supplies a common comparator on the actual
receive calendar. One finite settings event combines the live comparison
and the terminal cap, excluding every post-live near maximum and localizing
every near maximum from admission onward on the same measured density. -/
theorem eventually_centralPeakLocalization (U : Refinement)
    {M₀ B₀ Y μ η margin q fail radius ξ maxTol : ℝ}
    (hM : d.θ ≤ M₀) (hB : 0 < B₀) (hpage : 120 < pageDate B.pair F i)
    (hY : pageDate B.pair F i < Y) (hμ : 0 ≤ μ) (hη : 0 < η)
    (hmargin : η < margin) (hθcap : d.θ < μ - margin) (hq : 0 < q)
    (hfail : 0 < fail) (hradius : 0 < radius) (hmaxTol : 0 < maxTol)
    (htailGap : d.rate * μ ^ 2 + q * (d.rate * M₀ ^ 2) < curve B.pair F i (pageDate B.pair F i)) :
    ∃ tol > 0, tol ≤ maxTol ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (h : R ≥ A.first) (ε C δ : ℝ) (Q : Plan M A i h d ε C δ),
        Q.uniform U → ε ≤ 1 / 8 → massLevel d R Q.start / R ≤ M₀ →
        (Q.timing.rounds : ℝ) ≤ B₀ * R ^ 2 → Y ≤ Q.timing.endDate →
        let k := thermalFinalPrefix Q.timing
        let n := Q.timing.slots * thermalReleasedRound d R (pageDate B.pair F i)
        ∀ {I : Type} [Fintype I] (v : I → Fin 3 → Letters.E)
          (hv : ∀ a, ‖centralIdleVector (v a)‖ = 1),
          let spectrum (a : I) :=
            (Matrix.posSemidef_conjTranspose_mul_self (centralInputMatrix Q (v a))).isHermitian.eigenvalues
          (∀ a m, m ≤ k → |thermalPeakNumericalEntropy Q.timing m (spectrum a) / R ^ 2 -
            curve B.pair F i (thermalPrefixDate Q.timing m)| ≤ tol) →
          ∃ u : Q.timing.Port, u.val + 1 = n ∧
            1 - (Fintype.card I : ℝ) * (fail + η / q) ≤
              probabilityOf (fun r : Q.Settings => ∀ a (ρ : State Letters),
                Reduced (idleSplit (Fin 3) (Fin 3)).left.pull
                  (Density.pure (centralIdleVector (v a)) (hv a)) ρ →
                ∀ (V : Run Q r), V.charge ε →
                  ∃ ν : State Q.tape.H, Reduced V.read.record.pull ρ ν ∧
                    Q.route.recv u / R ^ 3 ∈ Icc 120 V.read.last ∧
                    (∀ y ∈ Icc 120 V.read.last, ∃ H, V.read.d.size ν (Q.tape.through y) H) ∧
                    (∃ H, V.read.d.size ν (Q.tape.through (Q.route.recv u / R ^ 3)) H ∧
                      curve B.pair F i (pageDate B.pair F i) - 3 * tol ≤ H / R ^ 2) ∧
                    (∀ y ∈ Icc 120 V.read.last, measuredPrefixLength Q.route y ≤ k →
                      ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
                        |H / R ^ 2 - curve B.pair F i
                          (thermalPrefixDate Q.timing (measuredPrefixLength Q.route y))| ≤ 2 * tol) ∧
                    (∀ y, 120 ≤ y → ScalarModel.BH.Page.peak V.read.d ν V.read.last y (ξ * R) →
                      measuredPrefixLength Q.route y < k ∧ |y - pageDate B.pair F i| < radius)) := by
  let page := pageDate B.pair F i
  let level := curve B.pair F i page
  let tail := d.rate * μ ^ 2 + q * (d.rate * M₀ ^ 2)
  obtain ⟨gap, hgap, hcurve⟩ := curve_gap B.pair F i (QG.Scalar.Barriers.alpha_pos F)
    (QG.Scalar.Barriers.sigmaRate_pos F) (half_pos hradius)
  let tol := min maxTol (min (gap / 8) ((level - tail) / 8))
  have htol : 0 < tol := lt_min hmaxTol
    (lt_min (by positivity) (div_pos (sub_pos.mpr htailGap) (by norm_num)))
  have htgap : tol ≤ gap / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have httail : tol ≤ (level - tail) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hcont : ContinuousAt (curve B.pair F i) page := centralPageCurve_continuous.continuousAt
  obtain ⟨dateTol, hdateTol, hclose⟩ := Metric.continuousAt_iff.mp hcont tol htol
  have hθ := d.positive.2.2.2.1.1
  have hloss : Tendsto (fun R : ℝ => ξ / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨tol, htol, min_le_left _ _, ?_⟩
  filter_upwards [eventually_centralLive_calendar (F := F) hM hpage hY
      (sub_pos.mpr hθcap) hdateTol,
    eventually_centralLive_cutDate (F := F) (d := d) (half_pos hradius),
    eventually_centralLiveEntropy_event (M := M) (A := A) (i := i) U hM hB htol hfail,
    eventually_centralPostLive_event (M := M) (A := A) (i := i) U
      (half_pos hθ) (half_lt_self hθ) hM hB hμ hη hmargin hq htol,
    hloss.eventually_lt_const htol] with R hcal hdates hlive hlate hloss
  intro h ε C δ Q hU hε hstart hround hend k n I _ v hv spectrum hprofile
  obtain ⟨hn₀, hnk, hk, hnDate, hkDate, hnClose, hθlo, hθhi⟩ := hcal.2 Q.timing hstart hend
  have hR := hcal.1
  have hθhi' : Q.timing.flow (thermalPrefixDate Q.timing k) ≤ μ - margin := by
    linarith only [hθhi]
  have hcenter := hclose (show dist (thermalPrefixDate Q.timing n) page < dateTol by
    rw [Real.dist_eq]; exact hnClose)
  rw [Real.dist_eq] at hcenter
  let u : Q.timing.Port := ⟨n - 1, by omega⟩
  have hu : u.val + 1 = n := by dsimp only [u]; omega
  refine ⟨u, hu, ?_⟩
  let _ := draw_nonempty Q.timing
  have hlive := hlive h ε C δ Q hU hε hstart hround hk hkDate v hv
  have hlate := hlate h ε C δ Q hU hε hstart hround hk hkDate hθlo hθhi' v hv
  rw [mul_add]
  refine (probabilityOf_and_lower _ _ hlive hlate).trans (probabilityOf_mono ?_)
  intro r hr a ρ hρ V hc
  obtain ⟨ν, hν, h_live⟩ := hr.1 a ρ hρ V hc
  have h_live' (y : ℝ) (hy : y ∈ Icc 120 V.read.last) (hm : measuredPrefixLength Q.route y ≤ k) :
      ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
        |H / R ^ 2 - curve B.pair F i (thermalPrefixDate Q.timing (measuredPrefixLength Q.route y))|
          ≤ 2 * tol := by
    obtain ⟨H, hH, hcmp⟩ := h_live y hy hm
    have hs := hprofile a _ hm
    refine ⟨H, hH, ?_⟩
    rw [show H / R ^ 2 - curve B.pair F i
        (thermalPrefixDate Q.timing (measuredPrefixLength Q.route y)) =
        (H / R ^ 2 - thermalPeakNumericalEntropy Q.timing (measuredPrefixLength Q.route y)
          (spectrum a) / R ^ 2) +
        (thermalPeakNumericalEntropy Q.timing (measuredPrefixLength Q.route y)
          (spectrum a) / R ^ 2 - curve B.pair F i
            (thermalPrefixDate Q.timing (measuredPrefixLength Q.route y))) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hcmp hs).trans_eq (by ring))
  let y₀ := Q.route.recv u / R ^ 3
  obtain ⟨hy₀, hlen₀⟩ := run_centralLive_receive V hR u (by rwa [hu])
  rw [hu] at hlen₀
  obtain ⟨H₀, hH₀, hH₀close⟩ :=
    h_live' y₀ hy₀ (show measuredPrefixLength Q.route y₀ ≤ k by rw [hlen₀]; exact hnk.le)
  have hH₀lo : level - 3 * tol ≤ H₀ / R ^ 2 := by
    rw [hlen₀] at hH₀close
    linarith only [(abs_le.mp hH₀close).1, (abs_lt.mp hcenter).1]
  have hsize (y : ℝ) (hy : y ∈ Icc 120 V.read.last) :
      ∃ H, V.read.d.size ν (Q.tape.through y) H := by
    by_cases hm : measuredPrefixLength Q.route y ≤ k
    · obtain ⟨H, hH, _⟩ := h_live' y hy hm
      exact ⟨H, hH⟩
    · obtain ⟨H, hH, _⟩ := hr.2 a ρ hρ V hc ν hν y hy (by omega)
      exact ⟨H, hH⟩
  refine ⟨ν, hν, hy₀, hsize, ⟨H₀, hH₀, hH₀lo⟩, h_live', fun y hy hp => ?_⟩
  let m := measuredPrefixLength Q.route y
  have hy' : y ∈ Icc 120 V.read.last := ⟨hy, hp.2.1.2⟩
  have hy₀' : y₀ ∈ Icc 0 V.read.last := ⟨(by norm_num : (0 : ℝ) ≤ 120).trans hy₀.1, hy₀.2⟩
  have hR₂ := sq_pos_of_pos hR
  have hlosscalc : (ξ * R) / R ^ 2 = ξ / R := by field_simp [hR.ne']
  have hm : m < k := by
    by_contra! hkm
    obtain ⟨H, hH, ht⟩ := hr.2 a ρ hρ V hc ν hν y hy' hkm
    have hpay : (tail + tol) * R ^ 2 + ξ * R < H₀ := by
      apply (div_lt_div_iff_of_pos_right hR₂).mp
      rw [add_div, mul_div_cancel_right₀ _ hR₂.ne', hlosscalc]
      linarith only [httail, hloss, hH₀lo, htol]
    exact centralPostLive_peak_excluded V hR hy₀' hH hH₀ ht hpay hp
  refine ⟨hm, ?_⟩
  by_contra! hdist
  have hchron := hdates Q.route hy (hm.trans_le hk)
  have hthermal : radius / 2 ≤ |thermalPrefixDate Q.timing m - page| := by
    have htri := abs_sub_le y (thermalPrefixDate Q.timing m) page
    linarith only [htri, hchron, hdist]
  have hcurveGap := hcurve _ hthermal
  obtain ⟨H, hH, hcmp⟩ := h_live' y hy' hm.le
  obtain ⟨S, hS, hnear⟩ := hp.2.2
  obtain ⟨T, hT, hnear⟩ := hnear y₀ hy₀'
  rw [measuredSize_unique V.read.d hS hH, measuredSize_unique V.read.d hT hH₀] at hnear
  have hnear' := (div_le_div_iff_of_pos_right hR₂).mpr hnear
  rw [add_div, hlosscalc] at hnear'
  linarith only [hcurveGap, (abs_le.mp hcmp).2, hnear', hH₀lo, hloss, htgap, htol]

end QG.Scalar.Records
