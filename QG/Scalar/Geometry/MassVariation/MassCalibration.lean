import QG.Scalar.Geometry.MassVariation.ContinuationAuxBounds
import QG.Scalar.Geometry.MassVariation.ContinuationStationary
import QG.Canonical.BlackHoles.Composite
import QG.Geometry.Constraints.Taylor
import QG.Scalar.Geometry.MassVariation.JetRadius
import QG.Scalar.Geometry.Dirichlet.StrongBranch

/-! Stationary mass branches and their covariance-ray germs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal NNReal

namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel ScalarModel.BH Canonical Canonical.BH.RegularFlow Canonical.BH.Calibration

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

private theorem order_six_near_inBall {radius δ : ℝ} {y u : Amp}
    (hy : SmoothEnergy y) (hu : SmoothEnergy u) (hsize : xNorm 6 y ≤ δ)
    (hnear : xNorm 6 (u - y) < radius - δ) : inBall radius u := by
  have hdiff : X 6 (u - y) := x_sub (hu 6) (hy 6)
  have hsum : xNorm 6 u ≤ xNorm 6 y + xNorm 6 (u - y) := by
    have he : y + (u - y) = u := by abel
    simpa only [he] using xNorm_add_le (hy 6) hdiff
  exact ⟨hu 2, (lower_X (by decide : 2 ≤ 6) (hu 6)).2.trans_lt (by linarith)⟩

private theorem smooth_packet {y v : Amp} (hy : SmoothEnergy y)
    (hv : SmoothEnergy (toEnergy units v)) (t : ℝ) : SmoothEnergy (packet y v t) :=
  fun m => x_add (hy m) (x_smul t (hv m))

private theorem eventually_packet_near {y v : Amp} (hv : X 6 (toEnergy units v))
    {d : ℝ} (hd : 0 < d) : ∀ᶠ t : ℝ in 𝓝 0, xNorm 6 (packet y v t - y) < d := by
  have he (t : ℝ) : packet y v t - y = t • toEnergy units v := by
    simp [packet, add_comm y]
  simp_rw [he, xNorm_smul _ hv]
  have hc : Continuous (fun t : ℝ => |t| * xNorm 6 (toEnergy units v)) :=
    continuous_abs.mul continuous_const
  exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hd))

private theorem calibration_energy_germ (B : StationaryEnergy units) {y v : Amp} {δ : ℝ}
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v))
    (hsize : xNorm 6 y ≤ δ) (hδ : δ < B.radius) :
    (fun t => Energy.action units (packet y v t) 0 (B.lift (packet y v t))) =ᶠ[𝓝 0]
      fun t => B.e (coordinates 2 (packet y v t)) := by
  filter_upwards [eventually_packet_near (y := y) (hv 6) (sub_pos.mpr hδ)] with t ht
  have hs := smooth_packet hy hv t
  exact (B.constrained (packet y v t) (order_six_near_inBall hy hs hsize ht) hs).2.2.1.symm

/-- The order-six neighborhood uses the same stationary lift for every
covariance direction, and the physical mass is analytic on each ray. -/
def StationaryEnergy.calibrationBranch (B : StationaryEnergy units) {y : Amp} {δ : ℝ}
    (hy : SmoothEnergy y) (hsize : xNorm 6 y ≤ δ) (hδ : δ < B.radius) :
    Branch y (B.lift y) where
  lift := B.lift
  base := rfl
  stationarity := ⟨B.radius - δ, sub_pos.mpr hδ, fun u hu hnear =>
    (B.constrained u (order_six_near_inBall hy hu hsize hnear) hu).1⟩
  smooth := by
    intro v _ hv
    let f (t : ℝ) := B.e (coordinates 2 (packet y v t))
    have hb : coordinates 2 y ∈ Metric.ball (0 : Phase) B.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (coordinates_norm_le_xNorm (hy 2)).trans_lt
        (((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hsize).trans_lt hδ)
    have hc : AnalyticAt ℝ (fun t : ℝ => coordinates 2 (packet y v t)) 0 := by
      simp only [packet, coordinates_add (hy 2) (x_smul _ (hv 2)), coordinates_smul _ (hv 2)]
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hb' : coordinates 2 (packet y v 0) ∈ Metric.ball (0 : Phase) B.radius := by
      simpa only [packet, zero_smul, add_zero] using hb
    have hf : AnalyticAt ℝ f 0 := (B.energy_analytic _ hb').comp
      (f := fun t : ℝ => coordinates 2 (packet y v t)) hc
    exact hf.contDiffAt.congr_of_eventuallyEq (calibration_energy_germ B hy hv hsize hδ)

/-- The mass Hessian is the actual diagonal of the reduced analytic energy. -/
theorem StationaryEnergy.calibrationBranch_hessian (B : StationaryEnergy units)
    {y v : Amp} {δ : ℝ} (hy : SmoothEnergy y) (hsize : xNorm 6 y ≤ δ) (hδ : δ < B.radius)
    (hv : SmoothEnergy (toEnergy units v)) :
    (B.calibrationBranch hy hsize hδ).hessian v =
      iteratedFDeriv ℝ 2 B.e (coordinates 2 y) (fun _ => coordinates 2 (toEnergy units v)) := by
  let z := coordinates 2 y
  let q := coordinates 2 (toEnergy units v)
  have hz : z ∈ Metric.ball (0 : Phase) B.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm (hy 2)).trans_lt
      (((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hsize).trans_lt hδ)
  have ha : AnalyticAt ℝ (fun u : Phase => B.e (u + z)) 0 :=
    (B.energy_analytic _ hz).comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add z)
  change iteratedDeriv 2 (fun t => Energy.action units (packet y v t) 0 (B.lift (packet y v t))) 0 = _
  rw [(calibration_energy_germ B hy hv hsize hδ).iteratedDeriv_eq 2]
  have he (t : ℝ) : coordinates 2 (packet y v t) = t • q + z := by
    rw [packet, coordinates_add (hy 2) (x_smul t (hv 2)), coordinates_smul t (hv 2)]
    exact add_comm _ _
  simp_rw [he]
  rw [QG.Geometry.iteratedDeriv_ray ha, iteratedFDeriv_comp_add_right, zero_add]

/-- The mass Hessian has a common quadratic bound on all order-six
entrances in a sufficiently small ball, before any control is chosen. -/
theorem StationaryEnergy.calibration_hessian_uniform (B : StationaryEnergy units) :
    ∃ δ > 0, ∃ hδ : δ < B.radius, ∃ C > 0, ∀ {y v : Amp} (hy : SmoothEnergy y)
      (hsize : xNorm 6 y ≤ δ), SmoothEnergy (toEnergy units v) →
      |(B.calibrationBranch hy hsize hδ).hessian v| ≤ C * xNorm 6 (toEnergy units v) ^ 2 := by
  obtain ⟨p, R, hp⟩ := B.energy_analytic 0 (Metric.mem_ball_self B.positive)
  obtain ⟨r, hr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨C, hC, hbound⟩ := iteratedFDeriv_bound_of_powerSeries hp hrR 2
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  let δ := min (r : ℝ) (B.radius / 2)
  have hδ : δ < B.radius := (min_le_right _ _).trans_lt (half_lt_self B.positive)
  refine ⟨δ, lt_min hr₀ (half_pos B.positive), hδ, C, hC, fun {y v} hy hsize hv => ?_⟩
  have hy' : ‖coordinates 2 y‖ ≤ (r : ℝ) := (coordinates_norm_le_xNorm (hy 2)).trans
    (((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hsize).trans (min_le_left _ _))
  have hv' : ‖coordinates 2 (toEnergy units v)‖ ≤ xNorm 6 (toEnergy units v) :=
    (coordinates_norm_le_xNorm (hv 2)).trans (lower_X (by decide : 2 ≤ 6) (hv 6)).2
  rw [B.calibrationBranch_hessian hy hsize hδ hv, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 B.e (coordinates 2 y)).le_opNorm _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  exact hbound _ hy'

/-- The compact-date clause of `Calibration.checked` supplies the same
continuation solver that is used in its covariance-ray comparisons. The
local small-class condition identifies that solver with the Einstein lift. -/
theorem StationaryEnergy.calibration_on_compact_dates (B : StationaryEnergy units)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {δ : ℝ} (hδ : δ < B.radius) (hsize : ∀ a ∈ K, xNorm 6 (A.y a) ≤ δ)
    (hsmall : ∀ a ∈ K, ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
      ∀ᶠ t : ℝ in 𝓝 0,
        SmallBranch.smallAux B.stationaryBranch.auxRadius (A.solve a (packet (A.y a) v t))) :
    ∃ d > 0, ∃ C : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d C (A.solve a) ∧
      ∃ M : Branch (A.y a) (A.a a), M.lift = B.lift ∧
        ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
          M.lift ∘ packet (A.y a) v =ᶠ[𝓝 0] A.solve a ∘ packet (A.y a) v := by
  obtain ⟨I, _, _, hIK, _, _, _, d, hd, _, _, _, ⟨C, hC⟩, _⟩ := A.moves K hK
  refine ⟨d, hd, C, fun a ha => ⟨hC a (hIK ha), ?_⟩⟩
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hzero : SmoothEnergy (toEnergy units (0 : Amp)) := by
    have he : toEnergy units (0 : Amp) = 0 := by
      funext k
      simp [toEnergy, weightedAmp]
    rw [he]
    exact x_zero
  have hsmall₀ : SmallBranch.smallAux B.stationaryBranch.auxRadius (A.a a) := by
    have h := (hsmall a ha 0 Boson.zero_amplitude hzero).self_of_nhds
    simpa only [packet, zero_smul, add_zero, (hC a (hIK ha)).1] using h
  have hb₀ : inBall B.radius (A.y a) :=
    ⟨hy 2, (((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans (hsize a ha)).trans_lt hδ)⟩
  have hbase : B.lift (A.y a) = A.a a := (B.stationaryBranch.unique _ hb₀ hy _
    (A.lift a).2.2.2.2.2.1 hsmall₀).symm
  let M₀ := B.calibrationBranch hy (hsize a ha) hδ
  let M : Branch (A.y a) (A.a a) := {
    lift := B.lift
    base := hbase
    stationarity := M₀.stationarity
    smooth := M₀.smooth }
  refine ⟨M, rfl, fun v hv hvs => ?_⟩
  filter_upwards [eventually_packet_near (y := A.y a) (hvs 6) hd,
    eventually_packet_near (y := A.y a) (hvs 6) (sub_pos.mpr hδ),
    hsmall a ha v hv hvs] with t ht hb hs
  have hu := smooth_packet hy hvs t
  have hp := ((hC a (hIK ha)).2 _ hu ht).1
  exact (B.stationaryBranch.unique _ (order_six_near_inBall hy hu (hsize a ha) hb) hu _ hp hs).symm

/-- The continuation's stationary estimates supply the finite norms on
covariance rays. A small centre and continuity of the auxiliary norm
then identify the mass germ for each direction. -/
theorem StationaryEnergy.calibration_on_compact_dates_of_continuous_aux_norm
    (B : StationaryEnergy units)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {δ : ℝ} (hδ : δ < B.radius) (hsize : ∀ a ∈ K, xNorm 6 (A.y a) ≤ δ)
    (hcentre : ∀ a ∈ K, SmallBranch.auxNorm (A.a a) < B.stationaryBranch.auxRadius)
    (hcont : ∀ a ∈ K, ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
      ContinuousAt (fun t : ℝ => SmallBranch.auxNorm (A.solve a (packet (A.y a) v t))) 0) :
    ∃ d > 0, ∃ C : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d C (A.solve a) ∧
      ∃ M : Branch (A.y a) (A.a a), M.lift = B.lift ∧
        ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
          M.lift ∘ packet (A.y a) v =ᶠ[𝓝 0] A.solve a ∘ packet (A.y a) v := by
  apply B.calibration_on_compact_dates A hK hδ hsize
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨C, hC⟩, _⟩ := A.moves K hK
  intro a ha v hv hvs
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hchart := hC a (hKI ha)
  have hbase : SmallBranch.smallAux B.stationaryBranch.auxRadius (A.solve a (A.y a)) :=
    ⟨onBranch_memLp_derivative hchart hy (by simpa using hd), hchart.1.symm ▸ hcentre a ha⟩
  apply B.packet_eventually_smallAux hbase _ (hcont a ha v hv hvs)
  filter_upwards [eventually_packet_near (y := A.y a) (hvs 6) hd] with t ht
  exact onBranch_memLp_derivative hchart (smooth_packet hy hvs t) ht

/-- Install the one mass branch per entrance in all the supplied controls,
keeping their physical states, covariance directions and velocities. -/
theorem StationaryEnergy.calibration_controls_on_compact_dates (B : StationaryEnergy units)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {δ : ℝ} (hδ : δ < B.radius) (hsize : ∀ a ∈ K, xNorm 6 (A.y a) ≤ δ)
    (hsmall : ∀ a ∈ K, ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
      ∀ᶠ t : ℝ in 𝓝 0,
        SmallBranch.smallAux B.stationaryBranch.auxRadius (A.solve a (packet (A.y a) v t)))
    {c : Constants} {x : Realized c} (w : Field x) (p : Composite.Prior)
    (ρ : ℝ → ℕ → ℝ → State x.H) (D : ∀ a n, Difference p n (A.tangent a p.date))
    (v : ℝ → ℕ → Amp) :
    ∃ T : ∀ a ∈ K, ∀ n, Control p w A a n,
      ∃ d > 0, ∃ C : ℕ → ℝ, ∀ a (ha : a ∈ K),
        Canonical.BH.onBranch (A.y a) (A.a a) 6 d C (A.solve a) ∧
        ∃ M : Branch (A.y a) (A.a a), M.lift = B.lift ∧ ∀ n,
          (T a ha n).ρ = ρ a n ∧ (T a ha n).diff = D a n ∧
          (T a ha n).velocity = v a n ∧ (T a ha n).mass = M ∧ (T a ha n).agrees (A.solve a) := by
  obtain ⟨d, hd, C, hC⟩ := B.calibration_on_compact_dates A hK hδ hsize hsmall
  choose M hM hagree using fun a (ha : a ∈ K) => (hC a ha).2
  refine ⟨fun a ha n => ⟨ρ a n, D a n, M a ha, v a n⟩, d, hd, C, fun a ha =>
    ⟨(hC a ha).1, M a ha, hM a ha, fun n => ⟨rfl, rfl, rfl, rfl, ?_⟩⟩⟩
  intro i
  exact hagree a ha _ ((D a n).regular i).1 ((D a n).regular i).2

end QG.Scalar.Geometry.Dirichlet
