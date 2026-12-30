import QG.Scalar.Fields.Peierls.WaitChartFamily
import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Geometry.Dirichlet.EinsteinStationary

/-! Joint regularity of the selected canonical fields for the original amplitude ray. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Canonical.SmallBranch (AuxCoordinate)
open QG.Canonical.TangentBuffer (SmoothFamily)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily

private theorem canonical_lift_agrees_near_zero {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) :
    ∃ r > 0, ∀ y, inBall r y → SmoothEnergy y →
      inBall (einsteinStationary c).radius y ∧ (einsteinStationary c).lift y = e.lift y := by
  let B := einsteinStationary c
  have h0 : (0 : Phase) ∈ Metric.ball (0 : Phase) B.radius := Metric.mem_ball_self B.positive
  have hContinuous : ContinuousAt (fun z : Phase => (Fintype.card AuxCoordinate : ℝ) * ‖B.w z‖)
      0 := (B.graph_analytic 0 h0).continuousAt.norm.const_mul _
  have hNear : ∀ᶠ z in 𝓝 (0 : Phase),
      (Fintype.card AuxCoordinate : ℝ) * ‖B.w z‖ < e.stationaryBranch.auxRadius :=
    hContinuous.eventually_lt continuousAt_const (by
      rw [B.graph_zero, norm_zero, mul_zero]
      exact e.stationaryBranch.positive)
  obtain ⟨s, hs, hAux⟩ := Metric.eventually_nhds_iff.mp hNear
  let r := min B.radius (min e.radius s)
  refine ⟨r, lt_min B.positive (lt_min e.positive.1 hs), ?_⟩
  intro y hy hSmooth
  have hB : inBall B.radius y := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have he : inBall e.radius y := ⟨hy.1, hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hCoord : coordinates 2 y ∈ Metric.ball (0 : Phase) s := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt
      (hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hStationary := (B.constrained y hB hSmooth).1
  exact ⟨hB, e.stationaryBranch.unique y he hSmooth _ hStationary
    (smallAux_realizeAux (fun f hf => (hStationary.regular f hf).1) (hAux hCoord))⟩

set_option maxHeartbeats 1000000 in
private theorem canonical_ray_stationary_slab {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} (hy : SmoothEnergy y) {M : ℝ} (hM : 0 < M) :
    ∃ A : Set ℝ, IsOpen A ∧ (0 : ℝ) ∈ A ∧
      let D := A ×ˢ Ioo (-M) M
      let Z := fun p : ℝ × ℝ => e.flow (p.1 • y) p.2
      SmoothFamily Z D ∧ ∀ p ∈ D,
        inBall (einsteinStationary c).radius (Z p) ∧
          (einsteinStationary c).lift (Z p) = e.lift (Z p) := by
  obtain ⟨r, hr, hAgreement⟩ := canonical_lift_agrees_near_zero e
  have hBound : 0 < e.bound := zero_lt_one.trans_le e.positive.2.2.2.1
  let δ := min e.small (min (e.time / (2 * M)) (r / (2 * e.bound)))
  have hδ : δ ∈ Ioc 0 e.small :=
    ⟨lt_min e.positive.2.1 (lt_min (div_pos e.positive.2.2.1 (by positivity))
      (div_pos hr (by positivity))), min_le_left _ _⟩
  have hDate : M < e.time / δ := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp
      (show δ ≤ e.time / (2 * M) from (min_le_right _ _).trans (min_le_left _ _))
    exact (lt_div_iff₀ hδ.1).mpr (by nlinarith [mul_pos hδ.1 hM])
  have hSize : e.bound * δ < r := by
    have hs := (le_div_iff₀ (by positivity : 0 < 2 * e.bound)).mp
      (show δ ≤ r / (2 * e.bound) from (min_le_right _ _).trans (min_le_right _ _))
    nlinarith only [hs, hr]
  have hStart : xNorm 6 ((0 : ℝ) • y) ≤ δ := by
    rw [xNorm_smul 0 (hy 6), abs_zero, zero_mul]
    exact hδ.1.le
  obtain ⟨N⟩ := familyBuffer e isOpen_univ (mem_univ (0 : ℝ)) (smoothFamily_ray hy) hStart hδ
  let A := N.domain ∩ {a : ℝ | |a| * xNorm 6 y < δ}
  have hA : IsOpen A := N.openDomain.inter
    (isOpen_lt (continuous_id.abs.mul continuous_const) continuous_const)
  have hCentre : (0 : ℝ) ∈ A := ⟨N.centre, by
    change |(0 : ℝ)| * xNorm 6 y < δ
    simpa only [abs_zero, zero_mul] using hδ.1⟩
  let D := A ×ˢ Ioo (-M) M
  let Z (p : ℝ × ℝ) := e.flow (p.1 • y) p.2
  have hCoords (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ Z) D :=
    (N.planes m).mono fun p hp => ⟨hp.1.1,
      N.publicTime ((abs_lt.mpr hp.2).le.trans hDate.le)⟩
  have hReached (p : ℝ × ℝ) (hp : p ∈ D) : inBall r (Z p) ∧ SmoothEnergy (Z p) := by
    have hSmall : xNorm 6 (p.1 • y) ≤ δ := by
      rw [xNorm_smul p.1 (hy 6)]
      exact hp.1.2.le
    have ht : |p.2| ≤ e.time / δ := (abs_lt.mpr hp.2).le.trans hDate.le
    obtain ⟨hSol, _, hEvolution⟩ := e.evolution _ δ (fun m => x_smul p.1 (hy m)) hSmall hδ
    have hSmooth := (hSol.2 _ (abs_le.mp ht)).2.1
    exact ⟨⟨hSmooth 2, ((lower_X (by decide : 2 ≤ 6) (hSmooth 6)).2.trans
      (hEvolution _ ht).1).trans_lt hSize⟩, hSmooth⟩
  exact ⟨A, hA, hCentre, ⟨fun p hp => (hReached p hp).2, hCoords⟩,
    fun p hp => hAgreement (Z p) (hReached p hp).1 (hReached p hp).2⟩

/-- On a prescribed finite symmetric date interval, the selected ray has
smooth weighted coordinates and jointly smooth auxiliary fields on one open
amplitude neighborhood of zero. -/
theorem canonical_ray_fields_contDiffOn {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} (hy : SmoothEnergy y) {M : ℝ} (hM : 0 < M) :
    ∃ A : Set ℝ, IsOpen A ∧ (0 : ℝ) ∈ A ∧
      let D := A ×ˢ Ioo (-M) M
      let Z := fun p : ℝ × ℝ => e.flow (p.1 • y) p.2
      SmoothFamily Z D ∧ ∀ i : AuxiliarySlot,
        ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × Space3 => auxiliarySlot (e.lift (Z p.1)) i p.2)
          (D ×ˢ univ) := by
  obtain ⟨A, hA, hZero, hPhase, hLift⟩ := canonical_ray_stationary_slab e hy hM
  refine ⟨A, hA, hZero, hPhase, fun i => ?_⟩
  let D := A ×ˢ Ioo (-M) M
  let Z (p : ℝ × ℝ) := e.flow (p.1 • y) p.2
  let B := einsteinStationary c
  let z (p : (ℝ × ℝ) × Space3) := coordinates 2 (DS.translate (-p.2) (Z p.1))
  have hz : ContDiffOn ℝ ∞ z (D ×ˢ univ) := translated_family_coordinates hPhase.1 hPhase.2 2
  have hzBall : MapsTo z (D ×ˢ univ) (Metric.ball (0 : Phase) B.radius) := by
    intro p hp
    have hBall := (hLift p.1 hp.1).1
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm (X_translate hBall.1 _)).trans_lt
      (by rw [xNorm_translate]; exact hBall.2)
  have hGraph : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    B.graph_analytic.contDiffOn Metric.isOpen_ball.uniqueDiffOn
  let eval : Auxiliary 2 →L[ℝ] ℝ := scalarValue 0 ∘L slot i
  apply (eval.contDiff.comp_contDiffOn (hGraph.comp hz hzBall)).congr
  intro p hp
  change auxiliarySlot (e.lift (Z p.1)) i p.2 = eval (B.w (z p))
  rw [← (hLift p.1 hp.1).2]
  have hEval (a : Auxiliary 2) : eval a = auxiliarySlot (realizeAux a) i 0 := by
    rw [auxiliarySlot_realizeAux]
    rfl
  rw [hEval, show z p = coordinates 2 (DS.translate (-p.2) (Z p.1)) from rfl,
    B.graph_translate (hLift p.1 hp.1).1 p.2, auxiliarySlot_realizeAux_shift, zero_add]
  rfl

/-- On any prescribed finite symmetric date interval, the metric of the
selected background is jointly smooth in amplitude, date and position on a
single open amplitude neighborhood of zero. The slab includes every spatial
position and does not depend on the derivative order or metric entry. -/
theorem canonical_ray_metric_contDiffOn {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} (hy : SmoothEnergy y) {M : ℝ} (hM : 0 < M) :
    ∃ A : Set ℝ, IsOpen A ∧ (0 : ℝ) ∈ A ∧ ∀ i j,
      ContDiffOn ℝ ∞
        (fun p : ℝ × Four => metricPath c e.lift (e.flow (p.1 • y)) p.2 i j)
        {p : ℝ × Four | p.1 ∈ A ∧ p.2.1 ∈ Ioo (-M) M} := by
  obtain ⟨A, hA, hCentre, hPhase, hLift⟩ := canonical_ray_stationary_slab e hy hM
  let Z (p : ℝ × ℝ) := e.flow (p.1 • y) p.2
  obtain ⟨hMetric, _⟩ := QG.Scalar.Fields.stationarySlice_family_contDiffOn
    (einsteinStationary c) (fun p hp => ⟨(hLift p hp).1, hPhase.1 p hp⟩) hPhase.2
  refine ⟨A, hA, hCentre, fun i j => ?_⟩
  let reassoc (p : ℝ × Four) : (ℝ × ℝ) × Space3 := ((p.1, p.2.1), p.2.2)
  have hReassoc : ContDiff ℝ ∞ reassoc :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)
  refine ((hMetric i j).comp hReassoc.contDiffOn (fun p hp => ⟨hp, mem_univ _⟩)).congr ?_
  intro p hp
  change liftMetric c (Z (p.1, p.2.1)) (e.lift (Z (p.1, p.2.1))) p.2.2 i j =
    liftMetric c (Z (p.1, p.2.1)) ((einsteinStationary c).lift (Z (p.1, p.2.1))) p.2.2 i j
  rw [(hLift (p.1, p.2.1) hp).2]

end QG.Scalar.Laboratory
