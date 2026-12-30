import QG.Scalar.Measurements.Stations.Writing.StationCopyBattery
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic
import QG.Oscillator.Dynamics
import QG.Boson.Characteristics
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

/-! The joint Stone group of the field and the installed battery wait. -/

noncomputable section
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open QG.Scalar.Barriers (norm_cis hasDerivAt_cis)
open QG.Scalar.Records (split_commute swapLegs)
open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private response_stone_group response_stone_continuous from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private adjoint_unitaryOp from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

set_option autoImplicit false

private theorem pulseBattery_cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private def pulseBattery_phase (H : Hilbert) (t : ℝ) : Unitary H H where
  toLinearEquiv := LinearEquiv.smulOfUnit (M := H.E)
    (Units.mk0 (cis t) (Complex.exp_ne_zero _))
  norm_map' z := by
    change ‖cis t • z‖ = ‖z‖
    rw [norm_smul, norm_cis, one_mul]

private theorem pulseBattery_lift_continuous {H K Y : Hilbert} (J : Split H K Y)
    (T : ℝ → Unitary H H) (hT : ∀ v, Continuous (fun t => T t v)) (z : Y.E) :
    Continuous (fun t => J.left.pull (unitaryOp (T t)) z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact splitLeft_strong J (T := unitaryOp (T t))
    (fun s => (T s).toLinearIsometry.norm_toContinuousLinearMap_le)
    (fun v => (hT v).continuousAt) z

private theorem pulseBattery_pull_adjoint {H : Hilbert} (T : Unitary H H) (O : Op H) :
    pullOp T O = (unitaryOp T).adjoint * O * unitaryOp T := by
  rw [pullOp, adjoint_unitaryOp]

private theorem pulseBattery_pull_phase {H : Hilbert} {T : Unitary H H} {A : Op H}
    {t : ℝ} (hT : unitaryOp T = cis t • A) (O : Op H) : pullOp T O = A.adjoint * O * A := by
  have hphase : star (cis t) * cis t = 1 := by
    change (starRingEnd ℂ) (cis t) * cis t = 1
    rw [Complex.conj_mul', norm_cis]
    norm_num
  rw [pulseBattery_pull_adjoint, hT, ← ContinuousLinearMap.star_eq_adjoint]
  simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm (cis t) (star (cis t)), hphase, one_smul,
    ContinuousLinearMap.star_eq_adjoint]

/-- The common energy subtraction changes the Stone graph by a scalar and
leaves the hardware conjugation valid for every installed observable. -/
theorem stationPulseBattery {c : Constants} {x : Realized c} (lab : Apparatus x)
    {K Y : Hilbert} (J : Split lab.H K Y) {G : Spectrum x.H} {U : ℝ → Unitary x.H x.H}
    (hU : Stone G U) (L δ : ℝ) :
    let B := fun t => J.left.pull (lab.split.left.pull (unitaryOp (U t)))
    let W := fun t => J.left.pull (unitaryOp (stationCopyBattery lab L 0 t))
    ∃ (A : Spectrum Y) (V : ℝ → Unitary Y Y), Stone A V ∧
      (∀ t z, V t z = cis (-t*δ) • B t (W t z)) ∧
      (∀ (a t s : ℝ) (O : Op lab.H),
        J.left.pull (pullOp (stationCopyBattery lab L a (t+s))
          (pullOp (stationPrefixIdleLift lab.split (U (-s))).symm O)) =
        pullOp (V s) (J.left.pull (pullOp (stationCopyBattery lab L a t) O))) ∧
      ∀ z w, HasDerivAt (fun t => B t z) (Complex.I • w) 0 →
        ∀ e : ℝ, (∀ t, W t z = cis (-t*e) • z) →
        Graph A.operator z (w - ((e+δ:ℝ):ℂ) • z) := by
  let B (t : ℝ) := J.left.pull (lab.split.left.pull (unitaryOp (U t)))
  let D (a t : ℝ) := J.left.pull (unitaryOp (stationCopyBattery lab L a t))
  let W := D 0
  let F (t : ℝ) := stationPrefixIdleLift lab.split (U t)
  let V (t : ℝ) := ((stationPrefixIdleLift J (stationCopyBattery lab L 0 t)).trans
    (stationPrefixIdleLift J (F t))).trans (pulseBattery_phase Y (-t*δ))
  have hBop (t : ℝ) : unitaryOp (stationPrefixIdleLift J (F t)) = B t := by
    simp only [B, F, stationPrefixIdleLift_op]
  have hV (t : ℝ) (z : Y.E) : V t z = cis (-t*δ) • B t (W t z) := by
    change cis (-t*δ) • unitaryOp (stationPrefixIdleLift J (F t))
      (unitaryOp (stationPrefixIdleLift J (stationCopyBattery lab L 0 t)) z) = _
    rw [hBop, stationPrefixIdleLift_op]
  have hVop (t : ℝ) : unitaryOp (V t) = cis (-t*δ) • (B t * W t) :=
    ContinuousLinearMap.ext (hV t)
  have hUzero : unitaryOp (U 0) = 1 := by
    apply ContinuousLinearMap.ext
    intro z
    change U 0 z = z
    rw [show U 0 z = G.bounded (wave 0) z from hU.1 _ _, waveZero, boundedOne]
  have hBzero (z : Y.E) : B 0 z = z := by
    simp only [B, hUzero, lab.split.left.total, J.left.total, one_apply_eq_self]
  have hBadd (s t : ℝ) : B s * B t = B (s+t) := by
    simp only [B, stationLeft_mul]
    rw [show unitaryOp (U s) * unitaryOp (U t) = unitaryOp (U (s+t)) from
      ContinuousLinearMap.ext (response_stone_group hU s t)]
  have hWait (a t s : ℝ) : unitaryOp (stationCopyBattery lab L a t) *
      unitaryOp (stationCopyBattery lab L 0 s) = unitaryOp (stationCopyBattery lab L a (t+s)) := by
    simp only [stationCopyBattery_op]
    change (swapLegs lab.split).left.pull _ * (swapLegs lab.split).left.pull _ =
      (swapLegs lab.split).left.pull _
    rw [stationLeft_mul]
    congr 1
    apply ContinuousLinearMap.ext
    intro z
    change Oscillator.waitUnitary c.hbar lab.A (L*(t-a))
      (Oscillator.waitUnitary c.hbar lab.A (L*(s-0)) z) =
      Oscillator.waitUnitary c.hbar lab.A (L*(t+s-a)) z
    simp only [Oscillator.waitUnitary_character]
    rw [boundedMul _ (waveBB _) (waveBB _), ← waveAdd,
      show -(L*(t-a))/c.hbar + -(L*(s-0))/c.hbar = -(L*(t+s-a))/c.hbar by ring]
  have hDadd (a t s : ℝ) : D a t * W s = D a (t+s) := by
    simp only [D, W, stationLeft_mul, hWait]
  have hComm (s a t : ℝ) : Commute (B s) (D a t) := by
    apply stationPrefixIdle_commute J
    rw [stationCopyBattery_op]
    exact split_commute lab.split _ _
  have hgroup (s t : ℝ) (z : Y.E) : V s (V t z) = V (s+t) z := by
    have hprod : B s * W s * (B t * W t) = B (s+t) * W (s+t) := by
      calc
        _ = B s * (W s * B t) * W t := by noncomm_ring
        _ = (B s * B t) * (W s * W t) := by rw [← (hComm t 0 s).eq]; noncomm_ring
        _ = _ := by rw [hBadd, hDadd 0 s t]
    have hOp : unitaryOp (V s) * unitaryOp (V t) = unitaryOp (V (s+t)) := by
      rw [hVop, hVop, hVop, smul_mul_assoc, mul_smul_comm, smul_smul, hprod, ← pulseBattery_cis_add]
      congr 2
      ring
    exact DFunLike.congr_fun hOp z
  have hFcont (v : lab.H.E) : Continuous (fun t => F t v) := by
    change Continuous (fun t => unitaryOp (F t) v)
    simpa only [F, stationPrefixIdleLift_op] using
      pulseBattery_lift_continuous lab.split U (response_stone_continuous hU) v
  have hBcont (z : Y.E) : Continuous (fun t => B t z) := by
    simpa only [B, F, stationPrefixIdleLift_op] using pulseBattery_lift_continuous J F hFcont z
  have hWcont (z : Y.E) : Continuous (fun t => W t z) :=
    pulseBattery_lift_continuous J (stationCopyBattery lab L 0) (stationCopyBattery_continuous lab L 0) z
  have hCont (z : Y.E) : Continuous (fun t => V t z) := by
    simp_rw [hV]
    apply Continuous.smul (by unfold cis; fun_prop)
    apply continuous_iff_continuousAt.mpr
    intro t
    have hNorm (s : ℝ) : ‖B s‖ ≤ 1 := by
      rw [← hBop]; exact (stationPrefixIdleLift J (F s)).toLinearIsometry.norm_toContinuousLinearMap_le
    exact Scattering.tendsto_apply_of_uniform_bound hNorm (hWcont z).continuousAt
      (hBcont (W t z)).continuousAt
  obtain ⟨A, hA⟩ := QG.Boson.stone_exists V hgroup hCont
  refine ⟨A, V, hA, hV, ?_, ?_⟩
  · intro a t s O
    have hUinv : (U (-s)).symm = U s := by
      ext z
      apply (U (-s)).injective
      rw [LinearIsometryEquiv.apply_symm_apply, response_stone_group hU, neg_add_cancel]
      exact (DFunLike.congr_fun hUzero z).symm
    have hFinv : unitaryOp (F (-s)).symm = lab.split.left.pull (unitaryOp (U s)) := by
      dsimp only [F]
      rw [← adjoint_unitaryOp, stationPrefixIdleLift_op, ← pullAdjoint, adjoint_unitaryOp, hUinv]
    change J.left.pull (pullOp (stationCopyBattery lab L a (t+s)) (pullOp (F (-s)).symm O)) = _
    rw [pulseBattery_pull_phase (hVop s), pulseBattery_pull_adjoint (F (-s)).symm, hFinv]
    simp only [pulseBattery_pull_adjoint, ← stationLeft_mul, pullAdjoint]
    change (D a (t+s)).adjoint * ((B s).adjoint * J.left.pull O * B s) * D a (t+s) =
      (B s * W s).adjoint * ((D a t).adjoint * J.left.pull O * D a t) * (B s * W s)
    have hmove : B s * D a (t+s) = D a t * (B s * W s) := by
      rw [← hDadd a t s, ← mul_assoc, (hComm s a t).eq, mul_assoc]
    calc
      _ = (B s * D a (t+s)).adjoint * J.left.pull O * (B s * D a (t+s)) := by
        simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, mul_assoc]
      _ = _ := by
        rw [hmove]
        simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, mul_assoc]
  · intro z w hz e he
    apply (hA.2 _ _).mp
    have hp := (hasDerivAt_cis (-(e+δ)) 0).smul hz
    convert hp using 1
    · funext t
      rw [hV, he, map_smul, smul_smul, ← pulseBattery_cis_add]
      congr 2
      ring
    · change Complex.I • (w - ((e+δ:ℝ):ℂ) • z) =
        cis (-(e+δ)*0) • Complex.I • w +
          (Complex.I * ((-(e+δ):ℝ):ℂ) * cis (-(e+δ)*0)) • B 0 z
      have hphase : cis (-(e+δ)*0) = 1 := by simp [cis]
      rw [hBzero, hphase, one_smul, mul_one, Complex.ofReal_neg, mul_neg, neg_smul,
        smul_sub, smul_smul, sub_eq_add_neg]

end QG.Scalar.Measurements.Stations
