import QG.Scalar.Laboratory.NewtonScalarFlow
import QG.Scalar.Laboratory.Newton.Flow.NewtonStaticSlope
import QG.Boson.FreeFlight

/-! Momentum reversal of the actual background supplies the time oddness
of the signed scalar Newton readout. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (energyData_smul xNorm_smul)

variable {c : Constants} {x : Realized c}

/-- Reversing the free momenta and the signed wait gives the same canonical
background trajectory, as an equality of the energy amplitudes almost everywhere. -/
def NewtonFlowMomentumReversal (B : QG.Canonical.Background x) : Prop :=
  ∀ (y : Amp) (δ t : ℝ), SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 B.small →
    |t| ≤ B.time / δ → B.flow (realMate y) t =ᵐ[volume] realMate (B.flow y (-t))

private theorem mate_weighted (y : Amp) (w : Space3 → ℝ) (hw : ∀ k, w (-k) = w k) :
    realMate (weightedAmp y w) = weightedAmp (realMate y) w := by
  funext k i
  simp [realMate, weightedAmp, hw, Complex.real_smul]

private theorem mate_energy_momentum (p : Test) (a : ℝ) :
    realMate (energyData c (a • momentumPulse p)) = energyData c ((-a) • momentumPulse p) := by
  have hlabel : reverseLabel (a • momentumPulse p) = (-a) • momentumPulse p := by
    simp [reverseLabel, momentumPulse, neg_smul]
  unfold energyData toEnergy
  rw [mate_weighted _ _ (fun k => by simp), ← amplitude_reverseLabel, hlabel]

private theorem ell_mate_momentum (q : Test) (y : Amp) :
    ell c (amplitude c.hbar (momentumPulse q)) (realMate y) =
      ell c (amplitude c.hbar (momentumPulse q)) y := by
  let v := toAmp c (amplitude c.hbar (momentumPulse q))
  have hv : realMate v = -v := by
    have hlabel : reverseLabel (momentumPulse q) = (-1 : ℝ) • momentumPulse q := by
      simp [reverseLabel, momentumPulse]
    change realMate (weightedAmp _ _) = -weightedAmp _ _
    rw [mate_weighted _ _ (fun k => by simp), ← amplitude_reverseLabel, hlabel]
    funext k
    simp [weightedAmp, amplitude_smul_label]
  have hp := mate_pair y (realMate v)
  rw [mate_involutive v, hv, ← neg_one_smul ℂ v, pair_smul_right, neg_one_mul, map_neg] at hp
  change 2 * (pairAmp (realMate y) v).im = 2 * (pairAmp y v).im
  rw [hp, Complex.neg_im, Complex.conj_im, neg_neg]

private theorem phase_reverse_momentum_ray (B : QG.Canonical.Background x)
    (hrev : NewtonFlowMomentumReversal B) (p q : Test) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ᶠ t : ℝ in 𝓝 0,
      newtonFlowPhase B (-t) (a • momentumPulse p) (momentumPulse q) =
        newtonFlowPhase B t ((-a) • momentumPulse p) (momentumPulse q) := by
  have hz := QG.Canonical.CarrierLabels.smoothLabels c (momentumPulse p) 6
  have hc : Continuous (fun a : ℝ => |a| * xNorm 6 (energyData c (momentumPulse p))) := by fun_prop
  have ha := (hc.continuousAt (x := (0 : ℝ))).eventually_lt_const
    (show |(0 : ℝ)| * xNorm 6 (energyData c (momentumPulse p)) < B.small by
      simpa using B.positive.2.1)
  filter_upwards [ha] with a ha'
  let T := B.time / B.small
  have hT : 0 < T := div_pos B.positive.2.2.1 B.positive.2.1
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hT] with t ht
  have ht' : |t| < T := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hsize : xNorm 6 (energyData c (a • momentumPulse p)) ≤ B.small := by
    simpa only [energyData_smul, xNorm_smul a hz] using ha'.le
  have hf := hrev (energyData c (a • momentumPulse p)) B.small t
    (QG.Canonical.CarrierLabels.smoothLabels c (a • momentumPulse p)) hsize
    ⟨B.positive.2.1, le_rfl⟩ ht'.le
  rw [mate_energy_momentum] at hf
  change ell c (amplitude c.hbar (momentumPulse q)) (B.flow (energyData c (a • momentumPulse p)) (-t)) =
    ell c (amplitude c.hbar (momentumPulse q)) (B.flow (energyData c ((-a) • momentumPulse p)) t)
  unfold ell at ⊢
  rw [realFrame_pair_congr hf EventuallyEq.rfl]
  exact (ell_mate_momentum q _).symm

private theorem momentumPulse_plane (p q : Test) (a r s : ℝ) :
    a • momentumPulse (r • p + s • q) =
      (a * r) • momentumPulse p + (a * s) • momentumPulse q := by
  simp [momentumPulse, smul_add, mul_smul]

/-- Momentum reversal negates the initial scalar momenta and preserves the
momentum-test phase. Amplitude oddness of the signed average gives time oddness. -/
theorem scalarNewtonSignal_time_odd_of_reversal (B : QG.Canonical.Background x)
    (hrev : NewtonFlowMomentumReversal B) (p q : Test) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      (fun t => scalarNewtonSignal B p q a (-t)) =ᶠ[𝓝 0]
        (fun t => -scalarNewtonSignal B p q a t) := by
  have hpair (i j : Bool) := phase_reverse_momentum_ray B hrev
    (fairSign i • p + fairSign j • q) q
  have href (j : Bool) := phase_reverse_momentum_ray B hrev (fairSign j • q) q
  have hg : ∀ᶠ a : ℝ in 𝓝 0, ∀ i j : Bool, ∀ᶠ t : ℝ in 𝓝 0,
      newtonFlowPhase B (-t) (a • momentumPulse (fairSign i • p + fairSign j • q)) (momentumPulse q) =
        newtonFlowPhase B t ((-a) • momentumPulse (fairSign i • p + fairSign j • q)) (momentumPulse q) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds,
    (Filter.eventually_all.mpr href).filter_mono nhdsWithin_le_nhds] with a ha hb
  filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (ha i),
    Filter.eventually_all.mpr hb] with t ht ht'
  calc
    scalarNewtonSignal B p q a (-t) = scalarNewtonSignal B p q (-a) t := by
      simp only [scalarNewtonSignal, scalarSignAverage]
      apply congrArg (fun z : ℝ => z / 4)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have H := ht i j
      rw [momentumPulse_plane, momentumPulse_plane] at H
      have H' := ht' j
      have hsingle : ∀ r : ℝ, r • momentumPulse (fairSign j • q) =
          (r * fairSign j) • momentumPulse q := by
        intro r
        simp [momentumPulse, mul_smul]
      rw [hsingle, hsingle] at H'
      rw [H, H']
    _ = -scalarNewtonSignal B p q a t := scalarNewtonSignal_odd_amplitude B p q a t

/-- The exact scalar part of the Newton force bound follows from canonical
momentum reversal for the installed background. -/
theorem scalarNewtonSignal_newton_remainder_of_reversal (B : QG.Canonical.Background x)
    (hrev : NewtonFlowMomentumReversal B) {p q f : Test} {e : TT} (hcal : calibrationData p q f e) :
    ∃ K > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      let D := 14 * Real.pi * y.1^3 * y.2 * linkEnergy q p
      |scalarNewtonSignal B p q y.1 y.2 + D * c.G| ≤ D * (K * (y.1^2 + y.2^2)) := by
  obtain ⟨d, hp, hq⟩ := hcal.2.2.1
  have hsep : Disjoint (tsupport p) (tsupport q) := by
    refine Set.disjoint_left.mpr fun y hy hz => (not_lt_of_ge (hq y hz).le) ?_
    simpa only [Metric.mem_ball, dist_zero_right] using hp hy
  apply scalarNewtonSignal_newton_remainder B p q (calibration_links_pos hcal).2
    (scalarNewtonSignal_time_odd_of_reversal B hrev p q)
  obtain ⟨K, hK, hc⟩ := scalarNewton_chartSlope x.Q.cutoff.chart p q hsep
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, (newtonFlow_scalar_hasDerivAt_of_chart B p q).filter_mono nhdsWithin_le_nhds]
    with a ha hd
  rw [show deriv (scalarNewtonSignal B p q a) 0 = _ from hd.deriv]
  exact ha

end QG.Scalar.Laboratory
