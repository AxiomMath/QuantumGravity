import QG.Scalar.Geometry.Dirichlet.EinsteinStationary
import QG.Scalar.Geometry.Dirichlet.PhaseGradient

/-! Translation covariance of the stationary auxiliary graph, reduced energy
and physical gradient. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

private theorem translated_ball {y : Amp} {r : ℝ} (hy : inBall r y) (x : Space3) :
    inBall r (DS.translate x y) :=
  ⟨X_translate hy.1 x, by rw [xNorm_translate]; exact hy.2⟩

private theorem coordinates_mem {y : Amp} {r : ℝ} (hy : inBall r y) :
    coordinates 2 y ∈ Metric.ball (0 : Phase) r := by
  rw [Metric.mem_ball, dist_zero_right]
  exact (coordinates_norm_le_xNorm hy.1).trans_lt hy.2

private theorem translate_smul (x : Space3) (t : ℝ) (y : Amp) :
    DS.translate x (t • y) = t • DS.translate x y := by
  funext k
  simp only [DS.translate, Pi.smul_apply]
  exact smul_comm _ _ _

private theorem translate_add (x : Space3) (y v : Amp) :
    DS.translate x (y + v) = DS.translate x y + DS.translate x v := by
  funext k
  exact smul_add _ _ _

private theorem graph_ray_analytic {c : Constants} (B : StationaryEnergy c) {y : Amp}
    (hy : inBall B.radius y) :
    AnalyticOnNhd ℝ (fun t : ℝ => B.w (coordinates 2 (t • y))) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hty : inBall B.radius (t • y) := ⟨x_smul t hy.1, by
    rw [xNorm_smul t hy.1, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (xNorm_nonneg _ _) ht.2).trans_lt hy.2⟩
  have hcoord : AnalyticAt ℝ (fun s : ℝ => coordinates 2 (s • y)) t := by
    simp only [coordinates_smul _ hy.1]
    exact analyticAt_id.smul analyticAt_const
  exact (B.graph_analytic _ (coordinates_mem hty)).comp (f := fun s : ℝ => coordinates 2 (s • y)) hcoord

private theorem StationaryEnergy.graph_translate_smooth {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y) (x : Space3) :
    B.w (coordinates 2 (DS.translate (-x) y)) = auxShift x (B.w (coordinates 2 y)) := by
  obtain ⟨F, hF, hz, hlinear, ε, hε, htest⟩ := representedResidual c
  obtain ⟨w, _, _, r, hr, d, hd, K, hK, hsolve⟩ :=
    solve_near_vacuum c F hF hz (residualLinearization c F hlinear)
  let ρ := min B.radius (min r (ε / 2))
  let η := min d (ε / 2)
  have hρ : 0 < ρ := lt_min B.positive (lt_min hr (half_pos hε))
  have hη : 0 < η := lt_min hd (half_pos hε)
  have hlocal (a : Amp) (ha : X 2 a) :
      ∀ᶠ t : ℝ in 𝓝 0, xNorm 2 (t • a) < ρ ∧ ‖B.w (coordinates 2 (t • a))‖ < η := by
    have hn : ContinuousAt (fun t : ℝ => |t| * xNorm 2 a) 0 :=
      (continuous_abs.mul continuous_const).continuousAt
    have hcoord : ContinuousAt (fun t : ℝ => coordinates 2 (t • a)) 0 := by
      simp only [coordinates_smul _ ha]
      exact (continuous_id.smul continuous_const :
        Continuous (fun t : ℝ => t • coordinates 2 a)).continuousAt
    have hw₀ : ContinuousAt B.w (coordinates 2 ((0 : ℝ) • a)) := by
      rw [coordinates_smul 0 ha, zero_smul]
      exact (B.graph_analytic 0 (Metric.mem_ball_self B.positive)).continuousAt
    have hnsmall := hn.eventually (gt_mem_nhds (by simpa using hρ :
      |(0 : ℝ)| * xNorm 2 a < ρ))
    have hwc : ContinuousAt (fun t : ℝ => B.w (coordinates 2 (t • a))) 0 :=
      hw₀.comp (f := fun t : ℝ => coordinates 2 (t • a)) hcoord
    have hwsmall := hwc.norm.eventually (gt_mem_nhds (by
      rwa [coordinates_smul 0 ha, zero_smul, B.graph_zero, norm_zero] :
      ‖B.w (coordinates 2 ((0 : ℝ) • a))‖ < η))
    simpa only [xNorm_smul _ ha, Function.comp_apply] using hnsmall.and hwsmall
  have hroot {a : Amp} (ha : SmoothEnergy a) (hn : xNorm 2 a < ρ)
      (hw : ‖B.w (coordinates 2 a)‖ < η) :
      F (coordinates 2 a, B.w (coordinates 2 a)) = 0 := by
    have haB : inBall B.radius a := ⟨ha 2, hn.trans_le (min_le_left _ _)⟩
    have hs := (B.constrained a haB ha).1
    have hsmall : xNorm 2 a + ‖B.w (coordinates 2 a)‖ < ε :=
      (add_lt_add (hn.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (hw.trans_le (min_le_right _ _))).trans_eq (add_halves ε)
    exact (stationaryCritical_iff_zero c a _ _ (htest a _ ha hsmall)
      (Energy.regularPoint_of_stationary hs ha) ha (fun f hf => (hs.regular f hf).1)
      hs.defined).2 hs.critical
  have he : (fun t : ℝ => B.w (coordinates 2 (t • DS.translate (-x) y))) =ᶠ[𝓝 0]
      (fun t : ℝ => auxShift x (B.w (coordinates 2 (t • y)))) := by
    filter_upwards [hlocal y hy.1, hlocal (DS.translate (-x) y) (X_translate hy.1 (-x))]
      with t ht htx
    let a := t • y
    let ax := t • DS.translate (-x) y
    have ha : SmoothEnergy a := fun m => x_smul t (hyS m)
    have hax : SmoothEnergy ax := fun m => x_smul t (X_translate (hyS m) (-x))
    have htrans : DS.translate (-x) a = ax := translate_smul _ _ _
    have hsmall : xNorm 2 a + ‖B.w (coordinates 2 a)‖ < ε :=
      (add_lt_add (ht.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (ht.2.trans_le (min_le_right _ _))).trans_eq (add_halves ε)
    have hshift := represented_zero_translate htest ha hsmall (hroot ha ht.1 ht.2) x
    rw [htrans] at hshift
    have hxnorm : ‖coordinates 2 ax‖ < r := (coordinates_norm_le_xNorm (hax 2)).trans_lt
      (htx.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have huniq := (hsolve _ hxnorm).2.2.2
    have hnorm : ‖auxShift x (B.w (coordinates 2 a))‖ < d := by
      rw [(auxShift x).norm_map]
      exact ht.2.trans_le (min_le_left _ _)
    exact ((huniq _ (htx.2.trans_le (min_le_left _ _))).mp (hroot hax htx.1 htx.2)).trans
      ((huniq _ hnorm).mp hshift).symm
  have hright : AnalyticOnNhd ℝ (fun t : ℝ => auxShift x (B.w (coordinates 2 (t • y))))
      (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((auxShift x).toContinuousLinearMap.analyticAt _).comp (graph_ray_analytic B hy t ht)
  have hfull := (graph_ray_analytic B (translated_ball hy (-x))).eqOn_of_preconnected_of_eventuallyEq
    hright isPreconnected_Icc (Set.left_mem_Icc.mpr zero_le_one) he
  simpa only [one_smul] using hfull (Set.right_mem_Icc.mpr zero_le_one)

theorem cutoff_translate (n : ℕ) (x : Space3) (y : Amp) :
    energyCutoff n (DS.translate x y) = DS.translate x (energyCutoff n y) := by
  classical
  funext k
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;>
    simp [energyCutoff, DS.translate, hk]

theorem cutoff_inBall {r : ℝ} {y : Amp} (hy : inBall r y) (n : ℕ) :
    inBall r (energyCutoff n y) := by
  classical
  let S := Metric.ball (0 : Space3) (n : ℝ)
  let w : Space3 → ℝ := S.indicator (fun k => ScalarModel.bracket k ^ 2)
  have hw : Measurable w :=
    (show Measurable (fun k : Space3 => ScalarModel.bracket k ^ 2) by unfold ScalarModel.bracket; fun_prop).indicator
      measurableSet_ball
  have hb (k : Space3) : |w k| ≤ 1 * ScalarModel.bracket k ^ 2 := by
    by_cases hk : k ∈ S <;> simp [w, hk, abs_of_nonneg (sq_nonneg (ScalarModel.bracket k)), sq_nonneg]
  have he : xWeight 2 (energyCutoff n y) = weightedAmp y w := by
    funext k
    by_cases hk : k ∈ S <;> simp [xWeight, weightedAmp, energyCutoff, w, S, hk]
  refine ⟨energyCutoff_smooth hy.1 n 2, ?_⟩
  rw [xNorm, he]
  exact ((weighted_amplitude_of_X hy.1 hw hb).2.trans_eq (one_mul _)).trans_lt hy.2

/-- The stationary auxiliary graph commutes with physical translations on
the full order-two ball, including nonsmooth free input data. -/
theorem StationaryEnergy.graph_translate {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (x : Space3) :
    B.w (coordinates 2 (DS.translate (-x) y)) = auxShift x (B.w (coordinates 2 y)) := by
  have hxt := translated_ball hy (-x)
  have hl := (B.graph_analytic _ (coordinates_mem hxt)).continuousAt.tendsto.comp
    (coordinates_cutoff_tendsto hxt.1)
  have hr := (auxShift x).continuous.continuousAt.tendsto.comp
    ((B.graph_analytic _ (coordinates_mem hy)).continuousAt.tendsto.comp
      (coordinates_cutoff_tendsto hy.1))
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Eventually.of_forall fun n => by
    change auxShift x (B.w (coordinates 2 (energyCutoff n y))) =
      B.w (coordinates 2 (energyCutoff n (DS.translate (-x) y)))
    rw [cutoff_translate]
    exact (B.graph_translate_smooth (cutoff_inBall hy n) (energyCutoff_smooth hy.1 n) x).symm

private theorem StationaryEnergy.energy_translate_smooth {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y) (x : Space3) :
    B.E (DS.translate (-x) y) = B.E y := by
  let f := fun r : Space3 => densityRatePair c (baseDensityValues c y (B.lift y) r)
    (baseDensityRates c y (B.lift y) r) (baseDensityRates c y (B.lift y) r)
  unfold StationaryEnergy.E
  rw [B.energy_reduced, B.energy_reduced,
    B.action_integral _ _ (smoothEnergy_translate hyS (-x)) (B.graph_in_action _ (translated_ball hy (-x))),
    B.action_integral _ _ hyS (B.graph_in_action _ hy), B.graph_translate hy x, realizeAux_shift]
  simp only [baseDensityValues_shift, baseDensityRates_shift]
  exact integral_add_right_eq_self (μ := volume) f x

/-- The full reduced energy is translation invariant on the order-two ball. -/
theorem StationaryEnergy.energy_translate {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (x : Space3) :
    B.E (DS.translate (-x) y) = B.E y := by
  have hxt := translated_ball hy (-x)
  have hl := (B.energy_analytic _ (coordinates_mem hxt)).continuousAt.tendsto.comp
    (coordinates_cutoff_tendsto hxt.1)
  have hr := (B.energy_analytic _ (coordinates_mem hy)).continuousAt.tendsto.comp
    (coordinates_cutoff_tendsto hy.1)
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Eventually.of_forall fun n => by
    change B.E (energyCutoff n y) = B.E (energyCutoff n (DS.translate (-x) y))
    rw [cutoff_translate]
    exact (B.energy_translate_smooth (cutoff_inBall hy n) (energyCutoff_smooth hy.1 n) x).symm

private theorem translate_cancel (x : Space3) (y : Amp) :
    DS.translate (-x) (DS.translate x y) = y := by
  funext k
  simp only [DS.translate, inner_neg_right, neg_neg, smul_smul]
  rw [cis, cis, ← Complex.exp_add]
  simp

private theorem pair_translate (x : Space3) (v w : Amp) :
    pairAmp (DS.translate x v) (DS.translate x w) = pairAmp v w := by
  apply integral_congr_ae
  exact Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
    simp only [DS.translate, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [mul_mul_mul_comm, Complex.conj_mul', cis, Complex.norm_exp_I_mul_ofReal]
    simp

/-- The physical gradient is translation covariant as a Fourier amplitude,
on the same order-two ball as its slope identity. -/
theorem PhaseGradient.grad_translate {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) {y : Amp} (hy : inBall G.radius y) (x : Space3) :
    G.grad (DS.translate (-x) y) =ᵐ[volume] DS.translate (-x) (G.grad y) := by
  have hxt := translated_ball hy (-x)
  let U := G.grad (DS.translate (-x) y)
  let V := DS.translate (-x) (G.grad y)
  have hU : X 2 U := G.grad_X _
  have hV : X 2 V := X_translate (G.grad_X _) (-x)
  have hdiff : X 2 (U - V) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using x_add hU (x_smul (-1) hV)
  have hsep := energyData_separates c hdiff (fun z => by
    let v := energyData c z
    let w := DS.translate x v
    have hv : X 2 v := CarrierLabels.smoothLabels c z 2
    have hw : X 2 w := X_translate hv x
    have he : (fun t : ℝ => B.E (DS.translate (-x) y + t • v)) =ᶠ[𝓝 0]
        (fun t : ℝ => B.E (y + t • w)) := by
      filter_upwards [energy_ray_ball hy hw] with t ht
      have htB : inBall B.radius (y + t • w) := ⟨ht.1, ht.2.trans_le G.subset⟩
      simpa only [translate_add, translate_smul, w, translate_cancel] using
        B.energy_translate htB x
    have hp := ((G.slope hxt hv).congr_of_eventuallyEq he.symm).unique (G.slope hy hw)
    have hpair : pairAmp V v = pairAmp (G.grad y) w := by
      simpa only [V, w, translate_cancel] using pair_translate (-x) (G.grad y) w
    have amp_of_X₂ {a : Amp} (ha : X 2 a) : Amplitude a := by
      have ha₀ := (lower_X (Nat.zero_le 2) ha).1
      change Amplitude (fun k => (ScalarModel.bracket k ^ 0) • a k) at ha₀
      simpa only [pow_zero, one_smul] using ha₀
    have hAmp := amp_of_X₂ hv
    have hUAmp := amp_of_X₂ hU
    have hVAmp := amp_of_X₂ hV
    have hneg : pairAmp (-V) v = -pairAmp V v := by
      simpa only [neg_one_smul, map_neg, map_one, neg_mul, one_mul] using
        Boson.pair_smul_left (-1) V v
    change (pairAmp (U - V) v).re = 0
    rw [sub_eq_add_neg, Boson.pair_add_left hUAmp (Boson.amplitude_neg hVAmp) hAmp,
      hneg, Complex.add_re, Complex.neg_re, hpair]
    change 2 * (pairAmp U v).re = 2 * (pairAmp (G.grad y) w).re at hp
    linarith)
  exact hsep.mono fun k hk => sub_eq_zero.mp hk

end QG.Scalar.Geometry.Dirichlet
