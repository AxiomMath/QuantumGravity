import QG.Scalar.Laboratory.NewtonPhases
import QG.Geometry.Hamiltonian.QuadraticVertex
import QG.Canonical.CarrierLabels
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Spectral.Forms

/-! The opening energy and terminal phase of the actual Newton trials. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Geometry (energyData_smul xNorm_smul xNorm_nonneg lower_X)

variable {c : Constants} {x : Realized c}

private theorem inverse_sqrt_le_label_weight (k : Space3) :
    (Real.sqrt ‖k‖)⁻¹ ≤ 1 + ‖k‖ ^ (-3 / 4 : ℝ) := by
  by_cases hz : k = 0
  · subst k
    simp only [norm_zero, Real.sqrt_zero, inv_zero]
    positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg k)]
  by_cases h : ‖k‖ ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz) h (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge h)) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))

private theorem labelProbe_weight_bound (c : Constants) (m : ℕ) (k : Space3) :
    (1 + c.hbar * ‖k‖) ^ m * (1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) ≤
      ((max 1 c.hbar) ^ m * (1 + (Real.sqrt c.hbar)⁻¹)) * labelWeight m k := by
  have hp : 1 + c.hbar * ‖k‖ ≤ max 1 c.hbar * (1 + ‖k‖) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hs : 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹ ≤
      (1 + (Real.sqrt c.hbar)⁻¹) * (1 + ‖k‖ ^ (-3 / 4 : ℝ)) := by
    rw [Real.sqrt_mul c.quantum.le, mul_inv]
    have hm := mul_le_mul_of_nonneg_left (inverse_sqrt_le_label_weight k) (inv_nonneg.mpr (Real.sqrt_nonneg c.hbar))
    have hn : 0 ≤ ‖k‖ ^ (-3 / 4 : ℝ) := by positivity
    nlinarith only [hm, hn]
  calc
    _ ≤ (max 1 c.hbar * (1 + ‖k‖)) ^ m *
        ((1 + (Real.sqrt c.hbar)⁻¹) * (1 + ‖k‖ ^ (-3 / 4 : ℝ))) :=
      mul_le_mul (pow_le_pow_left₀ (by have := c.quantum; positivity) hp _) hs
        (by positivity) (by positivity)
    _ = _ := by rw [labelWeight, mul_pow]; ring

private theorem amplitude_of_weight_bound (c : Constants) (z : Label) (m : ℕ)
    {weight : Space3 → ℝ} (hm : Measurable weight) (hw : ∀ k, 0 ≤ weight k)
    {K : ℝ} (hK : ∀ k, weight k ≤ K * labelWeight m k) :
    Amplitude (weightedAmp (amplitude c.hbar z) weight) := by
  have h := amplitude_valid c.quantum z
  refine ⟨fun i => (((weighted_amplitude_valid m c.quantum z).1 i).norm.const_mul K).mono'
    (hm.aestronglyMeasurable.smul (h.1 i).aestronglyMeasurable) ?_, ?_⟩
  · filter_upwards with k
    have hw' : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
    simp only [weightedAmp, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hw k), abs_of_nonneg hw', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK k) (norm_nonneg _)
  · filter_upwards [h.2] with k hk
    exact screen_smul (weight k) hk

/-- Every actual Schwartz label gives a probe admissible for the trajectory law,
including the inverse-square-root weight at small momentum. -/
theorem newton_label_probe (c : Constants) (z : Label) : Probe c (amplitude c.hbar z) := by
  refine ⟨amplitude_valid c.quantum z, fun m => ?_⟩
  unfold probeWeight
  exact amplitude_of_weight_bound c z m (by fun_prop) (fun k => by have := c.quantum; positivity)
    (labelProbe_weight_bound c m)

private theorem newton_label_toAmp (c : Constants) (z : Label) :
    Amplitude (toAmp c (amplitude c.hbar z)) := by
  unfold toAmp
  refine amplitude_of_weight_bound c z 0 (by fun_prop) (fun k => by positivity)
    (K := (Real.sqrt c.hbar)⁻¹) fun k => ?_
  rw [Real.sqrt_mul c.quantum.le, mul_inv, labelWeight, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (inverse_sqrt_le_label_weight k) (by positivity)

private theorem newton_one_wait (B : QG.Canonical.Background x) (z : Label) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      let δ := y.1 * (1 + xNorm 6 (energyData c z))
      δ ∈ Set.Ioc 0 B.small ∧ xNorm 6 (energyData c (y.1 • z)) ≤ δ ∧
        |y.2| * δ ≤ B.time := by
  let M := 1 + xNorm 6 (energyData c z)
  have hM : 0 < M := by dsimp only [M]; linarith [xNorm_nonneg 6 (energyData c z)]
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a * M < min B.small B.time := by
    have hlim : Tendsto (fun a : ℝ => a * M) (𝓝[>] 0) (𝓝 0) := by
      have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [zero_mul] using ha.mul_const M
    have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    exact hpos.and
      (hlim.eventually_lt_const (lt_min B.positive.2.1 B.positive.2.2.1))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, |t| < 1 :=
    (continuous_abs.continuousAt (x := (0 : ℝ))).continuousWithinAt.eventually_lt_const
      (by simp)
  filter_upwards [ha.prod_mk ht] with y hy
  obtain ⟨⟨ha, hδ⟩, ht⟩ := hy
  have hδpos : 0 < y.1 * M := mul_pos ha hM
  refine ⟨⟨hδpos, (hδ.trans_le (min_le_left _ _)).le⟩, ?_,
    (mul_le_of_le_one_left hδpos.le ht.le).trans (hδ.trans_le (min_le_right _ _)).le⟩
  rw [energyData_smul, xNorm_smul _ (QG.Canonical.CarrierLabels.smoothLabels c z 6), abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

private theorem regular_one_wait (B : QG.Canonical.Background x) {z : Label} {t δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 B.small) (hsize : xNorm 6 (energyData c z) ≤ δ)
    (ht : |t| * δ ≤ B.time) : QG.Canonical.Regular B [(z,t)] := by
  intro i
  have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  have hre : QG.Canonical.restart B [(z,t)] i = energyData c z := by
    simp [QG.Canonical.restart, QG.Canonical.follow]
  refine ⟨hre ▸ QG.Canonical.CarrierLabels.smoothLabels c z, δ, hδ.1, ?_, ?_, ?_⟩
  · rwa [hre]
  · simpa only [add_zero] using hδ.2
  · simpa [hi] using ht

private theorem one_wait_moves (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) {z : Label} {t : ℝ}
    (hreg : QG.Canonical.Regular B [(z,t)]) (h : Label) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      QG.Canonical.Moves w B L ε [(z,t)] (amplitude c.hbar h) := by
  have hgood : QG.Canonical.GoodFamily B {[(z,t)]} := Or.inr ⟨_, hreg, rfl⟩
  intro ε hε
  exact ((H.2 _ hgood).1 _ (newton_label_probe c h) ε hε).mono
    fun L hL => hL _ (Set.mem_singleton _)

/-- The actual one-kick motion at a fixed strength and wait gives the
terminal characteristic at its unwrapped classical phase. -/
theorem newton_ray_phase_limit (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) (z h : Label) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      NewtonPhaseLimit w y.2 (y.1 • z) h
        (ell c (amplitude c.hbar h) (B.flow (energyData c (y.1 • z)) y.2)) := by
  let M := 1 + xNorm 6 (energyData c z)
  let V := toAmp c (amplitude c.hbar h)
  have hlim : Tendsto (fun a : ℝ => 2 * normAmp V * (B.bound * (a * M))) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul] using ((ha.mul_const M).const_mul B.bound).const_mul (2 * normAmp V)
  have hAny : ∀ᶠ t : ℝ in 𝓝[>] 0, True := Eventually.of_forall fun _ => trivial
  filter_upwards [newton_one_wait B z, (hlim.eventually_lt_const (half_pos Real.pi_pos)).prod_mk hAny]
    with y hy hmargin
  let δ := y.1 * M
  obtain ⟨hδ, hsize, hwin⟩ := hy
  have hev := B.evolution _ δ (QG.Canonical.CarrierLabels.smoothLabels c _) hsize hδ
  have hwait := (le_div_iff₀ hδ.1).mpr hwin
  have hX := (hev.1.2 y.2 (abs_le.mp hwait)).2.1 6
  have hsol := (hev.2.2 y.2 hwait).1
  obtain ⟨hX₀, hxnorm⟩ := lower_X (n := 0) (by decide : 0 ≤ 6) hX
  have hAb (u : Amp) : xWeight 0 u = u := by
    funext k
    simp [xWeight, weightedAmp]
  rw [X, hAb] at hX₀
  rw [xNorm, hAb] at hxnorm
  refine ⟨?_, phaseProbe_tendsto_of_moves w B _ _ _
    (one_wait_moves w B H (regular_one_wait B hδ hsize hwin) h)⟩
  rw [ell, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  calc
    _ ≤ 2 * ‖pairAmp (B.flow (energyData c (y.1 • z)) y.2) V‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    _ ≤ 2 * (normAmp (B.flow (energyData c (y.1 • z)) y.2) * normAmp V) :=
      mul_le_mul_of_nonneg_left (pair_bound hX₀ (newton_label_toAmp c h)) (by norm_num)
    _ ≤ 2 * ((B.bound * δ) * normAmp V) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hxnorm.trans hsol) (Real.sqrt_nonneg _)) (by norm_num)
    _ < _ := by simpa only [δ, mul_left_comm, mul_comm, mul_assoc] using hmargin.1

private theorem zero_wait_mark (z : Label) (t : ℝ) : Mark [(z,t)] [(z,0)] := by
  right
  refine ⟨0, by simp, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp [prefixAt]

/-- The opening charge RMS is an operator graph witness on the displaced
vacuum itself, before any evolution. -/
theorem newton_ray_operator_domain (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) (z : Label) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ᶠ L : ℝ in atTop,
      launch w (y.1 • z) L ∈ x.D.energy.operator.domain := by
  filter_upwards [newton_one_wait B z] with y hy
  obtain ⟨hδ, hsize, ht⟩ := hy
  have hm := one_wait_moves w B H (regular_one_wait B hδ hsize ht) 0 1 zero_lt_one
  filter_upwards [hm] with L hL
  have hg := (hL _ (zero_wait_mark _ _)).2.1.1
  obtain ⟨_, huv, _⟩ := hg
  have hwait (u : x.H.E) : x.wait 0 u = u := by
    rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  have he : run w L [(y.1 • z, 0)] x.o = launch w (y.1 • z) L := by
    simp only [run, List.foldl_cons, List.foldl_nil, LinearIsometryEquiv.trans_apply,
      mul_zero, hwait, launch]
    rfl
  exact he ▸ huv.1

private theorem launch_zero (w : Field x) (L : ℝ) : launch w 0 L = x.o := by
  have hW := (w.physical 0 zero_amplitude).1 0 x.o
  simp only [zero_smul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hW
  have hzero : w.W 0 x.o = x.o := by
    rw [hW, show (fun _ : ℝ => (1 : ℂ)) = 1 from rfl, QG.Recognition.boundedOne]
  have hd : dilate L 0 = 0 := by
    funext k i
    simp [dilate]
  simpa only [launch, amplitude_zero_label, hd, smul_zero] using hzero

/-- The spectral mean divided by the laboratory scale tends to the chart
energy on each fixed ray. The zero ray is the exact vacuum. -/
theorem newton_ray_energy_limit (w : Field x) (H : RelativeEnergy w) (z : Label) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      Tendsto (fun L : ℝ => rawMean x.D.energy (launch w (a • z) L) / L)
        atTop (𝓝 (x.Q.cutoff.chart.energy (a • z))) := by
  by_cases hz : z = 0
  · subst z
    have hmean : rawMean x.D.energy x.o = 0 := by
      rw [show rawMean x.D.energy x.o = (⟪x.o, (0 : x.H.E)⟫_ℂ).re from
        (QG.Spectral.operatorPair x.D.zero).symm, inner_zero_right, Complex.zero_re]
    exact Eventually.of_forall fun a => by
      simpa only [smul_zero, launch_zero, hmean, zero_div, QG.Geometry.energy_zero] using
        (tendsto_const_nhds (f := atTop) (x := (0 : ℝ)))
  · have hs := QG.Geometry.smallData_plane (QG.Geometry.rayLabel z) x.Q.cutoff.chart.radii.1
    filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with a ha hsmall
    have hap : 0 < a := ha
    exact fixed_energy_limit_of_relativeEnergy w H (smul_ne_zero hap.ne' hz) hsmall

private theorem newton_ray_mean_bound (w : Field x) (H : RelativeEnergy w) (z : Label) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
      rawMean x.D.energy (launch w (a • z) L) ≤ B * L * a^2 := by
  let C := x.Q.cutoff.chart
  let F := QG.Geometry.freeEnergy z
  obtain ⟨K, hK⟩ := QG.Geometry.energy_ray_remainder C z
  have hA : ∀ᶠ a : ℝ in 𝓝[>] 0, |a| < 1 :=
    (continuous_abs.continuousAt (x := (0 : ℝ))).continuousWithinAt.eventually_lt_const
      (by simp)
  refine ⟨|F| + |K| + 1, by positivity, ?_⟩
  have hap : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  filter_upwards [newton_ray_energy_limit w H z, hK.filter_mono nhdsWithin_le_nhds, hA, hap]
    with a hlim hrem ha hap
  have hE : C.energy (a • z) ≤ (|F| + |K|) * a^2 := by
    have hpow : |a|^3 ≤ a^2 := by
      rw [pow_succ, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) ha.le
    have hh : C.energy (a • z) - a^2 * F ≤ |K| * a^2 :=
      ((le_abs_self _).trans hrem).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow (abs_nonneg K)))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self F) (sq_nonneg a)]
  have hbound : C.energy (a • z) < (|F| + |K| + 1) * a^2 := by
    linarith [sq_pos_of_pos hap]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually_lt_const hbound] with L hL hraw
  convert (div_le_iff₀ hL).mp hraw.le using 1
  ring

private theorem finite_newton_ray_charge (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) (E : RelativeEnergy w)
    {ι : Type*} [Fintype ι] (z : ι → Label) :
    ∃ K > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ᶠ L : ℝ in atTop,
      ∀ i, let v := launch w (y.1 • z i) L
        v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ K * L * y.1^2 := by
  have hm (i : ι) := newton_ray_mean_bound w E (z i)
  choose K hK hmean using hm
  refine ⟨1 + ∑ i, K i, by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hK i).le)], ?_⟩
  have hAny : ∀ᶠ t : ℝ in 𝓝[>] 0, True := Eventually.of_forall fun _ => trivial
  have houter (i : ι) := ((hmean i).prod_mk hAny).and (newton_ray_operator_domain w B H (z i))
  filter_upwards [Filter.eventually_all.mpr houter] with y hy
  have hinner (i : ι) := ((hy i).1.1).and (hy i).2
  filter_upwards [Filter.eventually_all.mpr hinner, eventually_ge_atTop (0 : ℝ)] with L hL hpos i
  have hi := Finset.single_le_sum (f := K) (fun j _ => (hK j).le) (Finset.mem_univ i)
  refine ⟨(hL i).2, (hL i).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hi]) hpos) (sq_nonneg _))⟩

private def newtonRays (p q f : Test) (i j : Bool) : List Label :=
  [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
    fairSign i • momentumPulse p + fairSign j • momentumPulse q]

/-- All the fixed Newton preparations have the full energy domain and a
common quadratic price at large laboratory scale. -/
theorem newton_charge_of_trajectories (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) (E : RelativeEnergy w)
    (p q f : Test) :
    ∃ K > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ᶠ L : ℝ in atTop,
      ∀ i j, ∀ z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
        fairSign i • momentumPulse p + fairSign j • momentumPulse q],
        let v := launch w (y.1 • z) L
        v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ K * L * y.1^2 := by
  let Z (k : Bool × Bool × Fin 4) : Label := (newtonRays p q f k.1 k.2.1).get k.2.2
  obtain ⟨K, hK, h⟩ := finite_newton_ray_charge w B H E Z
  refine ⟨K, hK, h.mono fun y hy => hy.mono fun L hL i j z hz => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (show z ∈ newtonRays p q f i j from hz)
  exact hL (i,j,k)

/-- Real angle of the exact elapsed-time flow used by the terminal Weyl read. -/
def newtonFlowPhase (B : QG.Canonical.Background x) (t : ℝ) (z h : Label) : ℝ :=
  ell c (amplitude c.hbar h) (B.flow (energyData c z) t)

/-- On the four signed pairs, their references and the tensor trial, the
actual phase limits are the corresponding elapsed-time flow readings. -/
theorem newton_timing_limits_of_trajectories (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S)
    (p q f : Test) (e : TT) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      NewtonTimingLimits w p q f e y.1 y.2 (newtonFlowPhase B y.2) := by
  have hpair (i j : Bool) := newton_ray_phase_limit w B H
    (fairSign i • momentumPulse p + fairSign j • momentumPulse q) (momentumPulse q)
  have href (j : Bool) := newton_ray_phase_limit w B H (fairSign j • momentumPulse q)
    (momentumPulse q)
  have htensor := newton_ray_phase_limit w B H (configPulse f) ((-e,0),0)
  filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i),
    Filter.eventually_all.mpr href, htensor] with y hp hr ht
  refine ⟨fun i j => ?_, ht⟩
  simpa only [newtonFlowPhase, smul_add, mul_smul] using And.intro (hp i j) (hr j)

/-- The classical remainders on the signed scalar average and the signed
tensor phase, before dividing by their vanishing strength and wait factors. -/
def NewtonFlowForceBounds (B : QG.Canonical.Background x) (p q f : Test) (e : TT) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
    let a := y.1
    let t := y.2
    let D := 14 * Real.pi * a^3 * t * linkEnergy q p
    let T := a^2 * t * forcePair f e / 2
    |scalarSignAverage p q a (fun z h => c.hbar * newtonFlowPhase B t z h) + D * c.G| ≤
      D * (K * (a^2 + t^2)) ∧
    |c.hbar * newtonFlowPhase B t (a • configPulse f) ((-e,0),0) - T * c.kappa| ≤
      T * (K * (a^2 + t^2))

/-- Motion installs the phase limits and full energy domains on the same
trials. Relative energy supplies weighing and a common quadratic bill.
The two classical force remainders concern that very same background. -/
theorem newton_calibration_of_trajectories (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) (E : RelativeEnergy w)
    (hforce : ∀ p q f e, calibrationData p q f e → NewtonFlowForceBounds B p q f e) :
    MeasuredG w (measuredNewton c) ∧ QG.Canonical.signedTensor w := by
  refine newton_calibration_of_limits w ?_
    (fun p _ _ _ _ => newton_ray_energy_limit w E (momentumPulse p))
    (fun p q f _ _ => newton_charge_of_trajectories w B H E p q f)
  intro p q f e h
  obtain ⟨K, hK, hF⟩ := hforce p q f e h
  refine ⟨(fun y => newtonFlowPhase B y.2), K, hK, ?_⟩
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  filter_upwards [newton_timing_limits_of_trajectories w B H p q f e, hF, hpos.prod_mk hpos]
    with y hlim hF hy
  let D := 14 * Real.pi * y.1^3 * y.2 * linkEnergy q p
  let T := y.1^2 * y.2 * forcePair f e / 2
  obtain ⟨ha, hwait⟩ := hy
  have hd : 0 < D := by
    dsimp only [D]
    have hlink := (calibration_links_pos h).2
    positivity
  have ht : 0 < T := by
    dsimp only [T]
    have hpair := h.2.2.2.2.2
    positivity
  refine ⟨hlim, ?_, ?_⟩
  · have he : scalarNewtonCenter c p q y.1 y.2 (newtonFlowPhase B y.2) - c.G =
        -(scalarSignAverage p q y.1 (fun z h => c.hbar * newtonFlowPhase B y.2 z h) + D * c.G) / D := by
      change -_ / D - c.G = _
      field_simp [hd.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos hd, div_le_iff₀ hd]
    exact hF.1.trans_eq (mul_comm _ _)
  · have he : tensorNewtonCenter c f e y.1 y.2 (newtonFlowPhase B y.2) - c.kappa =
        (c.hbar * newtonFlowPhase B y.2 (y.1 • configPulse f) ((-e,0),0) - T * c.kappa) / T := by
      have ht' : y.1^2 * y.2 * forcePair f e = 2 * T := by dsimp only [T]; ring
      rw [tensorNewtonCenter, ht']
      field_simp [ht.ne']
    rw [he, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact hF.2.trans_eq (mul_comm _ _)

end QG.Scalar.Laboratory
