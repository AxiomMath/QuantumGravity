import QG.Scalar.Laboratory.NewtonTimeParity
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes

/-! Exact symmetries and joint regularity of the installed tensor Newton reading. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry
open QG.Scalar.Fields
open QG.Scalar.Fields.ScalarParity (reflect)

variable {c : Constants} {x : Realized c}

/-- The signed TT test uses the negative configuration label as its phase probe. -/
def tensorNewtonSignal (B : QG.Canonical.Background x) (f : Test) (e : TT) (a t : ℝ) : ℝ :=
  c.hbar * newtonFlowPhase B t (a • configPulse f) ((-e,0),0)

private theorem label_ray_size (B : QG.Canonical.Background x) (z : Label) :
    ∀ᶠ a : ℝ in 𝓝 0, xNorm 6 (energyData c (a • z)) ≤ B.small := by
  have hz := Canonical.CarrierLabels.smoothLabels c z 6
  have hc : Continuous (fun a : ℝ => |a| * xNorm 6 (energyData c z)) := by fun_prop
  have h := (hc.continuousAt (x := (0 : ℝ))).eventually_lt_const
    (show |(0 : ℝ)| * xNorm 6 (energyData c z) < B.small by simpa using B.positive.2.1)
  filter_upwards [h] with a ha
  simpa only [energyData_smul, xNorm_smul a hz] using ha.le

private theorem reflect_amplitude (z : Label) :
    reflect (amplitude c.hbar z) = amplitude c.hbar (scalarLabel z) := by
  rw [amplitude_scalarLabel]
  funext k i
  rcases i with i | i
  · simp [reflect, signAmp, sc]
  · cases i
    simp [reflect, signAmp, sc]

private theorem reflect_config_energy (f : Test) (a : ℝ) :
    reflect (energyData c (a • configPulse f)) = energyData c ((-a) • configPulse f) := by
  have h : scalarLabel (a • configPulse f) = (-a) • configPulse f := by
    simp [scalarLabel, configPulse, neg_smul]
  unfold energyData toEnergy
  rw [ScalarParity.reflect_weightedAmp, reflect_amplitude, h]

private theorem reflect_tensor_probe (e : TT) :
    reflect (toAmp c (amplitude c.hbar (((-e,0),0) : Label))) =
      toAmp c (amplitude c.hbar ((-e,0),0)) := by
  have h : scalarLabel (((-e,0),0) : Label) = ((-e,0),0) := by simp [scalarLabel]
  unfold toAmp
  rw [ScalarParity.reflect_weightedAmp, reflect_amplitude, h]

private theorem ell_reflect_tensor (e : TT) (y : Amp) :
    ell c (amplitude c.hbar ((-e,0),0)) (reflect y) = ell c (amplitude c.hbar ((-e,0),0)) y := by
  unfold ell
  rw [← ScalarParity.pairAmp_reflect y (toAmp c (amplitude c.hbar ((-e,0),0))),
    reflect_tensor_probe]

/-- Scalar reflection makes the exact TT signal even in the loading amplitude
for the whole common interval of signed waits. -/
theorem tensorNewtonSignal_even_amplitude (B : QG.Canonical.Background x) (f : Test) (e : TT) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ t, |t| ≤ B.time / B.small →
      tensorNewtonSignal B f e (-a) t = tensorNewtonSignal B f e a t := by
  filter_upwards [label_ray_size B (configPulse f)] with a ha t ht
  have hf := ScalarParity.flow_reflect B (Canonical.CarrierLabels.smoothLabels c (a • configPulse f))
    ⟨B.positive.2.1, le_rfl⟩ ha ht
  rw [reflect_config_energy] at hf
  have hphase : newtonFlowPhase B t ((-a) • configPulse f) ((-e,0),0) =
      newtonFlowPhase B t (a • configPulse f) ((-e,0),0) := by
    unfold newtonFlowPhase ell
    rw [realFrame_pair_congr hf EventuallyEq.rfl]
    exact ell_reflect_tensor e _
  exact congrArg (c.hbar * ·) hphase

private theorem mate_weighted (y : Amp) (w : Space3 → ℝ) (hw : ∀ k, w (-k) = w k) :
    realMate (weightedAmp y w) = weightedAmp (realMate y) w := by
  funext k i
  simp [realMate, weightedAmp, hw, Complex.real_smul]

private theorem mate_config_energy (f : Test) (a : ℝ) :
    realMate (energyData c (a • configPulse f)) = energyData c (a • configPulse f) := by
  have h : reverseLabel (a • configPulse f) = a • configPulse f := by
    simp [reverseLabel, configPulse]
  unfold energyData toEnergy
  rw [mate_weighted _ _ (fun k => by simp), ← amplitude_reverseLabel, h]

private theorem mate_tensor_probe (e : TT) :
    realMate (toAmp c (amplitude c.hbar (((-e,0),0) : Label))) =
      toAmp c (amplitude c.hbar ((-e,0),0)) := by
  have h : reverseLabel (((-e,0),0) : Label) = ((-e,0),0) := by simp [reverseLabel]
  unfold toAmp
  rw [mate_weighted _ _ (fun k => by simp), ← amplitude_reverseLabel, h]

private theorem ell_mate_tensor (e : TT) (y : Amp) :
    ell c (amplitude c.hbar ((-e,0),0)) (realMate y) = -ell c (amplitude c.hbar ((-e,0),0)) y := by
  have h := mate_pair y (toAmp c (amplitude c.hbar (((-e,0),0) : Label)))
  rw [mate_tensor_probe] at h
  unfold ell
  rw [h, Complex.conj_im, mul_neg]

/-- Momentum reversal fixes both configuration labels and reverses the
tensor phase on the same signed waits. -/
theorem tensorNewtonSignal_time_odd_of_reversal (B : QG.Canonical.Background x)
    (hrev : NewtonFlowMomentumReversal B) (f : Test) (e : TT) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      (fun t => tensorNewtonSignal B f e a (-t)) =ᶠ[𝓝 0] (fun t => -tensorNewtonSignal B f e a t) := by
  filter_upwards [(label_ray_size B (configPulse f)).filter_mono nhdsWithin_le_nhds] with a ha
  let T := B.time / B.small
  have hT : 0 < T := div_pos B.positive.2.2.1 B.positive.2.1
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hT] with t ht
  have ht' : |t| < T := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have h := hrev (energyData c (a • configPulse f)) B.small (-t)
    (Canonical.CarrierLabels.smoothLabels c (a • configPulse f)) ha
    ⟨B.positive.2.1, le_rfl⟩ (by simpa only [abs_neg] using ht'.le)
  rw [mate_config_energy, neg_neg] at h
  have hp : newtonFlowPhase B (-t) (a • configPulse f) ((-e,0),0) =
      -newtonFlowPhase B t (a • configPulse f) ((-e,0),0) := by
    unfold newtonFlowPhase ell
    rw [realFrame_pair_congr h EventuallyEq.rfl]
    exact ell_mate_tensor e _
  simpa only [tensorNewtonSignal, mul_neg] using congrArg (c.hbar * ·) hp

private theorem vacuum_flow_ae (B : QG.Canonical.Background x) (t : ℝ) :
    B.flow 0 t =ᵐ[volume] (0 : Amp) := by
  let N := xNorm 6 (B.flow 0 t)
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc 0 B.small ∧ |t| ≤ B.time / δ := by
    have hsmall : ∀ᶠ δ : ℝ in 𝓝 0, δ < B.small := gt_mem_nhds B.positive.2.1
    have ht : ∀ᶠ δ : ℝ in 𝓝 0, |t| * δ < B.time := by
      have hc : Continuous (fun δ : ℝ => |t| * δ) := continuous_const.mul continuous_id
      exact (hc.continuousAt (x := (0 : ℝ))).eventually_lt_const
        (by simpa only [mul_zero] using B.positive.2.2.1)
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    filter_upwards [hp, hsmall.filter_mono nhdsWithin_le_nhds, ht.filter_mono nhdsWithin_le_nhds]
      with δ hd hds hdt
    exact ⟨⟨hd,hds.le⟩, (le_div_iff₀ hd).mpr hdt.le⟩
  have hX : X 6 (B.flow 0 t) := by
    obtain ⟨δ, hd, ht⟩ := hs.exists
    have hdata : xNorm 6 (0 : Amp) ≤ δ := by simpa only [xNorm_zero] using hd.1.le
    exact ((B.evolution 0 δ x_zero hdata hd).1.2 t (abs_le.mp ht)).2.1 6
  have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, N ≤ B.bound * δ := by
    filter_upwards [hs] with δ hδ
    have hdata : xNorm 6 (0 : Amp) ≤ δ := by simpa only [xNorm_zero] using hδ.1.1.le
    exact ((B.evolution 0 δ x_zero hdata hδ.1).2.2 t hδ.2).1
  have hlim : Tendsto (fun δ : ℝ => B.bound * δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => B.bound * δ) := continuous_const.mul continuous_id
    simpa only [mul_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hn : N = 0 := le_antisymm (ge_of_tendsto hlim hb) (Real.sqrt_nonneg _)
  have hz := norm_eq_zero_ae hX hn
  filter_upwards [hz] with k hk
  change bracket k ^ 6 • B.flow 0 t k = 0 at hk
  have hw : bracket k ^ 6 ≠ 0 := by unfold bracket; positivity
  exact (smul_eq_zero.mp hk).resolve_left hw

/-- The tensor signal vanishes on the vacuum trajectory at every signed wait. -/
theorem tensorNewtonSignal_zero_amplitude (B : QG.Canonical.Background x) (f : Test) (e : TT) (t : ℝ) :
    tensorNewtonSignal B f e 0 t = 0 := by
  simp only [tensorNewtonSignal, newtonFlowPhase, zero_smul, energyData_zero, ell]
  rw [realFrame_pair_congr (vacuum_flow_ae B t) EventuallyEq.rfl]
  simp [pairAmp]

private def newtonLoadLine (c : Constants) (z : Label) (a : Fin 1 → ℝ) : Amp :=
  0 + ∑ i : Fin 1, a i • energyData c z

private theorem newtonLoadLine_eq (z : Label) (a : Fin 1 → ℝ) :
    newtonLoadLine c z a = a 0 • energyData c z := by
  simp [newtonLoadLine]

/-- The canonical buffer gives joint smoothness of a fixed load/probe
pair in amplitude and signed elapsed time. -/
theorem newtonFlow_phase_joint_smooth (B : QG.Canonical.Background x) (z h : Label) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => c.hbar * newtonFlowPhase B y.2 (y.1 • z) h) 0 := by
  have hs : Canonical.TangentBuffer.SmoothFamily (newtonLoadLine c z) univ :=
    smoothFamily_plane (fun m => x_zero m) (fun _ : Fin 1 => Canonical.CarrierLabels.smoothLabels c z)
  have hz : xNorm 6 (newtonLoadLine c z 0) ≤ B.small := by
    simp [newtonLoadLine_eq, B.positive.2.1.le]
  obtain ⟨N⟩ := B.buffer.near 1 (newtonLoadLine c z) univ 0 B.small isOpen_univ (mem_univ _)
    hs hz ⟨B.positive.2.1, le_rfl⟩
  let P (y : (Fin 1 → ℝ) × ℝ) := c.hbar * ell c (amplitude c.hbar h) (B.flow (newtonLoadLine c z y.1) y.2)
  have hP : ContDiffOn ℝ ∞ P (N.domain ×ˢ Ioo (-N.horizon) N.horizon) := by
    apply (contDiffOn_const.mul ((ellPhase c h).contDiff.comp_contDiffOn (N.planes 0))).congr
    intro y hy
    have hX := ((N.equation y.1 hy.1).2.2.1.2 y.2 (Ioo_subset_Icc_self hy.2)).2.1 0
    exact congrArg (c.hbar * ·) (ellPhase_coordinates c h hX).symm
  have hT : 0 < N.horizon := (div_pos B.positive.2.2.1 B.positive.2.1).trans N.timeBuffer
  have hN : N.domain ×ˢ Ioo (-N.horizon) N.horizon ∈ 𝓝 (0 : (Fin 1 → ℝ) × ℝ) :=
    (N.openDomain.prod isOpen_Ioo).mem_nhds ⟨N.centre, neg_lt_zero.mpr hT, hT⟩
  let L : (ℝ × ℝ) →L[ℝ] (Fin 1 → ℝ) × ℝ :=
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hPa : ContDiffAt ℝ ∞ P (L 0) := by rw [map_zero]; exact hP.contDiffAt hN
  have hc := hPa.comp 0 L.contDiff.contDiffAt
  have hL (y : ℝ × ℝ) : L y = ((fun _ => y.1),y.2) := rfl
  simpa only [Function.comp_def, hL, Prod.fst, Prod.snd, P, newtonLoadLine_eq, newtonFlowPhase,
    energyData_smul] using hc

end QG.Scalar.Laboratory
