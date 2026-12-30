import QG.Scalar.Fields.Returns.Laws.ReturnTaylor
import QG.Scalar.Fields.Returns.Laws.ScaledHistoryInfrared
import QG.Canonical.Returns

/-! The canonical return wave from the weighted Taylor and ordinary-coordinate limits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem amplitude_ae {u v : Amp} (hu : Amplitude u) (h : u =ᵐ[volume] v) : Amplitude v := by
  refine ⟨fun i => (hu.1 i).ae_eq (h.fun_comp fun z => z i), ?_⟩
  filter_upwards [hu.2, h] with k hk he using he ▸ hk

private theorem weighted_ae {u v : Amp} (h : u =ᵐ[volume] v) (m : ℕ) :
    xWeight m u =ᵐ[volume] xWeight m v := by
  filter_upwards [h] with k hk
  simp only [xWeight, weightedAmp, hk]

private theorem X_ae {u v : Amp} {m : ℕ} (hu : X m u) (h : u =ᵐ[volume] v) : X m v :=
  amplitude_ae hu (weighted_ae h m)

private theorem normAmp_ae {u v : Amp} (h : u =ᵐ[volume] v) : normAmp u = normAmp v := by
  rw [normAmp, normAmp, realFrame_pair_congr h h]

private theorem weight_zero (v : Amp) : xWeight 0 v = v := by
  funext k
  simp [xWeight, weightedAmp]

private theorem X_zero_iff (v : Amp) : X 0 v ↔ Amplitude v := by rw [X, weight_zero]

private theorem toEnergy_toAmp (c : Constants) (v : Amp) : toEnergy c (toAmp c v) =ᵐ[volume] v := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hv : 0 < Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
  exact smul_inv_smul₀ hv.ne' (v k)

/-- Once the first endpoint variation vanishes, the actual canonical
history admits its return wave with both cubic error terms. -/
theorem returnWave_of_first_vanishes {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (d : History)
    (hfirst : deriv (fun b : ℝ => coordinates 0 (Canonical.follow e (scaled b d))) 0 = 0) :
    ∃ r, Canonical.ReturnWave e d r := by
  obtain ⟨rE, hrE, hcoord, hweighted⟩ := scaled_history_return_taylor e d hfirst
  obtain ⟨rU, hrU, _, hy, hy₀⟩ := scaled_history_smooth e d
  obtain ⟨U, hU, hU₀, hordinary, hP⟩ := scaled_history_ordinary_smooth e d
  let y (b : ℝ) := Canonical.follow e (scaled b d)
  let F (b : ℝ) := coordinates 0 (y b)
  let P (b : ℝ) := coordinates 0 (toAmp c (y b))
  let V := U ∩ Metric.ball (0 : ℝ) rU
  have hV : V ∈ 𝓝 (0 : ℝ) := inter_mem (hU.mem_nhds hU₀) (Metric.ball_mem_nhds _ hrU)
  have hV₀ : 0 ∈ V := mem_of_mem_nhds hV
  have hcompat : (fun b => ordinaryEnergyBridge c (P b)) =ᶠ[𝓝 0]
      fun b => regularEnergyBridge c (F b) :=
    (eventually_mem_set.mpr hV).mono fun b hb =>
      ordinaryEnergyBridge_eq ((X_zero_iff _).mp (hy.1 b hb.2 0)) (hordinary b hb.1)
  have hF₀ : F 0 = 0 :=
    (Canonical.SmallBranch.coordinates_congr (hy.1 0 hV₀.2 0) (x_zero 0) hy₀).trans (coordinates_zero 0)
  have hP₀ : P 0 = 0 := by
    apply ordinaryEnergyBridge_injective c
    rw [map_zero]
    have h := hcompat.self_of_nhds
    simpa only [hF₀, map_zero] using h
  have hPc : ContDiffAt ℝ 3 P 0 := ((hP 0 hU₀).contDiffAt (hU.mem_nhds hU₀)).of_le (by simp)
  have hFc : ContDiffAt ℝ 3 F 0 :=
    ((hy.2 0 0 hV₀.2).contDiffAt (Metric.ball_mem_nhds _ hrU)).of_le (by simp)
  have hP₁ : deriv P 0 = 0 := by
    apply ordinaryEnergyBridge_injective c
    rw [map_zero]
    have hp := (ordinaryEnergyBridge c).hasFDerivAt.comp_hasDerivAt 0
      ((hPc.differentiableAt (by norm_num)).hasDerivAt)
    have hf := (regularEnergyBridge c).hasFDerivAt.comp_hasDerivAt 0
      ((hFc.differentiableAt (by norm_num)).hasDerivAt)
    rw [← hp.deriv]
    refine hcompat.deriv_eq.trans (hf.deriv.trans ?_)
    change regularEnergyBridge c (deriv F 0) = 0
    rw [show deriv F 0 = 0 from hfirst, map_zero]
  let R := (2 : ℝ)⁻¹ • iteratedDeriv 2 P 0
  obtain ⟨B, hB, hremP⟩ := taylor_quadratic hPc hP₀ hP₁
  obtain ⟨_, _, hremF⟩ := taylor_quadratic hFc hF₀ hfirst
  have hQp := quadratic_tendsto (p := R) hremP
  have hQf := quadratic_tendsto (p := coordinates 0 rE) (by simpa only [hcoord 0] using hremF)
  have hmatch : ordinaryEnergyBridge c R = regularEnergyBridge c (coordinates 0 rE) := by
    apply tendsto_nhds_unique _ ((regularEnergyBridge c).continuous.continuousAt.tendsto.comp hQf)
    refine ((ordinaryEnergyBridge c).continuous.continuousAt.tendsto.comp hQp).congr' ?_
    filter_upwards [hcompat.filter_mono nhdsWithin_le_nhds] with b hb
    change ordinaryEnergyBridge c ((b ^ 2)⁻¹ • P b) = regularEnergyBridge c ((b ^ 2)⁻¹ • F b)
    rw [map_smul, map_smul, hb]
  let r := toAmp c rE
  obtain ⟨hr, hrC⟩ := ordinaryEnergyBridge_realize ((X_zero_iff _).mp (hrE 0)) hmatch
  have hrr : toEnergy c r =ᵐ[volume] rE := toEnergy_toAmp c rE
  refine ⟨r, hr, fun m => X_ae (hrE m) hrr.symm, fun m => ?_⟩
  obtain ⟨D, _, hD⟩ := hweighted m
  let N := Real.sqrt (Fintype.card Component)
  refine ⟨N * B + D, ?_⟩
  filter_upwards [(eventually_mem_set.mpr hV).filter_mono nhdsWithin_le_nhds,
    hD.filter_mono nhdsWithin_le_nhds, hremP.filter_mono nhdsWithin_le_nhds] with b hb hd hp
  let u : Amp := y b - b ^ 2 • toEnergy c r
  let uE : Amp := y b - b ^ 2 • rE
  have hu : u =ᵐ[volume] uE := EventuallyEq.rfl.sub (hrr.const_smul (b ^ 2))
  have hxp := (X_zero_iff _).mpr (hordinary b hb.1)
  have hxr := (X_zero_iff _).mpr hr
  let v := toAmp c (y b) - b ^ 2 • r
  have hv := x_sub hxp (x_smul (b ^ 2) hxr)
  have huv : toAmp c u =ᵐ[volume] v := by
    filter_upwards [hu] with k hk
    change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • u k =
      (Real.sqrt (c.hbar * ‖k‖))⁻¹ • y b k - b ^ 2 • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • rE k)
    rw [hk]
    change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • (y b k - b ^ 2 • rE k) = _
    rw [smul_sub, smul_comm ((Real.sqrt (c.hbar * ‖k‖))⁻¹) (b ^ 2)]
  have hnorm : normAmp v ≤ N * B * |b| ^ 3 := by
    have h := xNorm_le_coordinates hv
    rw [xNorm, weight_zero, coordinates_sub hxp (x_smul _ hxr), coordinates_smul _ hxr, hrC] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq (by ring))
  refine ⟨hd.1, amplitude_ae ((X_zero_iff _).mp hv) huv.symm, X_ae hd.2.1 hu.symm, ?_⟩
  change normAmp (toAmp c u) + xNorm m u ≤ _
  rw [normAmp_ae huv, xNorm, normAmp_ae (weighted_ae hu m)]
  exact (add_le_add hnorm hd.2.2).trans_eq (by ring)

end QG.Scalar.Fields
