import QG.Scalar.Scattering.Collision.Generators.FullHardNonlinear
import QG.Scalar.Scattering.SoftLimits.Packets.HardGenerator
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

/-! The full undated hard expansion above quartic in the original packet coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical

open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

variable {c : Constants} {x : Realized c}

private def trialWaveSupport {r : ℕ} (c : Constants) (T : Set (Shell r))
    (n : ℕ) : Set (Shell n) :=
  if h : n = r then h.symm ▸ (fun k : Shell r => c.hbar • k) ⁻¹' permutedShellSet T else ∅

private theorem trialWaveSupport_at {r : ℕ} (c : Constants) (T : Set (Shell r)) :
    trialWaveSupport c T r = (fun k : Shell r => c.hbar • k) ⁻¹' permutedShellSet T := by
  simp [trialWaveSupport]

private theorem trialWaveSupport_off {r n : ℕ} (c : Constants) (T : Set (Shell r))
    (h : n ≠ r) : trialWaveSupport c T n = ∅ := by simp [trialWaveSupport, h]

private theorem trialWaveSupport_compact {r : ℕ} {T : Set (Shell r)} (hT : IsCompact T) (n : ℕ) :
    IsCompact (trialWaveSupport c T n) := by
  by_cases hn : n = r
  · subst n
    rw [trialWaveSupport_at]
    let e : Shell r ≃ₜ Shell r := Homeomorph.smulOfNeZero c.hbar c.quantum.ne'
    change IsCompact (e ⁻¹' permutedShellSet T)
    rw [← e.image_symm]
    exact (compact_permutedShellSet hT).image e.symm.continuous
  · rw [trialWaveSupport_off c T hn]
    exact isCompact_empty

private theorem inject_waveSupported (p : Packets x) {r : ℕ} {T : Set (Shell r)} {f : Sector r}
    (hf : supported T f) (ho : Ordered (cartesian c f)) :
    CollisionWaveSupported x (trialWaveSupport c T) (p.inject r f) := by
  intro n
  by_cases hn : n = r
  · subst n
    rw [trialWaveSupport_at]
    have hperm (σ : Equiv.Perm (Fin r)) : ∀ᵐ k ∂(volume : Measure (Shell r)),
        c.hbar • (k ∘ σ) ∉ T → f (c.hbar • (k ∘ σ)) = 0 :=
      (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae
        ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r)) c.quantum.ne').ae hf.2)
    filter_upwards [p.same r f ho, ae_all_iff.mpr hperm] with k hk hp hnonzero
    by_contra h
    have hz (σ : Equiv.Perm (Fin r)) : f (c.hbar • (k ∘ σ)) = 0 :=
      hp σ (fun hσ => h (show c.hbar • k ∈ permutedShellSet T from ⟨σ, hσ⟩))
    apply hnonzero
    rw [hk]
    funext i
    simp [symmetrize, cartesian, hz]
  · exact (p.others r f ho n (Ne.symm hn)).mono fun k hk hnonzero => (hnonzero hk).elim

private theorem scaleLogBound {D a : ℝ} (hD : 0 < D) (ha : 0 < a) (b d : ℕ) :
    (a*D)^d * (1 + |Real.log (a*D)|)^b ≤
      D^d * (1+|Real.log D|)^b * (a^d * (1+|Real.log a|)^b) := by
  have hlog : 1+|Real.log (a*D)| ≤ (1+|Real.log D|)*(1+|Real.log a|) := by
    rw [Real.log_mul ha.ne' hD.ne']
    have hh := abs_add_le (Real.log a) (Real.log D)
    nlinarith only [hh, mul_nonneg (abs_nonneg (Real.log D)) (abs_nonneg (Real.log a))]
  calc
    _ ≤ (a*D)^d * ((1+|Real.log D|)*(1+|Real.log a|))^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog b) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

namespace FullCollisionCoreBounds

variable {p : Packets x} {A : CollisionData} (h : FullCollisionCoreBounds p A)
  (hreserve : OrdinaryBandReserve p A)

include hreserve in
/-- Above quartic the actual full undated transition has the normalized tree at
leading order on every fixed separated hard patch and for all supported Hilbert packets. -/
theorem hard_stationary_higher {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 5 ≤ r+s) :
    ∃ b : ℕ, ∀ {U : Set (Shell r)} {V : Set (Shell s)}, Hard U V →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v,
      supported U u → supported V v →
      Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) (p.measure r s) ∧
      ‖⟪p.trial a v, ((show x.H.E from collision h.fullSignedRealization 1 (p.trial a u)) - p.trial a u)⟫_ℂ / Complex.I -
        a^(r+s-2) * bracketTree p u v‖ ≤
          B * (a^(r+s) * (1+|Real.log a|)^b) *
            normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨C, hC, b, hband⟩ := h.exists_fullCollision_hard_nonlinear_price hreserve hr hs
  refine ⟨b, fun {U} {V} hUV => ?_⟩
  have ht : Continuous (fun q : Shell r => (total q).1) := by unfold total nullVec; fun_prop
  obtain ⟨E, hE⟩ := hUV.1.bddAbove_image ht.continuousOn
  let D := max 1 E
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  have hDU (k) (hk : k ∈ U) : (total k).1 ≤ D :=
    (hE (mem_image_of_mem _ hk)).trans (le_max_right _ _)
  have hscale : Tendsto (fun a : ℝ => a*D) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have ht' : Tendsto (fun a : ℝ => a*D) (𝓝[>] 0) (𝓝 ((0 : ℝ)*D)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const).continuousAt
      simpa only [zero_mul] using ht'
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos ha hD
  refine ⟨C*(D^(r+s)*(1+|Real.log D|)^b), by positivity, ?_⟩
  filter_upwards [hscale.eventually hband, generator_trial_hard h.fullSignedRealization_generator
      hr hs hd hUV, self_mem_nhdsWithin] with a haBand haLinear ha u v hu hv
  have ha' : 0 < a := ha
  have hUV' := hard_dilate hUV ha'
  let U' := (fun k : Shell r => a • k) '' U
  let V' := (fun k : Shell s => a • k) '' V
  have hu' := supported_rescale hu ha'
  have hv' := supported_rescale hv ha'
  obtain ⟨hou, hov⟩ := hard_cartesian c hUV hu hv
  obtain ⟨hou', hov'⟩ := hard_cartesian c hUV' hu' hv'
  have hE' (k) (hk : k ∈ U') : (total k).1 ≤ a*D := by
    obtain ⟨l, hl, rfl⟩ := hk
    rw [total_smul a ha'.le]
    exact mul_le_mul_of_nonneg_left (hDU l hl) ha'.le
  have huE : boundedEnergy x (a*D) (p.trial a u) := inject_boundedEnergy p hu' hou' _ hE'
  have huN : finiteCount x r (p.trial a u) := inject_finiteCount p hou'
  let uC : collisionCoreSubmodule x := ⟨p.trial a u, ⟨r, a*D, huE, huN⟩⟩
  have hball := haBand (hard_permutedShellSet hUV') (trialWaveSupport_compact (c := c) hUV'.1)
    (fun _ hn => trialWaveSupport_off c U' hn) (fun _ hn => trialWaveSupport_off c V' hn)
    (fun k hk => by rwa [trialWaveSupport_at] at hk)
    (fun k hk => by rwa [trialWaveSupport_at] at hk)
    uC (p.trial a v) (inject_waveSupported p hu' hou') (inject_waveSupported p hv' hov') huE huN
  obtain ⟨y, hy, hsingle⟩ := haLinear u v hu hv
  have hgraph : Graph h.fullSignedRealization.K.operator (p.trial a u) (h.fullCoreOperator uC) := by
    change Graph h.fullSignedSpectrum.operator (uC : x.H.E) (h.fullCoreOperator uC)
    rw [h.fullSignedSpectrum_operator]
    exact graphMem.mpr (LinearPMap.le_graph_of_le h.fullCoreOperator.le_closure
      (h.fullCoreOperator.mem_graph uC))
  have hsame : y = h.fullCoreOperator uC := Spectral.graphUnique hy hgraph
  rw [hsame, ite_eq_left rfl] at hsingle
  have hcoeff : ⟪p.trial a v, h.fullCoreOperator uC⟫_ℂ =
      a^(r+s-2) * bracketTree p u v := by
    change ⟪p.trial a v, h.fullCoreOperator uC⟫_ℂ =
      (a^(r+s-2) : ℝ) • bracketTree p u v at hsingle
    simpa only [Complex.real_smul, Complex.ofReal_pow] using hsingle
  have hNu : ‖uC‖ ≤ normSector (cartesian c u) :=
    (inject_rescale p a ha' hou).le.trans (inject_norm_le_normSector p hou)
  have hNv : ‖p.trial a v‖ ≤ normSector (cartesian c v) :=
    (inject_rescale p a ha' hov).le.trans (inject_norm_le_normSector p hov)
  refine ⟨(hard_integrable (p.coarea r s hr hs) c hUV hu hv).1, ?_⟩
  rw [← hcoeff]
  calc
    _ ≤ C * ((a*D)^(r+s) * (1+|Real.log (a*D)|)^b) * ‖uC‖ * ‖p.trial a v‖ := hball
    _ ≤ C * (D^(r+s)*(1+|Real.log D|)^b * (a^(r+s)*(1+|Real.log a|)^b)) *
        normSector (cartesian c u) * normSector (cartesian c v) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (scaleLogBound hD ha' b (r+s)) hC)
        hNu (norm_nonneg _) (by positivity)) hNv (norm_nonneg _) (by unfold normSector; positivity)
    _ = _ := by ring

include hreserve in
theorem hardError_higher {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 5 ≤ r+s)
    {f : Factors h.fullSignedRealization} {w : Field h.fullSignedRealization}
    {z : Residues h.fullSignedPackets f w} (m : Ends z) :
    ∃ b : ℕ, ∀ {U : Set (Shell r)} {V : Set (Shell s)}, Hard U V →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v,
      supported U u → supported V v →
      Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v))
        (h.fullSignedPackets.measure r s) ∧
      ∀ i j, hardError m i j u v a none ≤ B * a^(r+s) * (1+|Real.log a|)^(b : ℝ) *
        normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨b, hprice⟩ := h.hard_stationary_higher hreserve hr hs hd
  refine ⟨b, fun {U} {V} hUV => ?_⟩
  obtain ⟨B, hB, hprice'⟩ := hprice hUV
  refine ⟨B, hB, ?_⟩
  filter_upwards [hprice'] with a ha u v hu hv
  obtain ⟨hi, hp⟩ := ha u v hu hv
  refine ⟨hi, fun i j => ?_⟩
  let y : x.H.E := show x.H.E from collision h.fullSignedRealization 1 (p.trial a u)
  change ‖(⟪p.trial a v, y⟫_ℂ - ⟪p.trial a v, p.trial a u⟫_ℂ) / Complex.I -
    (a^(r+s-2) : ℝ) * bracketTree p u v‖ ≤ _
  rw [← inner_sub_right]
  simpa only [Real.rpow_natCast, Complex.ofReal_pow, mul_assoc] using hp


end FullCollisionCoreBounds
end QG.Scalar.Scattering
