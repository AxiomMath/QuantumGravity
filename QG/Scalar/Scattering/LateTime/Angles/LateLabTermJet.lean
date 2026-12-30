import QG.Scalar.Scattering.LateTime.Angles.LateLabChart

/-! Differentiate the incident wave, the physical multiplier and one
kernel slot in the same variables. Small incident legs lie in an open
zero set of the wave, where no derivative of the kernel is needed. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private late_append_floor from QG.Scalar.Scattering.LateTime.Groups.LateIncidentLine

variable {c : Constants} {m l n : ℕ} {δ μ E D e J B G : ℝ}
    {U : Sector (2+m+n)} {K : KernelRS (2+m) (2+l)}
    {p : Shell (2+l) → Shell (2+m)} {z : Shell n × Shell (2+l)}

private def lateLabAppend (c : Constants) (r s n : ℕ) :
    (Shell r × Shell s) × Shell n →L[ℝ] Shell (r+n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => Fin.append (c.hbar⁻¹ • u.1.1) u.2
      map_add' := by
        intro u v
        funext a
        refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [smul_add]
      map_smul' := by
        intro b u
        funext a
        refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [smul_comm c.hbar⁻¹ b] }

private theorem late_lab_zero {a : Spins n} {i : Spins (2+m)} {j : Spins (2+l)}
    {ϑ : Cutoff} {w t : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) (hU : LateWaveJet c U E μ D)
    (hδ : δ ≤ lateLegFloor c μ) (hc : ContinuousAt (fun y : Shell n × Shell (2+l) =>
      p (c.hbar • y.2)) z) (hp : ¬ ∀ b, δ ≤ ‖p (c.hbar • z.2) b‖) :
    lateLabTerm c ϑ w t K a i j U p =ᶠ[𝓝 z] fun _ => 0 := by
  push Not at hp
  obtain ⟨b,hb⟩ := hp
  have hh := ((continuous_apply b).continuousAt.comp hc).norm
  filter_upwards [hh.eventually_lt continuousAt_const hb] with y hy
  have hz : U (Fin.append (c.hbar⁻¹ • p (c.hbar • y.2)) y.1) = 0 := by
    by_contra hn
    exact (not_le.mpr hy) (hδ.trans ((late_append_floor hU hμ hn).2.2.2 b))
  simp only [lateLabTerm,lateSlotInput,hz,Pi.zero_apply,mul_zero]

set_option maxHeartbeats 700000 in
theorem late_lab_term_jet (c : Constants) (ϑ : Cutoff) (m l n : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1 : ℝ),
    ∀ {δ μ E D e J B G : ℝ} {K : KernelRS (2+m) (2+l)} {U : Sector (2+m+n)}
      {p : Shell (2+l) → Shell (2+m)} {z : Shell n × Shell (2+l)},
      δ ∈ Ioc (0 : ℝ) 1 → μ ∈ Ioc (0 : ℝ) 1 → δ ≤ lateLegFloor c μ → e ≤ 1 →
      0 ≤ D → 0 ≤ G → C/δ^b ≤ B → J ≤ B → LateWaveJet c U E μ D →
      LateLabRegion δ e (c.hbar • z.2) → LateLabTrack K δ J G p (c.hbar • z.2) →
      ∀ (w t : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)),
        LateLabJet (lateLabTerm c ϑ w t K a i j U p) z (4*D*B^7*G) := by
  let Q : Shell n × Shell (2+l) →L[ℝ] Shell (2+l) := c.hbar • snd ℝ _ _
  let F := fst ℝ (Shell n) (Shell (2+l))
  let L := lateLabAppend c (2+m) (2+l) n
  obtain ⟨b,C,hC,hw⟩ := late_lab_weight_jet c ϑ m l
  let H := 1 + C + ‖Q‖ + ‖F‖ + ‖L‖
  have hH : 1 ≤ H := by unfold H; linarith [norm_nonneg Q,norm_nonneg F,norm_nonneg L]
  refine ⟨b,H,hH,?_⟩
  intro δ μ E D e J B G K U p z hδ hμ hf he hD hG hB hJ hU hq htrack w t a i j
  have hHB : H ≤ B := (le_div_self (zero_le_one.trans hH)
    (pow_pos hδ.1 b) (pow_le_one₀ hδ.1.le hδ.2)).trans hB
  have hB₁ := hH.trans hHB
  have hB₀ := zero_le_one.trans hB₁
  have hB₂ : B ≤ B*B := le_mul_of_one_le_right hB₀ hB₁
  have hQ := (LateMotion.linear Q z).mono (show ‖Q‖ ≤ B by
    unfold H at hHB; linarith [norm_nonneg F,norm_nonneg L])
  have hF := (LateMotion.linear F z).mono (show ‖F‖ ≤ B*B by
    unfold H at hHB; linarith [norm_nonneg Q,norm_nonneg L])
  have hL : ‖L‖ ≤ B := by unfold H at hHB; linarith [norm_nonneg Q,norm_nonneg F]
  have hp : LateMotion (fun y => (p (Q y),Q y)) z (B*B) :=
    hQ.comp (htrack.2.1.mono hJ)
  by_cases hl : ∀ u, δ ≤ ‖p (Q z) u‖
  · have hw' : LateLabJet (lateLabWeight c ϑ w t m l) (p (Q z),Q z) (C/δ^b) :=
      hw δ hδ _ _ htrack.1 (hq.future hδ.1) (hq.energy.trans he) hq.mass hl hq.leg w t
    have hwB := LateLabJet.comp hp (hw'.mono ((div_le_div_of_nonneg_right
      (show C ≤ H by unfold H; linarith [norm_nonneg Q,norm_nonneg F,norm_nonneg L])
        (pow_nonneg hδ.1.le b)).trans hB)) (hB₁.trans hB₂)
    have hk := LateLabJet.comp hQ (htrack.2.2 hl i j) hB₁
    have hins := (hp.prod hF).comp ((LateMotion.linear L _).mono hL)
    have hu : LateLabJet (fun v => U v (Fin.append i a)) (L ((p (Q z),Q z),F z)) D :=
      ⟨(hU.smooth _).contDiffAt,hU.size _ _,hU.jet _ _⟩
    have hv := LateLabJet.comp hins hu (one_le_mul_of_one_le_of_one_le hB₁ (hB₁.trans hB₂))
    exact ((hwB.mul hk).mul hv).mono (le_of_eq (by ring))
  exact LateLabJet.zero (late_lab_zero hμ hU hf hp.1.continuousAt.fst hl) (by positivity)

end QG.Scalar.Scattering
