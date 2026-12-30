import QG.Scalar.Scattering.LateTime.Angles.LateLabTermJet
import QG.Scalar.Scattering.LateTime.Angles.LateLocalIntegral

/-! The row is differentiated over a fixed measure near each point
of its support, using the margin on both the mass and the lab legs.
A different moving frame may be used at each point. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {m l n : ℕ} {δ μ E D e J B : ℝ}
    {U : Sector (2+m+n)} {K : KernelRS (2+m) (2+l)}
    {z : Shell n × Shell (2+l)}

private theorem late_lab_near (hδ : 0 < δ) (hE : E < e)
    (h : ∃ᶠ y in 𝓝 z, LateLabRegion (2*δ) E (c.hbar • y.2)) :
    ∀ᶠ y in 𝓝 z, LateLabRegion δ e (c.hbar • y.2) := by
  let Q := fun y : Shell n × Shell (2+l) => c.hbar • y.2
  have ht : ContinuousAt (fun y => total (Q y)) z := by unfold total nullVec Q; fun_prop
  have hm : ContinuousAt (fun y => invariantMass (total (Q y))) z :=
    (show Continuous invariantMass by unfold invariantMass minkowski; fun_prop).continuousAt.comp ht
  have h₁ := le_of_tendsto_of_frequently ht.fst.tendsto (h.mono fun _ hy => hy.energy)
  have h₂ := ge_of_tendsto_of_frequently hm.tendsto (h.mono fun _ hy => hy.mass)
  have h₃ (a : Fin (2+l)) : ∀ᶠ y in 𝓝 z, δ < ‖Q y a‖ := by
    have hc : ContinuousAt (fun y => ‖Q y a‖) z := by unfold Q; fun_prop
    have hf := ge_of_tendsto_of_frequently hc.tendsto (h.mono fun _ hy => hy.leg a)
    exact continuousAt_const.eventually_lt hc (by linarith only [hf,hδ])
  filter_upwards [ht.fst.eventually_lt continuousAt_const (h₁.trans_lt hE),
    continuousAt_const.eventually_lt hm (show δ < _ by linarith only [h₂,hδ]),
    eventually_all.mpr h₃] with y hy hmass hleg
  exact ⟨hy.le,hmass.le,fun a => (hleg a).le⟩

set_option maxHeartbeats 800000 in
theorem late_lab_integral_jet (c : Constants) (ϑ : Cutoff) (m l n : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1 : ℝ),
    ∀ {δ μ E D e J B : ℝ} {K : KernelRS (2+m) (2+l)} {U : Sector (2+m+n)},
      δ ∈ Ioc (0 : ℝ) 1 → μ ∈ Ioc (0 : ℝ) 1 → δ ≤ lateLegFloor c μ → E < e → e ≤ 1 →
      0 ≤ D → C/δ^b ≤ B → J ≤ B → LateWaveJet c U E μ D → LateLabChart K δ e J →
      ∀ (w t : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)),
        Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j) →
        let f := lateConservingRow c ϑ w t K a i j U
        (∀ y, f y ≠ 0 → LateLabRegion (2*δ) E (c.hbar • y.2)) →
        ∀ y, LateLabJet f y (4*D*B^8) := by
  obtain ⟨b,C,hC,hterm⟩ := late_lab_term_jet c ϑ m l n
  refine ⟨b,C,hC,?_⟩
  intro δ μ E D e J B K U hδ hμ hf hE he hD hB hJ hU hchart w t a i j hK f hs y
  have hB₀ : 0 ≤ B := le_trans (by positivity [zero_le_one.trans hC,hδ.1]) hB
  by_cases hn : ∃ᶠ z in 𝓝 y, f z ≠ 0
  case neg =>
    exact LateLabJet.zero ((not_frequently.mp hn).mono fun _ h => not_ne_iff.mp h) (by positivity)
  have hnear := late_lab_near hδ.1 hE (hn.mono hs)
  obtain ⟨V,hV,p,hp,hmeas,g,hg,hgj,hg'⟩ := hchart _ hnear.self_of_nhds
  let W := {z : Shell n × Shell (2+l) | c.hbar • z.2 ∈ V ∧ LateLabRegion δ e (c.hbar • z.2)}
  have hW : W ∈ 𝓝 y :=
    ((show ContinuousAt (fun z : Shell n × Shell (2+l) => c.hbar • z.2) y by fun_prop).tendsto.eventually
      (eventually_mem_set.mpr hV)).and hnear
  let F := fun z u => lateLabTerm c ϑ w t K a i j U (p u) z
  let ν := occupationRestMeasure m
  have hrep : f =ᶠ[𝓝 y] fun z => ∫ u, F z u ∂ν := by
    filter_upwards [hW] with z hz
    exact late_lab_integral ϑ w t a i j hU hK (hp _) (hmeas _ hz.1 hz.2)
  let A := 4*D*B^7
  have hA : 0 ≤ A := by unfold A; positivity
  have hh : ∀ᵐ u ∂ν, ∀ z ∈ W, LateLabJet (fun r => F r u) z (A*g u) := by
    filter_upwards [hg'] with u hu z hz
    exact hterm hδ hμ hf he hD hu.1 hB hJ hU hz.2 (hu.2 _ hz.1 hz.2) w t a i j
  have hF (z) : AEStronglyMeasurable (F z) ν :=
    (measurable_lateLabTerm ϑ w t a i j hU hK hp z).aestronglyMeasurable
  have hj : LateLabJet (fun z => ∫ u, F z u ∂ν) y (∫ u, A*g u ∂ν) :=
    late_local_integral hW (hg.const_mul A) hF hh
  apply (hj.congr hrep).mono
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hgj.trans hJ) hA).trans_eq (by unfold A; ring)

end QG.Scalar.Scattering
