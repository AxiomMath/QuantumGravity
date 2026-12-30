import QG.Scalar.Scattering.LateTime.Angles.LateAngularLocal
import QG.Scalar.Scattering.LateTime.Angles.LateAngularSupport
import QG.Scalar.Scattering.LateTime.Angles.LateLabIntegralJet

/-! A single angular row on a labelled input, including a matched
output with small relative frequency variation. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private late_lab_near from QG.Scalar.Scattering.LateTime.Angles.LateLabIntegralJet

set_option maxHeartbeats 1250000 in
theorem late_angular_profile (c : Constants) (m l n : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1:ℝ),
    ∀ {δ ε E e D L α B J κ t : ℝ} {K : KernelRS (2+m) (2+l)}
      {π : SignedPhasePartition (2+m+n)} {σ : SignedPhasePartition (2+l+n)}
      {f : Shell n × Shell (2+m) → ℂ},
      δ ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 → ε ≤ c.hbar → δ ≤ ε^3 →
      κ ∈ Ioc (0:ℝ) 1 → 2*δ ≤ κ*(ε^3)^8 → E < e → e ≤ 1 → E ≤ c.hbar →
      0 ≤ D → 0 ≤ L → 0 ≤ α → C/δ^b ≤ B → J ≤ B →
      FieldMany π → FieldMany σ → LateGroupProfile c E D L f →
      (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
      LateLabFloor κ K → LateAngularChart c K π σ ε α δ e J →
      ∀ (i : Spins (2+m)) (j : Spins (2+l)),
        Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j) →
        ∃ g, LateGroupProfile c E (4*D*B^5) (16*(D+L+|t| *α*D)*B^9) g ∧
          lateAngularRow c K i j (lateGroupTerm c π t f) = lateGroupTerm c σ t g := by
  obtain ⟨b,C,hC,hterm⟩ := late_angular_term c m l n
  let ν := occupationRestMeasure m
  let V := ν.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨b,C+V,le_add_of_le_of_nonneg hC hV,?_⟩
  intro δ ε E e D L α B J κ t K π σ f hδ hε hh hd hκ hd' hEe he hE hD hL hα hB
    hJ hπ hσ hf hr hK hc i j hmeas
  have hCV : C+V ≤ B := (le_div_self (by positivity [zero_le_one.trans hC])
    (pow_pos hδ.1 _) (pow_le_one₀ hδ.1.le hδ.2)).trans hB
  have hVB : V ≤ B := (le_add_of_nonneg_left (zero_le_one.trans hC)).trans hCV
  have hB₀ := hV.trans hVB
  have hCB := (div_le_div_of_nonneg_right (le_add_of_nonneg_right hV)
    (pow_nonneg hδ.1.le b)).trans hB
  let U := lateGroupTerm c π t f
  let a (z : Shell n × Shell (2+l)) := signedPhaseFactor c σ t (lateGroupLabel z)
  let g (z : Shell n × Shell (2+l)) := lateAngularRow c K i j U z / a z
  let d := 2*B^4*D
  let r := 2*(2*B^4)^2*(D+L+|t| *α*D)
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have ha (z) : a z ≠ 0 := norm_ne_zero_iff.mp ((signedPhaseFactor_norm _ _ _ _).trans_ne one_ne_zero)
  have hs (z) (hz : g z ≠ 0) : ‖z‖ ≤ 1 ∧ (freeTotal c.hbar (lateGroupLabel z)).1 ≤ E ∧
      LateLabRegion (2*δ) E (c.hbar • z.2) := by
    have hn : lateAngularRow c K i j U z ≠ 0 := fun h => hz (by simp only [g,h,zero_div])
    obtain ⟨h₁,h₂,h₃⟩ := late_angular_support hK hκ hε hh (hEe.le.trans he) hE hf hr hn
    exact ⟨h₁,h₂,⟨h₃.energy,hd'.trans h₃.mass,fun b => hd'.trans (h₃.leg b)⟩⟩
  have hloc (x) : ‖g x‖ ≤ d*(2*B) ∧ ∀ᶠ y in 𝓝 x, ‖g x-g y‖ ≤ r*(2*B)*‖x-y‖ := by
    by_cases hn : ∃ᶠ z in 𝓝 x, g z ≠ 0
    case neg =>
      have hz : ∀ᶠ z in 𝓝 x, g z = 0 := (not_frequently.mp hn).mono fun _ h => not_ne_iff.mp h
      rw [hz.self_of_nhds,norm_zero]
      refine ⟨by positivity,?_⟩
      filter_upwards [hz] with y hy
      rw [hy,sub_zero,norm_zero]
      positivity
    have hnear := late_lab_near hδ.1 hEe (hn.mono fun z hz => (hs z hz).2.2)
    obtain ⟨W,hW,p,hp,hμ,A,hA,hAJ,htr⟩ := hc _ hnear.self_of_nhds
    let Y := {y : Shell n × Shell (2+l) | c.hbar • y.2 ∈ W ∧ LateLabRegion δ e (c.hbar • y.2)}
    have hY : Y ∈ 𝓝 x :=
      ((show ContinuousAt (fun z : Shell n × Shell (2+l) => c.hbar • z.2) x by fun_prop).tendsto.eventually
        (eventually_mem_set.mpr hW)).and hnear
    let F := fun y u => lateAngularSample c K i j t π σ f (p u) y
    have hfm := hf.measurable hL π t
    have hrep : g =ᶠ[𝓝 x] fun y => ∫ u, F y u ∂ν := by
      filter_upwards [hY] with y hy
      change lateAngularRow c K i j U y / a y = _
      rw [late_angular_sample_integral (p:=p) hπ hσ hmeas hfm (hp _) (hμ _ hy.1 hy.2)]
      exact mul_div_cancel_left₀ _ (ha y)
    have hF (y) : AEStronglyMeasurable (F y) ν :=
      (measurable_lateAngularSample hπ hσ hmeas hfm hp y).aestronglyMeasurable
    let G := fun u => A u + 1
    have hG : Integrable G ν := hA.add (integrable_const _)
    have hGB : (∫ u, G u ∂ν) ≤ 2*B := by
      change (∫ u, A u + 1 ∂occupationRestMeasure m) ≤ _
      rw [integral_add hA (integrable_const (1:ℝ)),
        integral_const,smul_eq_mul,mul_one,two_mul]
      exact add_le_add (hAJ.trans hJ) hVB
    have hval : ∀ᵐ u ∂ν, ∀ y ∈ interior Y, ‖F y u‖ ≤ d*G u ∧
        ∀ᶠ z in 𝓝 y, ‖F y u-F z u‖ ≤ r*G u*‖y-z‖ := by
      filter_upwards [htr] with u hu y hy
      have h := interior_subset hy
      obtain ⟨htrack,hmatch⟩ := hu.2 _ h.1 h.2
      refine hterm hδ hε hh hd he hD hL hα hu.1 hCB hJ hf hr h.2 htrack hmatch ?_ i j
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
      exact (hu.2 _ hz.1 hz.2).1.1
    obtain ⟨hsize,hlip⟩ := late_angular_local_integral (interior_mem_nhds.mpr hY) hG hF hval
    rw [hrep.eq_of_nhds]
    refine ⟨hsize.trans (mul_le_mul_of_nonneg_left hGB hd₀),?_⟩
    filter_upwards [hrep,hlip] with y hy hxy
    rw [hy]
    exact hxy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGB hr₀) (norm_nonneg _))
  refine ⟨g,⟨?_,fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩,?_⟩,?_⟩
  · exact fun x => (hloc x).1.trans_eq (by unfold d; ring)
  · intro x y
    have h := late_angular_local (f:=g) convex_univ (fun z _ => (hloc z).2)
      x (mem_univ _) y (mem_univ _)
    exact h.trans_eq (by unfold r; ring)
  funext z
  exact (mul_div_cancel₀ _ (ha z)).symm

end QG.Scalar.Scattering
