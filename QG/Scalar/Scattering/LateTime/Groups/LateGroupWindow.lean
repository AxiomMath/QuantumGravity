import QG.Scalar.Scattering.LateTime.Groups.LateGroupFar
import QG.Scalar.Scattering.LateTime.Groups.LateGroupHole
import QG.Scalar.Scattering.LateTime.Groups.LateGroupTaylor

/-! The same two principal-value arms are kept at every output point.
The outer radius is one on a constant group, and is otherwise chosen
by the largest allowed log-mass change α, independently of the date. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def lateGroupWindow {m n : ℕ} (π : SignedPhasePartition (m+n)) (w α : ℝ) :=
  if ∃ a ∈ π, lateGroupActive m n ⊆ a.1 then (1:ℝ) else min 1 (α/w)

theorem late_group_window_bounds {m n : ℕ} (π : SignedPhasePartition (m+n))
    {w α : ℝ} (hw : WidthValid (some w)) (hα : α ∈ Ioc (0:ℝ) 1) :
    let ρ := lateGroupWindow (m:=m) (n:=n) π w α
    ρ ∈ Icc α 1 ∧ (ρ < 1 → w*ρ = α) ∧
      ((∀ a ∈ π, ¬ lateGroupActive m n ⊆ a.1) → w*ρ ≤ α) := by
  dsimp only [lateGroupWindow]
  split
  · rename_i h
    obtain ⟨a,ha,hI⟩ := h
    exact ⟨⟨hα.2,le_rfl⟩,fun h => (lt_irrefl _ h).elim, fun h => (h a ha hI).elim⟩
  have hle : α ≤ α/w := (le_div_iff₀ hw.1).mpr (mul_le_of_le_one_right hα.1.le hw.2)
  refine ⟨⟨le_min hα.2 hle,min_le_left _ _⟩,?_,fun _ =>
    (le_div_iff₀' hw.1).mp (min_le_right _ _)⟩
  intro h
  have hlt : α/w < 1 := lt_of_not_ge fun h' => h.ne (min_eq_left h')
  rw [min_eq_right hlt.le,mul_div_cancel₀ _ hw.1.ne']

private theorem late_group_outer (ϑ : Cutoff) {x w δ ρ t K D η α : ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℂ}
    (hw : WidthValid (some w)) (hδ : δ ∈ Ioc (0:ℝ) ρ) (hr : ρ ≤ 1)
    (hα : α ∈ Ioc (0:ℝ) ρ) (hη : η ∈ Ioc (0:ℝ) 1)
    (ht : 1 ≤ |t| * α*η^6) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc : ∀ r ∈ Icc (0:ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hm : Measurable φ) (hf : ∀ y, ‖f y‖ ≤ D)
    (hl : ∀ y z, ‖f y - f z‖ ≤ D*(|t| * η^3)*|y-z|)
    (hp : ρ < 1 → w*ρ = α ∧ ∀ y, f y ≠ 0 → ∃ b : ℝ, η ≤ |b| ∧
      ∀ u : ℝ, |u| ≤ η → |φ (y+u) - φ y - b*u| ≤ |u| ^ 2/η)
    (hcont : Continuous (fun y => cis (-t * φ y) * f y)) :
    let F := fun r => cis (-t * φ (x+w*r)) * f (x+w*r)
    ‖lateGroupHole ϑ δ 1 F - lateGroupHole ϑ δ ρ F‖ ≤ 96*K*D*η/α := by
  intro F
  rcases hr.eq_or_lt with rfl | hlt
  · rw [sub_self,norm_zero]
    positivity [hη.1,hα.1]
  obtain ⟨he,hmodel⟩ := hp hlt
  let T (v r : ℝ) := (ϑ.value r / (Real.pi*r) : ℝ) •
    (cis (-t * φ (x+v*r)) * f (x+v*r))
  have hρ := hδ.1.trans_le hδ.2
  have hT (v : ℝ) (hv : |v| = w) :
      IntervalIntegrable (T v) volume ρ 1 ∧ ‖∫ r in ρ..1, T v r‖ ≤ 48*K*D*η/ρ := by
    refine ⟨?_,late_group_far ϑ (w:=v) (x:=x) ⟨hρ,hr⟩ hη (hv.trans_le hw.2)
      (by rw [hv,mul_assoc |t|,he]; exact ht) hK hD hc hm hf hl hmodel⟩
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact ((ϑ.smooth 0).continuous.continuousOn.div
      (continuous_const.mul continuous_id).continuousOn
        (fun _ hr => (mul_pos Real.pi_pos (hρ.trans_le hr.1)).ne')).smul
        (hcont.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have h₁ := hT (-w) ((abs_neg w).trans (abs_of_pos hw.1))
  have h₂ := hT w (abs_of_pos hw.1)
  have hF : Continuous F :=
    hcont.comp (continuous_const.add (continuous_const.mul continuous_id))
  let G (r : ℝ) := (ϑ.value r / (Real.pi*r) : ℝ) • (F (-r) - F r)
  have hG : G = fun r => T (-w) r - T w r := by
    funext r
    simp only [G,F,T,mul_neg,neg_mul,smul_sub]
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (late_group_hole_integrable ϑ hδ.1 hδ.2 hF)
    (late_group_hole_integrable ϑ hρ hr hF)
  change (∫ r in δ..ρ, G r) + (∫ r in ρ..1, G r) = ∫ r in δ..1, G r at ha
  change ‖(∫ r in δ..1, G r) - ∫ r in δ..ρ, G r‖ ≤ _
  rw [← ha,add_sub_cancel_left,hG,intervalIntegral.integral_sub h₁.1 h₂.1]
  refine (norm_sub_le _ _).trans ((add_le_add h₁.2 h₂.2).trans ?_)
  rw [← add_div,show 48*K*D*η + 48*K*D*η = 96*K*D*η by ring]
  exact div_le_div_of_nonneg_left (by positivity [hη.1]) hα.1 hα.2

theorem late_group_frequency_continuous {m n : ℕ} (c : Constants) (ϑ : Cutoff)
    (z : Shell n) (v : Space3) (q : Shell m) (π : SignedPhasePartition (m+n)) :
    Continuous (fun y => lateGroupFrequency π (lateGroupLine c ϑ z v q y)) := by
  have h : Continuous (lateGroupLine c ϑ z v q) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lateGroupLine,Fin.append_left,Pi.smul_apply]
      exact (continuous_const (y:=c.hbar⁻¹)).smul (continuous_iff_continuousAt.mpr fun y =>
        (late_group_leg ϑ v q j y).continuousAt)
    · simp only [lateGroupLine,Fin.append_right]
      exact continuous_const
  unfold lateGroupFrequency lateGroupVector
  fun_prop

set_option maxHeartbeats 500000 in
/-- For each positive partition, a single radial window suffices
on every regular fibre. Its discarded part has no inverse width loss. -/
theorem late_group_principal (m n : ℕ) :
    ∃ r : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {c : Constants} {ϑ : Cutoff}
    {z : Shell n} {v : Space3} {q : Shell m} {π : SignedPhasePartition (m+n)}
    {t w δ α η K D L : ℝ} {f : ℝ → ℂ},
    total q = (1,0) → FieldMany π → WidthValid (some w) →
    δ ∈ Ioc (0:ℝ) α → α ∈ Ioc (0:ℝ) 1 → η ∈ Ioc (0:ℝ) (ε^r) →
    1 ≤ |t| * α * η^6 → 0 ≤ K → 0 ≤ D → 0 ≤ L →
    (∀ r ∈ Icc (0:ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K) →
    (∀ y, ‖f y‖ ≤ D) →
    (∀ y z, ‖f y - f z‖ ≤ D*(|t| * η^3)*|y-z|) →
    let k := lateGroupLine c ϑ z v q
    let g := fun y => signedPhaseFactor c π t (k y) * f y
    let ρ := lateGroupWindow (m:=m) (n:=n) π w α
    (∀ y, f y ≠ 0 → ‖k y‖ ≤ 1 ∧ LateGroupGood (lateGroupActive m n) π ε (k y)) →
    (∀ y z, ‖g y - g z‖ ≤ L*|y-z|) →
    ∀ u : RadialScalarL2, ⇑u =ᵐ[volume] g → ∀ᵐ x ∂(volume : Measure ℝ),
      ‖radialFourierOperator ϑ w u x -
        lateGroupHole ϑ δ ρ (fun r => g (x+w*r))‖ ≤ 2*K*L*δ + 96*K*D*η/α := by
  obtain ⟨r,hr⟩ := late_group_taylor m n
  refine ⟨r,?_⟩
  filter_upwards [hr,Ioc_mem_nhdsGT one_pos] with ε he hε c ϑ z v q π t w δ α η K D L f
    hq hp hw hδ hα hη ht hK hD hL hc hf hl
  intro k g ρ hgood hg u hu
  have hh := late_group_fold ϑ hw hK (fun r hr => (hc r hr).1) hL
    ⟨hδ.1,hδ.2.trans hα.2⟩ hg u hu
  have hLip : LipschitzWith ⟨L,hL⟩ g := LipschitzWith.of_dist_le_mul fun y r => by
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
    exact hg y r
  let φ (y : ℝ) := lateGroupFrequency π (k y)
  have hφ : Measurable φ := (late_group_frequency_continuous c ϑ z v q π).measurable
  have heq : g = fun y => cis (-t * φ y) * f y := by
    obtain ⟨a,ha,_⟩ := hp
    exact funext fun y => congrArg (· * f y) (late_group_factor ha c t (k y))
  obtain ⟨hρ,hshort,_⟩ := late_group_window_bounds (m:=m) (n:=n) π hw hα
  have hmodel (h : ρ < 1) (y : ℝ) (hy : f y ≠ 0) :
      ∃ b : ℝ, η ≤ |b| ∧ ∀ u : ℝ, |u| ≤ η → |φ (y+u) - φ y - b*u| ≤ |u| ^ 2/η := by
    have hsplit : ∀ a ∈ π, ¬ lateGroupActive m n ⊆ a.1 := by
      intro a ha hI
      have hw₁ : ρ = 1 := ite_eq_left ⟨a,ha,hI⟩
      exact h.ne hw₁
    obtain ⟨b,hb,hb'⟩ := he c ϑ z v q hq π hp hsplit y (hgood y hy).1 (hgood y hy).2
    exact ⟨b,hη.2.trans hb,fun u h' =>
      (hb' u (h'.trans hη.2)).trans (div_le_div_of_nonneg_left (sq_nonneg _) hη.1 hη.2)⟩
  have hcont := hLip.continuous
  rw [heq] at hcont
  filter_upwards [hh] with x hx
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (lateGroupHole ϑ δ 1 (fun r => g (x+w*r))) _).trans (add_le_add ?_ ?_)
  · simpa only [lateGroupHole,mul_neg,← sub_eq_add_neg] using hx
  rw [heq]
  exact late_group_outer ϑ hw ⟨hδ.1,hδ.2.trans hρ.1⟩ hρ.2 ⟨hα.1,hρ.1⟩
    ⟨hη.1,hη.2.trans (pow_le_one₀ hε.1.le hε.2)⟩ ht hK hD hc hφ hf hl
    (fun h => ⟨hshort h,hmodel h⟩) hcont

end QG.Scalar.Scattering
