import QG.Scalar.Scattering.SoftLimits.Packets.FastBandLift
import QG.Scalar.Scattering.Clustering.FastConversionDilation
import QG.Scalar.Scattering.Clustering.FastConversionScaled
import QG.Scalar.Scattering.Radial.FastRadialFixed
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticOperator
import QG.Scalar.Scattering.Radial.SoftRadialFrom

/-! Exact stationary and timed readings of the cut quartic band with zero spectators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical Canonical.LogMass

open private fastBand_lift_zero from QG.Scalar.Scattering.SoftLimits.Packets.FastBandLift
open private conversion_active_dilate from QG.Scalar.Scattering.Clustering.FastConversionDilation
open private conversion_entry_kernel_mul from QG.Scalar.Scattering.Clustering.FastConversionScaled
open private fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed
open private labTimedSector_rescale ordered_cartesian_labTimed
  from QG.Scalar.Scattering.Radial.FastRadialRescale
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

variable {c : Constants} {x : Realized c}

private theorem softQuartic_symmetrize_zero {U : Set (Shell 2)} {u : Sector 2}
    (hu : ∀ q ∉ U, ∀ i, u q i = 0) :
    ∀ q ∉ permutedShellSet U, ∀ i, symmetrize u q i = 0 := by
  intro q hq i
  rw [symmetrize, Finset.sum_eq_zero fun σ _ => hu _ (fun hmem => hq ⟨σ, hmem⟩) _, zero_div]

private theorem softQuartic_entry_congr (p : Packets x) {K L : KernelRS 2 2} {u v : Sector 2}
    (h : ∀ q l : Shell 2, massShell q → massShell l → ∀ i j,
      u q i ≠ 0 → v l j ≠ 0 → K q l i j = L q l i j) :
    RadialForms.entry p K u v = RadialForms.entry p L u v := by
  apply integral_congr_ae
  filter_upwards [(p.coarea 2 2 le_rfl le_rfl).1] with z hz
  unfold contraction
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : u z.1 i = 0
  · simp [hi]
  by_cases hj : v z.2 j = 0
  · simp [hj]
  rw [h z.1 z.2 hz.1 hz.2.1 i j hi hj]

private theorem softQuartic_entry_lift_zero (p : Packets x) (K : KernelRS 2 2)
    {u v : Sector 2} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    RadialForms.lifted x (RadialForms.entry p K) 0 (p.inject 2 u) (p.inject 2 v) =
      RadialForms.entry p K (symmetrize u) (symmetrize v) := by
  let M : BlockLaw
    | 2, 2 => K
    | _, _ => 0
  exact lifted_no_spectators p M le_rfl le_rfl hu hv

private theorem softQuartic_radial_mem {U P : Set (Shell 2)} {u f : Sector 2} {w : ℝ}
    (hu : ∀ x ∉ U, ∀ i, u x i = 0)
    (hP : ∀ x ∈ U, ∀ s, |s| ≤ 1 → softRadialPair s x ∈ P)
    (hf : SoftRadialFrom w u f) (hw : w ≤ 1)
    {q : Shell 2} (hq : massShell q) {i : Spins 2} (hi : f q i ≠ 0) : q ∈ P := by
  have hscale : rescalePacket 1 u = u := by
    funext q i
    simp [rescalePacket]
  have hf' : SoftRadialFrom w (rescalePacket 1 u) f := by rwa [hscale]
  obtain ⟨y, hy, s, hs, he⟩ := hf'.pair (by norm_num : (0 : ℝ) < 1) hu hq hi
  rw [he, one_smul]
  exact hP y hy s (hs.trans hw)

/-- The zero-scale cut gives the stationary half-tree reading, and the
positive-scale cut reads the physical active form at the rescaled free time. -/
theorem softQuartic_read (p : Packets x) (ϑ : Cutoff) (d : ActiveBands.Data)
    (A : CollisionData) (k : ℕ) {U V P Q : Set (Shell 2)} (h : Hard U V)
    (hP : ∀ x ∈ permutedShellSet U, ∀ s, |s| ≤ 1 → softRadialPair s x ∈ P)
    (hQ : ∀ x ∈ permutedShellSet V, ∀ s, |s| ≤ 1 → softRadialPair s x ∈ Q)
    {u v : Sector 2} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hu' : ∀ x ∉ U, ∀ i, u x i = 0) (hv' : ∀ x ∉ V, ∀ i, v x i = 0) :
    RadialForms.lifted x (RadialForms.entry p (softQuarticCut d A c P Q k 0)) 0
        (p.inject 2 u) (p.inject 2 v) =
      RadialForms.entry p (softQuarticBand d c k) (symmetrize u) (symmetrize v) ∧
    ∀ a > (0 : ℝ), ∀ t : ℝ, let w := some (ActiveBands.width d (2*k+1))
      RadialForms.active p ϑ w (ActiveBands.block d A c (2*k+1) 2 2)
          (labTimedSector (t / c.hbar) (rescalePacket a (symmetrize u)))
          (labTimedSector (t / c.hbar) (rescalePacket a (symmetrize v))) =
        (a : ℂ)^2 * RadialForms.lifted x (RadialForms.active p ϑ w (softQuarticCut d A c P Q k a)) 0
          (x.F.free (a*t) (p.inject 2 u)) (x.F.free (a*t) (p.inject 2 v)) := by
  have hu₀ := softQuartic_symmetrize_zero hu'
  have hv₀ := softQuartic_symmetrize_zero hv'
  let K := softQuarticCut d A c P Q k
  refine ⟨?_, ?_⟩
  · rw [softQuartic_entry_lift_zero p (K 0) hu hv]
    obtain ⟨_, _, δ, hδ, hU, hV, _⟩ := hard_permutedShellSet h
    apply softQuartic_entry_congr p
    intro q l _ _ i j hqi hlj
    have hq : q ∈ permutedShellSet U := by by_contra hn; exact hqi (hu₀ q hn i)
    have hl : l ∈ permutedShellSet V := by by_contra hn; exact hlj (hv₀ l hn j)
    have hqP : q ∈ P := by
      simpa only [softRadialPair_zero (ordinary_total_future_of_mass_pos q (hδ.trans_le (hU q hq).2))]
        using hP q hq 0 (by simp)
    have hlQ : l ∈ Q := by
      simpa only [softRadialPair_zero (ordinary_total_future_of_mass_pos l (hδ.trans_le (hV l hl).2))]
        using hQ l hl 0 (by simp)
    change K 0 q l i j = _
    simp only [K, softQuarticCut, hqP, hlQ, true_and, ite_true, lt_irrefl, ite_false]
  · intro a ha t _
    let w := ActiveBands.width d (2*k+1)
    let s := a*t / c.hbar
    let f := labTimedSector s (symmetrize u)
    let g := labTimedSector s (symmetrize v)
    let J := ActiveBands.block d A c (2*k+1) 2 2
    have hw := ActiveBands.width_bounds d (2*k+1)
    have hTime : c.hbar * s = a*t := by
      dsimp only [s]
      rw [mul_comm c.hbar, div_mul_cancel₀ _ c.quantum.ne']
    have hUs : x.F.wave 2 (p.inject 2 u) =ᵐ[volume] cartesian c (symmetrize u) := by
      rw [fastTimed_cartesian_symmetrize]
      exact p.same 2 u hu
    have hVs : x.F.wave 2 (p.inject 2 v) =ᵐ[volume] cartesian c (symmetrize v) := by
      rw [fastTimed_cartesian_symmetrize]
      exact p.same 2 v hv
    have hfu : x.F.wave 2 (x.F.free (a*t) (p.inject 2 u)) =ᵐ[volume] cartesian c f := by
      rw [← hTime]
      exact fastRadial_lab_wave hUs s
    have hgv : x.F.wave 2 (x.F.free (a*t) (p.inject 2 v)) =ᵐ[volume] cartesian c g := by
      rw [← hTime]
      exact fastRadial_lab_wave hVs s
    have hof : Ordered (cartesian c f) := ordered_cartesian_labTimed c s (by
      rw [fastTimed_cartesian_symmetrize]
      exact ⟨(ordered_symmetrize hu).1, (ordered_symmetrize hu).2.2⟩)
    have hog : Ordered (cartesian c g) := ordered_cartesian_labTimed c s (by
      rw [fastTimed_cartesian_symmetrize]
      exact ⟨(ordered_symmetrize hv).1, (ordered_symmetrize hv).2.2⟩)
    have hD := conversion_active_dilate p ϑ hw J ha 1 hof hog
      (ordered_rescale c a ha f hof) (ordered_rescale c a ha g hog)
      (show rescalePacket a f =ᵐ[volume] ((1 : ℝ) : ℂ) • rescalePacket a f from by simp)
      (show rescalePacket a g =ᵐ[volume] ((1 : ℝ) : ℂ) • rescalePacket a g from by simp)
    simp only [mul_one, Complex.ofReal_one, one_mul] at hD
    have hK (f' g' : Sector 2)
        (hf : SoftRadialFrom w (symmetrize u) f') (hg : SoftRadialFrom w (symmetrize v) g') :
        RadialForms.entry p (fun q l => J (a • q) (a • l)) f' g' =
          (a : ℂ)^2 * RadialForms.entry p (K a) f' g' := by
      rw [← conversion_entry_kernel_mul p (K a) ((a : ℂ)^2) f' g']
      apply softQuartic_entry_congr p
      intro q l hq hl i j hi hj
      have hqP := softQuartic_radial_mem hu₀ hP hf hw.2 hq hi
      have hlQ := softQuartic_radial_mem hv₀ hQ hg hw.2 hl hj
      have haC : (a : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
      change J (a • q) (a • l) i j = (a : ℂ)^2 * K a q l i j
      simp only [K, softQuarticCut, hqP, hlQ, true_and, ite_true, ha, J]
      rw [mul_comm ((a : ℂ)^2), div_mul_cancel₀ _ haC]
    have hActive : RadialForms.active p ϑ (some w) (fun q l => J (a • q) (a • l)) f g =
        (a : ℂ)^2 * RadialForms.active p ϑ (some w) (K a) f g := by
      unfold RadialForms.active
      rw [hK f _ (SoftRadialFrom.lab hw.1.le s _) (SoftRadialFrom.timed ϑ hw.1 s _),
        hK _ g (SoftRadialFrom.timed ϑ hw.1 s _) (SoftRadialFrom.lab hw.1.le s _),
        ← mul_sub, mul_div_assoc]
    have hLift := fastBand_lift_zero p ϑ (w := some w) (m := 0) (l := 0) hw (K a) _ _
      hof hog hfu hgv
    rw [labTimedSector_rescale ha, labTimedSector_rescale ha, ← mul_div_assoc, hLift]
    exact hD.trans hActive

end QG.Scalar.Scattering
