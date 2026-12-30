import QG.Scalar.Scattering.LateTime.Groups.LateLiftBilinear
import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrincipal
import QG.Scalar.Scattering.LateTime.Waves.LateTrialJets
import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow
import QG.Scalar.Scattering.Delay.DelayQuarticFree

/-! The two external jets suffice for a summably priced comparison
on each active band. This also applies to a family of active slices
with no common lower bound on a momentum transfer. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

variable {c : Constants} {x : Realized c} {m l n : ℕ} {B : ℝ}

theorem LateLift.dated_inner {p : Packets x} {K : KernelRS (2+m) (2+l)} (H : LateLift p K B n)
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (L : ℕ) (t : ℝ) {u v : x.H.E}
    (hu : LowerClock.cut x B L u = u) (hv : LowerClock.cut x B L v = v) :
    ⟪v,delayFreeConjugate x (H.active ϑ w L) t u⟫_ℂ =
      RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n
        (x.F.free t u) (x.F.free t v) := by
  rw [delayFreeConjugate_apply, ← delay_free_adjoint t,
    ContinuousLinearMap.adjoint_inner_right,H.active_inner ϑ w L hw,
    lowerClock_cut_free,lowerClock_cut_free,hu,hv]

private theorem late_trial_uniform (p : Packets x) {r : ℕ}
    {P : Set (Shell r)} {F : Set (Sector r)} (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hlegs : ∀ k ∈ P, ∀ i, δ ≤ ‖k i‖) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ a : ℝ, 0 < a → ∀ u ∈ F, ‖p.trial a u‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := smoothPackets_cartesian_norm_le hP hδ hlegs hF
  exact ⟨C,hC,fun a ha u hu => (inject_rescale p a ha (hF.1 u hu).2.1).trans_le
    ((inject_norm_le_normSector p (hF.1 u hu).2.1).trans (h u hu))⟩

/-- The error for a single active vertex at either date. The constant
is independent of the block, the price, the width, N and the date. -/
theorem late_external (p : Packets x) (ϑ : Cutoff) (hB : 0 < B)
    {P : Set (Shell (2+m))} {Q : Set (Shell (2+l))}
    {F : Set (Sector (2+m))} {G : Set (Sector (2+l))}
    (hP : IsCompact P) (hQ : IsCompact Q) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hp : ∀ k ∈ P, (∀ i, δ ≤ ‖k i‖) ∧ δ ≤ invariantMass (total k))
    (hq : ∀ k ∈ Q, (∀ i, ε ≤ ‖k i‖) ∧ ε ≤ invariantMass (total k))
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| → ∀ w, WidthValid (some w) →
      ∀ {K : KernelRS (2+m) (2+l)} (H : LateLift p K B 0),
      let U := p.trial a u
      let V := p.trial a v
      ‖RadialForms.lifted x (RadialForms.active p ϑ (some w) K) 0
        (x.F.free t U) (x.F.free t V) -
        RadialForms.lifted x (RadialForms.entry p (lateKernel c ϑ w t K)) 0 U V‖ ≤
        H.price * (C / (a^8 * N)) := by
  obtain ⟨D,hD,hjet⟩ := late_trial_cut_jets p ϑ hP hδ hp hF hB
  obtain ⟨J,hJ,hjet'⟩ := late_trial_cut_jets p ϑ hQ hε hq hG hB
  obtain ⟨M,hM,hU⟩ := late_trial_uniform p hP hδ (fun k hk => (hp k hk).1) hF
  obtain ⟨R,hR,hV⟩ := late_trial_uniform p hQ hε (fun k hk => (hq k hk).1) hG
  let S := lateSpinCost (2+m) (2+l) 0
  have hS : 0 ≤ S := by unfold S lateSpinCost; positivity
  refine ⟨S * ((M * J + D * R) / 4),by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,hjet,hjet'] with a ha hd hj
  intro u hu v hv t N hN ht w hw K H U V
  have ha' : 0 < a := ha
  let L := max (2+m) (2+l)
  obtain ⟨hcutU,hD'⟩ := hd u hu L (le_max_left _ _)
  obtain ⟨hcutV,hJ'⟩ := hj v hv L (le_max_right _ _)
  have h := H.compare_inner ϑ w L hw hN ht U V hD' hJ'
  rw [inner_sub_right,H.dated_inner ϑ hw L t hcutU hcutV,
    H.principal_inner ϑ w L t,hcutU,hcutV] at h
  have hprice := H.nonneg
  have hn := one_pos.trans_le hN
  refine h.trans ?_
  calc
    _ ≤ S * (H.price * (M * (J / a^8) + D / a^8 * R) / (4 * N)) := by
      have hu' : ‖U‖ ≤ M := hU a ha' u hu
      have hv' : ‖V‖ ≤ R := hV a ha' v hv
      gcongr
    _ = _ := by ring

end QG.Scalar.Scattering
