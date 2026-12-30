import QG.Scalar.Scattering.LateTime.Groups.LateExternal
import QG.Scalar.Scattering.LateTime.Waves.LateSlice
import QG.Scalar.Scattering.SoftLimits.Packets.FastBandLift

/-! At fixed spectator momenta a single active vertex is tested
on labels with no common total. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private fastBand_lift_zero from QG.Scalar.Scattering.SoftLimits.Packets.FastBandLift
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private append_empty invariant_symmetrize_cartesian from QG.Scalar.Scattering.Clustering.NoSpectators
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed

variable {c : Constants} {x : Realized c} {r s m l : ℕ} {B : ℝ}

private theorem late_trial_wave (p : Packets x) {u : Sector r} (hu : Ordered (cartesian c u))
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Ordered (cartesian c (lateTimed c a t (symmetrize u))) ∧
      x.F.wave r (x.F.free t (p.trial a u)) =ᵐ[volume]
        cartesian c (lateTimed c a t (symmetrize u)) := by
  have he : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
    funext fun k => funext (symmetrize_rescalePacket a u k)
  have ho := ordered_rescale c a ha u hu
  constructor
  · apply ordered_cartesian_labTimed
    rw [← he,fastTimed_cartesian_symmetrize]
    exact ⟨(ordered_symmetrize ho).1,(ordered_symmetrize ho).2.2⟩
  · have h := p.same r _ ho
    rw [← fastTimed_cartesian_symmetrize,he] at h
    have ht := fastRadial_lab_wave h (t/c.hbar)
    rw [mul_comm c.hbar,div_mul_cancel₀ _ c.quantum.ne'] at ht
    exact ht

private theorem late_trial_conserving_zero (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {u : Sector r} {v : Sector s} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    {a : ℝ} (ha : 0 < a) (K : KernelRS r s)
    (h : ∀ k l, total k = total l → symmetrize u k ≠ 0 → symmetrize v l ≠ 0 → False) :
    RadialForms.lifted x (RadialForms.entry p K) 0 (p.trial a u) (p.trial a v) = 0 := by
  have hw {n : ℕ} {f : Sector n} (hf : Ordered (cartesian c f)) :
      ∀ᵐ k : Shell n ∂volume, x.F.wave n (p.trial a f) (c.hbar⁻¹ • k) =
        symmetrize (cartesian c (rescalePacket a f)) (c.hbar⁻¹ • k) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
      (inv_ne_zero c.quantum.ne')).ae (p.same n _ (ordered_rescale c a ha f hf))
  have hc := p.coarea r s hr hs
  obtain ⟨hπ,hρ⟩ := ae_shell_projections hc (local_marginals hc)
  unfold RadialForms.lifted RadialForms.entry
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae ?_)
  refine ae_of_all _ fun b => integral_eq_zero_of_ae ?_
  filter_upwards [hc.1,hπ.ae (hw hu),hρ.ae (hw hv)] with z hz hU hV
  have hzero {n : ℕ} {f : Sector n} {k : Shell n} (hk : massShell k)
      (he : x.F.wave n (p.trial a f) (c.hbar⁻¹ • k) =
        symmetrize (cartesian c (rescalePacket a f)) (c.hbar⁻¹ • k))
      (hf : symmetrize f (a⁻¹ • k) = 0) :
      spectator (r := n) x (p.trial a f) b j k = 0 := by
    simp only [spectator, append_empty, Nat.add_zero]
    change invariant c (x.F.wave n (p.trial a f)) k = 0
    unfold invariant
    rw [he,show (fun i => (jac c k : ℂ) *
      symmetrize (cartesian c (rescalePacket a f)) (c.hbar⁻¹ • k) i) =
      symmetrize (rescalePacket a f) k from invariant_symmetrize_cartesian _ k hk.1]
    funext i
    rw [symmetrize_rescalePacket]
    simp [hf]
  have he : total (a⁻¹ • z.1) = total (a⁻¹ • z.2) := by
    rw [total_smul _ (by positivity),total_smul _ (by positivity),hz.2.2]
  by_cases h' : symmetrize u (a⁻¹ • z.1) = 0
  · simp [contraction,hzero hz.1 hU h']
  · have h'' := not_ne_iff.mp (h _ _ he h')
    simp [contraction,hzero hz.2.1 hV h'']

theorem late_active_disjoint (p : Packets x) (ϑ : Cutoff) (hB : 0 < B)
    {P : Set (Shell (2+m))} {Q : Set (Shell (2+l))}
    {F : Set (Sector (2+m))} {G : Set (Sector (2+l))}
    (hP : IsCompact P) (hQ : IsCompact Q) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hp : ∀ k ∈ P, (∀ i, δ ≤ ‖k i‖) ∧ δ ≤ invariantMass (total k))
    (hq : ∀ k ∈ Q, (∀ i, ε ≤ ‖k i‖) ∧ ε ≤ invariantMass (total k))
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      (∀ k l, total k = total l → symmetrize u k ≠ 0 → symmetrize v l ≠ 0 → False) →
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| → ∀ w, WidthValid (some w) →
      ∀ {K : KernelRS (2+m) (2+l)} (H : LateLift p K B 0),
        ‖RadialForms.active p ϑ (some w) K
          (lateTimed c a t (symmetrize u)) (lateTimed c a t (symmetrize v))‖ ≤
        H.price * (C / (a^8 * N)) := by
  obtain ⟨C,hC,h⟩ := late_external p ϑ hB hP hQ hδ hε hp hq hF hG
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,h] with a ha he
  intro u hu v hv hzero t N hN ht w hw K H
  have ha' : 0 < a := ha
  have hU := (hF.1 u hu).2.1
  have hV := (hG.1 v hv).2.1
  obtain ⟨huo,huw⟩ := late_trial_wave p hU ha' t
  obtain ⟨hvo,hvw⟩ := late_trial_wave p hV ha' t
  have h' := he u hu v hv t N hN ht w hw H
  dsimp only at h'
  rw [late_trial_conserving_zero p (by omega) (by omega) hU hV ha' _ hzero,
    sub_zero,fastBand_lift_zero p ϑ hw K _ _ huo hvo huw hvw] at h'
  exact h'

end QG.Scalar.Scattering
