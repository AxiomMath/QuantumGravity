import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticSeries
import QG.Scalar.Scattering.Radial.SoftRadialDifference
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals

/-! The actual two-date derivative on hard pair states. The input is
precompact after injection, and the test ranges over the injected unit ball. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Canonical.LogMass.Cutoff} {d : Canonical.ActiveBands.Data} {B : ℝ}
  {U V : Set (Shell 2)} {G : Set x.H.E} {a : ℕ → ℝ} {t : ℕ → Dates}

private theorem softQuartic_trial (p : Packets x) {a : ℝ} (ha : 0 < a)
    {u w : Sector 2} (hu : Ordered (cartesian c u)) (he : u =ᵐ[volume] w) :
    p.trial a u = p.trial a w := by
  apply softTest_inject p (ordered_rescale c a ha u hu)
  filter_upwards [(Measure.quasiMeasurePreserving_smul
    (volume : Measure (Shell 2)) (inv_ne_zero ha.ne')).ae he] with k hk
  funext j
  simp only [rescalePacket,hk]

private theorem softQuartic_ordered {a : ℝ} (ha : 0 < a) {u : Sector 2}
    (hu : Ordered (cartesian c u)) (s : ℝ) :
    Ordered (cartesian c (labTimedSector s (rescalePacket a (symmetrize u)))) := by
  apply ordered_cartesian_labTimed
  apply ordered_rescale c a ha
  rw [fastTimed_cartesian_symmetrize]
  have hs := ordered_symmetrize hu
  exact ⟨hs.1,hs.2.2⟩

theorem softQuartic_difference (D : Canonical.LowerClock.Data p A ϑ d B)
    (hcharge : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (hG : TotallyBounded G) (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {u v : Sector 2}, supported U u → supported V v →
      p.inject 2 u ∈ G → ‖p.inject 2 v‖ ≤ 1 →
      ‖datedInsertion D.insert (t n) (p.trial (a n) u) (p.trial (a n) v) /
        ((a n ^ 2 : ℝ) : ℂ) - bracketTree p u v‖ < ε := by
  obtain ⟨hi,ho⟩ := fastDates_both ht
  have hin := softQuartic_series p A hcharge d ϑ h hG ht.1 false
    (t := fun n => (t n).incoming) hi (half_pos hε)
  have hout := softQuartic_series p A hcharge d ϑ h hG ht.1 true
    (t := fun n => (t n).outgoing) ho (half_pos hε)
  obtain ⟨δ,hδ,hU,hV,_⟩ := h.2.2
  have hleft := fastTrial_free_cut p le_rfl h.1 hδ (fun k hk => (hU k hk).1) D.shifts.small.1
  have hright := fastTrial_free_cut p le_rfl h.2.1 hδ (fun k hk => (hV k hk).1) D.shifts.small.1
  filter_upwards [ht.1.eventually self_mem_nhdsWithin,ht.1.eventually hleft,
    ht.1.eventually hright,hin,hout] with n hn hl hr hinN houtN u v hu hv hGU hV₁
  have han : 0 < a n := hn
  obtain ⟨huo,hvo⟩ := hard_cartesian c h hu hv
  obtain ⟨f,hef,hf,hf₀,_⟩ := softTest_supported c hu
  obtain ⟨g,heg,hg,hg₀,_⟩ := softTest_supported c hv
  rw [softTest_inject p huo hef] at hGU
  rw [softTest_inject p hvo heg] at hV₁
  have hbr : bracketTree p u v = bracketTree p f g := by
    have hμ := p.coarea 2 2 le_rfl le_rfl
    obtain ⟨h₁,h₂⟩ := ae_shell_projections hμ (local_marginals hμ)
    unfold bracketTree
    congr 1
    apply integral_congr_ae
    filter_upwards [h₁.ae (symmetrize_ae_congr hef),h₂.ae (symmetrize_ae_congr heg)]
      with z hz hz'
    simp only [contraction,hz,hz']
  rw [softQuartic_trial p han huo hef,softQuartic_trial p han hvo heg,hbr]
  obtain ⟨hfo,hgo⟩ := hard_cartesian c h hf hg
  obtain ⟨_,hy,hy'⟩ := hinN hf hg hf₀ hg₀ hGU hV₁
  obtain ⟨_,hz,hz'⟩ := houtN hf hg hf₀ hg₀ hGU hV₁
  obtain ⟨hiu,hiu₀,hiuC⟩ := hl f hf hfo (t n).incoming
  obtain ⟨hiv,hiv₀,hivC⟩ := hr g hg hgo (t n).incoming
  obtain ⟨hou,hou₀,houC⟩ := hl f hf hfo (t n).outgoing
  obtain ⟨hov,hov₀,hovC⟩ := hr g hg hgo (t n).outgoing
  obtain ⟨_,_,hin',_,hi',_⟩ := fastSplice_derivative D le_rfl _ _
    (softQuartic_ordered han hfo _) (softQuartic_ordered han hgo _)
    hiu hiv hiu₀ hiv₀ (hiuC 2 le_rfl) (hivC 2 le_rfl) hy
  obtain ⟨_,_,hout',_,ho',_⟩ := fastSplice_derivative D le_rfl _ _
    (softQuartic_ordered han hfo _) (softQuartic_ordered han hgo _)
    hou hov hou₀ hov₀ (houC 2 le_rfl) (hovC 2 le_rfl) hz
  exact datedInsertion_halves hin' hout' (by rw [hi']; exact hy') (by rw [ho']; exact hz')

end QG.Scalar.Scattering
