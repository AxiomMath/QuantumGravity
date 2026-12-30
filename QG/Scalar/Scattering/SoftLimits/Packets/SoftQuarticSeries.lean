import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticRead
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticFinite
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticUniform
import QG.Scalar.Scattering.Radial.SoftRadialSeries

/-! The signed half-tree on hard pair supports after summation.
The input may vary in any set with totally bounded injected image. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.ActiveBands Canonical.RadialForms Canonical.LogMass
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)}
  {G : Set x.H.E} {a t : ℕ → ℝ}

private theorem softQuartic_interior (hU : IsCompact U) (hf : ∀ u ∈ U, total u ∈ futureCone) :
    ∃ P : Set (Shell 2), IsCompact P ∧ (∀ u ∈ P, total u ∈ futureCone) ∧
      ∀ u ∈ U, ∀ s : ℝ, |s| ≤ 1 → softRadialPair s u ∈ P := by
  obtain ⟨_,he,P,hP,hf',hmem⟩ := softRadialInterior hU hf
  exact ⟨P,hP,hf',fun u hu s hs => hmem u hu s hs _ ((dist_self _).trans_le he.le)⟩

private theorem softQuartic_fixed (p : Packets x) (A : CollisionData)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    (d : Data) (ϑ : Cutoff) (k : ℕ) (h : Hard U V) (hG : TotallyBounded G)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun n => a n * t n) atTop (times out)) {ε : ℝ} (hε : 0 < ε) :
    let σ := if out then Complex.I else -Complex.I
    ∀ᶠ n in atTop, ∀ {u v : Sector 2}, supported U u → supported V v →
      (∀ l ∉ U, ∀ i, u l i = 0) → (∀ l ∉ V, ∀ j, v l j = 0) →
      p.inject 2 u ∈ G → ‖p.inject 2 v‖ ≤ 1 →
      ‖active p ϑ (some (width d (2*k+1))) (block d A c (2*k+1) 2 2)
          (labTimedSector (t n / c.hbar) (rescalePacket (a n) (symmetrize u)))
          (labTimedSector (t n / c.hbar) (rescalePacket (a n) (symmetrize v))) /
          ((a n^2 : ℝ) : ℂ) +
        σ/2 * entry p (softQuarticBand d c k) (symmetrize u) (symmetrize v)‖ < ε := by
  intro σ
  obtain ⟨hU,hV,_,hδ,hl,hr,_⟩ := hard_permutedShellSet h
  obtain ⟨P,hP,hPf,hPU⟩ := softQuartic_interior hU
    (fun u hu => ordinary_total_future_of_mass_pos u (hδ.trans_le (hl u hu).2))
  obtain ⟨Q,hQ,hQf,hQV⟩ := softQuartic_interior hV
    (fun v hv => ordinary_total_future_of_mass_pos v (hδ.trans_le (hr v hv).2))
  obtain ⟨X,Y,C,hC,hX,hY,hlim,_⟩ := softQuartic_operator p ϑ d A hcharge hP hQ
    hPf hQf k 0 ha out ht
  have hz : (if out then -Complex.I / 2 else Complex.I / 2) = -(σ/2) := by
    cases out <;> simp [σ,neg_div]
  rw [hz] at hlim
  have hunif := softQuartic_uniform hC (Y := (-(σ/2)) • Y) hlim hG hε
  filter_upwards [ha.eventually self_mem_nhdsWithin,hX,hunif]
    with n hn hx hbound u v hu hv hu' hv' hU hV
  obtain ⟨ho,ho'⟩ := hard_cartesian c h hu hv
  obtain ⟨hy,hx'⟩ := softQuartic_read p ϑ d A k h hPU hQV ho ho' hu' hv'
  have han : 0 < a n := hn
  have h₀ : (a n : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr han.ne')
  have hb := hbound _ hU _ hV
  rw [delayFreeConjugate_apply,← delay_free_adjoint,ContinuousLinearMap.adjoint_inner_right,
    hx,smul_apply,inner_smul_right,hY,hy,neg_mul,sub_neg_eq_add] at hb
  rw [hx' (a n) han (t n),Complex.ofReal_pow,mul_div_cancel_left₀ _ h₀]
  exact hb

theorem softQuartic_series (p : Packets x) (A : CollisionData)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    (d : Data) (ϑ : Cutoff) (h : Hard U V) (hG : TotallyBounded G)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun n => a n * t n) atTop (times out)) {ε : ℝ} (hε : 0 < ε) :
    let σ := if out then Complex.I else -Complex.I
    ∀ᶠ n in atTop, ∀ {u v : Sector 2}, supported U u → supported V v →
      (∀ l ∉ U, ∀ i, u l i = 0) → (∀ l ∉ V, ∀ j, v l j = 0) →
      p.inject 2 u ∈ G → ‖p.inject 2 v‖ ≤ 1 →
      ∃ y, HasSum (fun k => active p ϑ (some (width d k)) (block d A c k 2 2)
          (labTimedSector (t n / c.hbar) (rescalePacket (a n) (symmetrize u)))
          (labTimedSector (t n / c.hbar) (rescalePacket (a n) (symmetrize v)))) y ∧
        ‖y / ((a n^2 : ℝ) : ℂ) + σ/2 * bracketTree p u v‖ < ε := by
  intro σ
  obtain ⟨J,hJ⟩ := softQuartic_finite p A d h
  have he : 0 < ε / (J.card + 1) := by positivity
  have hband := fun k => softQuartic_fixed p A hcharge d ϑ k h hG ha out ht he
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (eventually_all_finset J).mpr (fun k _ => hband k)] with n hn hb u v hu hv hu' hv' hU hV
  obtain ⟨hbr,hs⟩ := hJ hu hv hu' hv'
  refine ⟨_,hs _ hn ϑ (t n / c.hbar),?_⟩
  rw [hbr,Finset.sum_div]
  exact softRadial_sum_bound hε (fun k hk => hb k hk hu hv hu' hv' hU hV)

end QG.Scalar.Scattering
