import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceSeries
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticSeries

/-! The spectator is a parameter. A single sequence of bounded operators on
the common realization reads the divided hard pair for all these parameters. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms
open private softQuartic_interior from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticSeries
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private delayFreeConjugate_bound from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {a s : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
theorem softSlice_operators (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (hs : Tendsto (fun n => a n * s n) atTop (times out)) :
    let σ := if out then Complex.I else -Complex.I
    ∃ (X : ℕ → Op x.H) (Y : Op x.H) (C : ℝ), 0 ≤ C ∧ (∀ n, ‖X n‖ ≤ C) ∧
      (∀ᶠ n in atTop, ∀ {u v : Sector 2}, supported U u → supported V v →
        (∀ q ∉ U, ∀ i, u q i = 0) → (∀ q ∉ V, ∀ i, v q i = 0) →
        softSlicePair p A d ϑ (a n) (s n) u v = ⟪p.inject 2 v,X n (p.inject 2 u)⟫_ℂ ∧
          bracketTree p u v = ⟪p.inject 2 v,Y (p.inject 2 u)⟫_ℂ) ∧
      ∀ z, Tendsto (fun n => X n z) atTop (𝓝 ((-(σ/2)) • Y z)) := by
  intro σ
  obtain ⟨J,hJ⟩ := softQuartic_finite p A d h
  obtain ⟨hU,hV,_,hδ,hl,hr,_⟩ := hard_permutedShellSet h
  obtain ⟨P,hP,hPf,hPU⟩ := softQuartic_interior hU
    (fun u hu => ordinary_total_future_of_mass_pos u (hδ.trans_le (hl u hu).2))
  obtain ⟨Q,hQ,hQf,hQV⟩ := softQuartic_interior hV
    (fun v hv => ordinary_total_future_of_mass_pos v (hδ.trans_le (hr v hv).2))
  choose T Z M hT using fun k => softQuartic_operator p ϑ d A hc hP hQ hPf hQf k 0 ha out hs
  let F (k n : ℕ) := delayFreeConjugate x (T k n) (a n * s n)
  have hM (k) : 0 ≤ M k := (norm_nonneg _).trans ((hT k).1 0)
  have hb (k n) : ‖F k n‖ ≤ M k := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hM k)
    intro z
    exact (delayFreeConjugate_bound x _ _ z).trans
      (mul_le_mul_of_nonneg_right ((hT k).1 n) (norm_nonneg _))
  refine ⟨fun n => ∑ k ∈ J, F k n,∑ k ∈ J, Z k,∑ k ∈ J, M k,
    Finset.sum_nonneg fun k _ => hM k,
    fun n => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hb k n),?_,?_⟩
  · filter_upwards [ha.eventually self_mem_nhdsWithin,
      (eventually_all_finset J).mpr (fun k _ => (hT k).2.1)] with n hn ht u v hu hv hu₀ hv₀
    have ha' : 0 < a n := hn
    have hne : (a n : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha'.ne')
    obtain ⟨hu',hv'⟩ := hard_cartesian c h hu hv
    have he k := softQuartic_read p ϑ d A k h hPU hQV hu' hv' hu₀ hv₀
    obtain ⟨hbr,hseries⟩ := hJ hu hv hu₀ hv₀
    have hsum := ((hseries (a n) ha' ϑ (s n/c.hbar)).div_const ((a n ^ 2 : ℝ) : ℂ)).tsum_eq
    simp only [sum_apply,inner_sum]
    constructor
    · unfold softSlicePair softSliceBand softSliceTimed
      rw [hsum,Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      dsimp only
      rw [(he k).2 (a n) ha' (s n),Complex.ofReal_pow,mul_div_cancel_left₀ _ hne]
      unfold F
      rw [delayFreeConjugate_apply,← delay_free_adjoint,ContinuousLinearMap.adjoint_inner_right,
        ht k hk]
    rw [hbr]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hT k).2.2.1,(he k).1]
  intro z
  have hz : (if out then -Complex.I / 2 else Complex.I / 2) = -(σ/2) := by
    cases out <;> simp [σ,neg_div]
  have hlim := tendsto_finsetSum J fun k _ => (hT k).2.2.2.1 z
  simpa only [sum_apply,Finset.smul_sum,hz,F] using hlim

theorem softSlice_compact_limit {X : ℕ → Op x.H} {Y : Op x.H} {C : ℝ}
    (hb : ∀ n, ‖X n‖ ≤ C) (hl : ∀ z, Tendsto (fun n => X n z) atTop (𝓝 (Y z)))
    {u : ℕ → x.H.E} (hu : TotallyBounded (range u)) :
    Tendsto (fun n => X n (u n) - Y (u n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro b hbt
  obtain ⟨z,_,s,hs,hz⟩ := (hu.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := u) (b n)))
  let m := b ∘ s
  have hm := hbt.comp hs.tendsto_atTop
  have hmove : Tendsto (fun n => X (m n) (u (m n) - z)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hdiff := (hz.sub_const z).norm.const_mul C
    rw [sub_self,norm_zero,mul_zero] at hdiff
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => ((X (m n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) hdiff
  have hy := (Y.continuous.tendsto z).comp hz
  have h := (hmove.add ((hl z).comp hm)).sub hy
  rw [zero_add,sub_self] at h
  refine ⟨s,h.congr fun n => ?_⟩
  simp only [Function.comp_apply,m,map_sub,sub_add_cancel]

end QG.Scalar.Scattering
