import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticBand
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticTail

/-! A common finite set of quartic bands for the tree and timed readings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel hiding block transform
open Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms

open private pairDistance_eq_scalar from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticBand

/-- The same finite set of angular indices suffices for the tree bracket
and for the active readings at every positive scale and every time. -/
theorem softQuartic_finite {c : Constants} {x : Realized c} {U V : Set (Shell 2)}
    (p : Packets x) (A : CollisionData) (d : Canonical.ActiveBands.Data) (h : Hard U V) :
    ∃ J : Finset ℕ, ∀ {u v : Sector 2}, supported U u → supported V v →
      (∀ k ∉ U, ∀ i, u k i = 0) → (∀ k ∉ V, ∀ j, v k j = 0) →
      bracketTree p u v = ∑ k ∈ J, entry p (softQuarticBand d c k) (symmetrize u) (symmetrize v) ∧
      ∀ a > (0 : ℝ), ∀ ϑ t,
        let f := fun n => active p ϑ (some (width d n)) (block d A c n 2 2)
          (labTimedSector t (rescalePacket a (symmetrize u)))
          (labTimedSector t (rescalePacket a (symmetrize v)))
        HasSum f (∑ k ∈ J, f (2*k+1)) := by
  have hPerm := hard_permutedShellSet h
  obtain ⟨N, hTail⟩ := softQuartic_tail p A d hPerm
  obtain ⟨_, _, e, _, _, he, _, hControl⟩ := scalar_hard_controls c hPerm
  let dist (z : Shell 2 × Shell 2) := pairDistance z.1 z.2 (fun _ => sc) (fun _ => sc)
  have hDist (z : Shell 2 × Shell 2) (hp : z.1 ∈ permutedShellSet U)
      (hq : z.2 ∈ permutedShellSet V) (heq : total z.1 = total z.2) : 4 * e ≤ dist z := by
    have hCtl := hControl z.1 hp z.2 hq (by rw [signedLegs_sum_eq, heq, sub_self])
    let r := (1 - pairCos z.1 z.2 (fun _ => sc) (fun _ => sc)) / 2
    calc
      4 * e ≤ 4 * (r * (1 - r)) := mul_le_mul_of_nonneg_left hCtl.2.2.2 (by norm_num)
      _ = dist z := by unfold r dist pairDistance; ring
  obtain ⟨_, L, _, _, hSupp⟩ := d.support
  have hDyad : Tendsto dyad atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLDyad : Tendsto (fun k => L * dyad k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDyad.const_mul L
  have he' : 0 < 4 * e := by positivity
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hLDyad.eventually_lt_const he')
  let J := Finset.range (max N (m + 1))
  have hIndex {k : ℕ} (hk : k ∉ J) : max N (m + 1) ≤ k :=
    le_of_not_gt fun hlt => hk (Finset.mem_range.mpr hlt)
  have hPart {z : Shell 2 × Shell 2} (hz : 4 * e ≤ dist z) :
      ∑ k ∈ J, (d.angular k (dist z) : ℂ) = 1 := by
    have hZero (k : ℕ) (hk : k ∉ J) : d.angular k (dist z) = 0 := by
      have hmk := (le_max_right N (m + 1)).trans (hIndex hk)
      by_contra hne
      have hUpper := ((hSupp k _ hne).2.resolve_left (by omega))
      exact (not_lt_of_ge (hz.trans hUpper)) (hm k (by omega))
    have hOne := (hasSum_sum_of_ne_finset_zero hZero).unique (d.sum_one _ (he'.trans_le hz))
    exact_mod_cast hOne
  have hSymm {P : Set (Shell 2)} {u : Sector 2} (hu : ∀ k ∉ P, ∀ i, u k i = 0) :
      ∀ k ∉ permutedShellSet P, ∀ i, symmetrize u k i = 0 := by
    intro k hk i
    have hZero (σ : Equiv.Perm (Fin 2)) : u (k ∘ σ) (i ∘ σ) = 0 :=
      hu _ (fun h => hk ⟨σ, h⟩) _
    simp only [symmetrize, hZero, Finset.sum_const_zero, zero_div]
  refine ⟨J, ?_⟩
  intro u v hu hv hu₀ hv₀
  have huPoint := hSymm hu₀
  have hvPoint := hSymm hv₀
  constructor
  · let μ := p.measure 2 2
    let G (z : Shell 2 × Shell 2) := contraction (treeEntry c) (symmetrize u) (symmetrize v) z / 2
    let H (k : ℕ) := contraction (softQuarticBand d c k) (symmetrize u) (symmetrize v)
    have hμ : Conservation μ := p.coarea 2 2 le_rfl le_rfl
    have hWeight : ∀ᵐ z ∂μ, ∀ k, H k z = (d.angular k (dist z) : ℂ) * G z := by
      filter_upwards [hμ.1] with z hz k
      have hFuture := ordinary_total_future_of_mass_pos z.1 hz.1.2
      simp only [H, G, softQuarticBand, contraction, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [pairDistance_eq_scalar hFuture hz.2.2 i j]
      dsimp only [dist]
      ring
    have hG : Integrable G μ := (hard_integrable hμ c h hu hv).1.div_const 2
    have hMeas : Measurable dist := measurable_const.sub ((measurable_pairCos _ _).pow_const 2)
    have hHInt (k : ℕ) : Integrable (H k) μ := by
      have hW : Measurable (fun z => (d.angular k (dist z) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((d.smooth k 0).continuous.measurable.comp hMeas)
      refine (hG.bdd_mul (c := 1) hW.aestronglyMeasurable (Eventually.of_forall fun z => ?_)).congr
        (hWeight.mono fun z hz => (hz k).symm)
      rw [Complex.norm_real, Real.norm_of_nonneg (d.nonneg _ _)]
      exact lowerClock_angular_le_one d _ _
    have hSumAE : G =ᵐ[μ] fun z => ∑ k ∈ J, H k z := by
      filter_upwards [hμ.1, hWeight] with z hz hw
      simp only [hw, ← Finset.sum_mul]
      by_cases hp : z.1 ∈ permutedShellSet U
      · by_cases hq : z.2 ∈ permutedShellSet V
        · rw [hPart (hDist z hp hq hz.2.2), one_mul]
        · simp [G, contraction, hvPoint _ hq]
      · simp [G, contraction, huPoint _ hp]
    calc
      bracketTree p u v = ∫ z, G z ∂μ := by
        have hNorm : Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ) = 2 := by norm_num
        simp only [bracketTree, hNorm, Complex.ofReal_ofNat, G, integral_div, μ]
      _ = ∫ z, ∑ k ∈ J, H k z ∂μ := integral_congr_ae hSumAE
      _ = _ := integral_finsetSum _ (fun k _ => hHInt k)
  · intro a ha ϑ t f
    let oddIndex : ℕ ↪ ℕ := ⟨fun k => 2*k+1, by
      intro i j hij
      change 2*i+1 = 2*j+1 at hij
      omega⟩
    have hZero (n : ℕ) (hn : n ∉ J.map oddIndex) : f n = 0 := by
      have hn' : n = 0 ∨ N ≤ n ∨ Even n := by
        by_cases hEven : Even n
        · exact Or.inr (Or.inr hEven)
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hEven
        have hk' : k ∉ J := by
          intro hMem
          apply hn
          exact Finset.mem_map.mpr ⟨k, hMem, hk.symm⟩
        have hKN := (le_max_left N (m + 1)).trans (hIndex hk')
        exact Or.inr (Or.inl (by omega))
      let X := rescalePacket a (symmetrize u)
      let Y := rescalePacket a (symmetrize v)
      have hw := (width_bounds d n).1
      have hLeft := hTail a ha n hn' huPoint hvPoint
        (SoftRadialFrom.lab hw.le t X) (SoftRadialFrom.timed ϑ hw t Y)
      have hRight := hTail a ha n hn' huPoint hvPoint
        (SoftRadialFrom.timed ϑ hw t X) (SoftRadialFrom.lab hw.le t Y)
      dsimp only [f, active, entry]
      rw [integral_congr_ae hLeft, integral_congr_ae hRight, integral_zero, sub_zero, zero_div]
    have hSeries : HasSum f (∑ n ∈ J.map oddIndex, f n) := hasSum_sum_of_ne_finset_zero hZero
    rw [Finset.sum_map] at hSeries
    exact hSeries

end QG.Scalar.Scattering
