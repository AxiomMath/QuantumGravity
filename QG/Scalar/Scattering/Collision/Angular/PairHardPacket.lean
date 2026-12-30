import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.Collision.Angular.PairHardTensor

/-! Hard packet pairings for the conserving two-body coarea measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

set_option maxHeartbeats 250000 in
/-- The exact two-body conserving lift has the hard tree as its leading
coefficient, uniformly for supported ordered L² packets. -/
theorem pair_lifted_hard {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
      ‖lifted p (prescribedBlock A c false) 2 2 0 (p.trial a u) (p.trial a v) -
        a ^ 2 * bracketTree p u v‖ ≤
        C * a ^ 4 * (1 + |Real.log a|) ^ (2 : ℕ) *
        normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨D, hD, hcontraction⟩ := pairHard_contraction_bound p h
  obtain ⟨B, hB, hpoint⟩ := pairKernel_hard A c hcharge (hard_permutedShellSet h)
  refine ⟨D * B, mul_nonneg hD hB, ?_⟩
  filter_upwards [hpoint, self_mem_nhdsWithin] with a hap ha u v hu hv
  have ha' : 0 < a := ha
  obtain ⟨hou, hov⟩ := hard_cartesian c h hu hv
  let M : KernelRS 2 2 := fun k l => pairKernel A c false (a • k) (a • l)
  let T : KernelRS 2 2 := fun k l i j => treeEntry c (a • k) (a • l) i j / 2
  let E : KernelRS 2 2 := fun k l i j => M k l i j - T k l i j
  let μ := p.measure 2 2
  let U := symmetrize u
  let V := symmetrize v
  let S := a^4 * (1 + |Real.log a|)^ (2 : ℕ)
  let e (z : Shell 2 × Shell 2) : Shell 2 × Shell 2 := (a • z.1, a • z.2)
  have hscale : Measurable e :=
    ((measurable_const_smul a).comp measurable_fst).prodMk
      ((measurable_const_smul a).comp measurable_snd)
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j) := by
    change Measurable ((fun z : Shell 2 × Shell 2 => pairKernel A c false z.1 z.2 i j) ∘ e)
    exact (measurable_pairKernel A c false i j).comp hscale
  have ht (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => T z.1 z.2 i j) := by
    change Measurable (fun z => ((fun k : Shell 2 × Shell 2 => treeEntry c k.1 k.2 i j) ∘ e) z / 2)
    exact ((measurable_treeEntry c i j).comp hscale).div_const 2
  have he (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => E z.1 z.2 i j) :=
    (hm i j).sub (ht i j)
  have hb : ∀ k ∈ permutedShellSet P, ∀ l ∈ permutedShellSet Q, total k = total l →
      ∀ i j, ‖E k l i j‖ ≤ B * S := by
    intro k hk l hl htot i j
    have hh := hap k hk l hl (by rw [signedLegs_sum_eq, htot, sub_self]) i j
    simpa only [E, M, T, S, mul_assoc] using hh
  obtain ⟨heInt, heBound⟩ := hcontraction E (B*S) (by dsimp only [S]; positivity) he hb u v hu hv
  have hTpoint (z : Shell 2 × Shell 2) :
      contraction T U V z = (((a^2 : ℝ) : ℂ) / 2) * contraction (treeEntry c) U V z := by
    simp only [T, contraction, treeEntry_dilate c a ha', Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hTInt : Integrable (contraction T U V) μ :=
    (((hard_integrable (p.coarea 2 2 (by decide) (by decide)) c h hu hv).1).const_mul
      (((a^2 : ℝ) : ℂ) / 2)).congr (ae_of_all μ fun z => (hTpoint z).symm)
  have hDpoint (z : Shell 2 × Shell 2) : contraction E U V z =
      contraction M U V z - contraction T U V z := by
    simp only [E, contraction, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hMInt : Integrable (contraction M U V) μ :=
    (heInt.add hTInt).congr (ae_of_all _ fun z => by
      change contraction E U V z + contraction T U V z = contraction M U V z
      rw [hDpoint, sub_add_cancel])
  have hlift : lifted p (prescribedBlock A c false) 2 2 0 (p.trial a u) (p.trial a v) =
      ∫ z, contraction M U V z ∂μ := by
    change lifted p (prescribedBlock A c false) 2 2 0
      (p.inject 2 (rescalePacket a u)) (p.inject 2 (rescalePacket a v)) = _
    rw [lifted_no_spectators p _ (by decide) (by decide)
      (ordered_rescale c a ha' u hou) (ordered_rescale c a ha' v hov)]
    exact pairHard_contraction_rescale p (pairKernel A c false) a ha' u v
  have htree : (∫ z, contraction T U V z ∂μ) = (a^2 : ℝ) * bracketTree p u v := by
    rw [integral_congr_ae (ae_of_all _ hTpoint), integral_const_mul, bracketTree]
    have hnorm : Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ) = 2 := by norm_num
    simp only [hnorm, Complex.ofReal_ofNat]
    ring
  rw [hlift, ← Complex.ofReal_pow, ← htree, ← integral_sub hMInt hTInt, integral_congr_ae (ae_of_all _ fun z => (hDpoint z).symm)]
  exact heBound.trans_eq (by dsimp only [S]; ring)

end QG.Scalar.Scattering
