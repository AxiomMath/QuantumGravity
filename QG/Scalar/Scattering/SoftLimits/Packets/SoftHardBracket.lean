import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormed
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPairDisintegrate
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals
import QG.Scalar.Scattering.PhaseSpace.SpectatorSupport

/-! The outgoing hard tree section realizes the undilated conserving bracket. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

private theorem softHardBracket_angular_contraction (c : Constants) (u v : Sector 2)
    (q : Shell 2) (n : Angle) :
    contraction (treeEntry c) (symmetrize u) (symmetrize v)
      (boostedRestPair (total q) n, q) / 2 =
      ∑ j, conj (symmetrize v q j) * softTreeKernel c u q j n := by
  unfold contraction softTreeKernel
  simp only [Finset.mul_sum]
  rw [Finset.sum_div, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The physical outgoing section has exactly the conserving tree matrix
element, with the undilated two-pair factorial normalization. -/
theorem softHardOutput_bracket {c : Constants} {x : Realized c} (p : Packets x)
    {U V : Set (Shell 2)} {F : Set (Sector 2)} (hUV : Hard U V) (hF : SmoothPackets c F U)
    {u : Sector 2} (hu : u ∈ F) {v : Sector 2} (hv : supported V v) :
    ⟪p.inject 2 v, p.inject 2 (softHardOutput c V u)⟫_ℂ = bracketTree p u v := by
  let w := softHardOutput c V u
  let f (z : Shell 2 × Shell 2) :=
    contraction (treeEntry c) (symmetrize u) (symmetrize v) z / 2
  let g (q : Shell 2) := (onShell q : ℂ) * ∑ j, conj (symmetrize v q j) * w q j
  have hu' := (hF.1 u hu).1
  have hvo := (hard_cartesian c hUV hu' hv).2
  have hwo := (softHardOutput_ordered hUV hF hu).2
  have hws : symmetrize w = w := softHard_output_symmetrize c V u
  have hUV' := softHard_enclosure hUV
  have hV' : permutedShellSet V ⊆ pairTimelike := by
    obtain ⟨δ, hδ, _, hlegs, _⟩ := hUV'.2.2
    intro q hq
    obtain ⟨hn, hm⟩ := hlegs q hq
    exact future_total_of_massShell (p := q)
      ⟨fun j => norm_pos_iff.mp (hδ.trans_le (hn j)), hδ.trans_le hm⟩
  have hfi : Integrable f (p.measure 2 2) :=
    (hard_integrable (p.coarea 2 2 (by decide) (by decide)) c hUV hu' hv).1.div_const 2
  have hbr : bracketTree p u v = ∫ z, f z ∂p.measure 2 2 := by
    unfold bracketTree f
    rw [integral_div]
    have hs : Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hs]
    norm_num
  have hg : (∫ q in pairTimelike, g q) = ∫ q, g q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      have hw : w q = 0 := indicator_of_notMem (mt (@hV' q) hq) _
      simp [g, hw]
  change ⟪p.inject 2 v, p.inject 2 w⟫_ℂ = _
  rw [inject_inner p hvo hwo, ← fastTimed_cartesian_symmetrize, ← fastTimed_cartesian_symmetrize,
    hws, ← (softBand_pairing_exact c (symmetrize v) w).1, hbr, softPair_integral p hfi]
  change (∫ q, g q) = _
  rw [← hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := pairTimelike) (symmetrize_support hv)] with q hq
  by_cases hmem : q ∈ permutedShellSet V
  · have hw : w q = softHardSection c u q := indicator_of_mem hmem _
    have hterm (j : Spins 2) :
        Integrable (fun n => conj (symmetrize v q j) * softTreeKernel c u q j n) phaseTwo :=
      (softTreeKernel_integrable hUV' hF hu hmem j).const_mul _
    have heq : (∫ n, f (boostedRestPair (total q) n, q) ∂phaseTwo) =
        ∑ j, conj (symmetrize v q j) * softHardSection c u q j := by
      simp only [f, softHardBracket_angular_contraction]
      rw [integral_finsetSum _ (fun j _ => hterm j)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    dsimp only [g]
    rw [hw, heq]
  · have hz : symmetrize v q = 0 := by
      by_contra hne
      exact hmem (hq hne)
    simp [g, f, contraction, hz]

end QG.Scalar.Scattering
