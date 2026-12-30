import QG.Scalar.Scattering.Trees.Vertices.CrossingPackets
import QG.Scalar.Scattering.SoftLimits.Packets.LocalHard
import QG.Scalar.Scattering.Trees.Vertices.Bracket

/-! A regular conserving crossing with nonzero tree entry has a nonzero normalized packet bracket. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate ComplexOrder

namespace QG.Scalar.Scattering

open ScalarModel

private theorem crossing_support_smul {n : ℕ} {P : Set (Shell n)} {u : Sector n}
    (hu : supported P u) (a : ℂ) : supported P (a • u) := by
  refine ⟨⟨fun i => (hu.1.1 i).const_smul a,
    hu.1.2.mono fun k hk i j => Boson.screen_smul a (hk i j)⟩,
    hu.2.mono fun k hk hOff => ?_⟩
  simp only [Pi.smul_apply, hk hOff, smul_zero]

private theorem crossing_contraction_smul {r s : ℕ} (K : KernelRS r s)
    (u : Sector r) (v : Sector s) (a : ℂ) (z : Shell r × Shell s) :
    contraction K (a • u) v z = a * contraction K u v z := by
  simp only [contraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

private theorem crossing_bracket_smul {c : Constants} {x : Realized c} (p : Packets x)
    {r s : ℕ} (u : Sector r) (v : Sector s) (a : ℂ) :
    bracketTree p (a • u) v = a * bracketTree p u v := by
  have hSym : symmetrize (a • u) = a • symmetrize u := by
    funext k i
    simp only [symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  simp only [bracketTree, hSym, crossing_contraction_smul, integral_const_mul, mul_div_assoc]

/-- A nonzero mixed entry on regular conserving momenta gives a nonzero tree bracket
between normalized packets with the prescribed incoming mixed support. -/
theorem crossing_bracket {c : Constants} {x : Realized c} (p : Packets x)
    (k : Shell 2) (l : Shell 3) (hk : Function.Injective k) (hl : Function.Injective l)
    (hr : (k, l) ∈ treeRegular 2 3) (hc : total k = total l) (i : Spins 2) (j : Spins 3)
    (hi : mixedPair i) (ht : treeEntry c k l i j ≠ 0) :
    ∃ (P : Set (Shell 2)) (Q : Set (Shell 3)) (u : Sector 2) (v : Sector 3),
      Hard P Q ∧ supported P u ∧ supported Q v ∧
      (∀ᵐ z ∂volume, ∀ a, ¬ mixedPair a → u z a = 0) ∧
      ‖p.inject 2 u‖ = 1 ∧ ‖p.inject 3 v‖ = 1 ∧ bracketTree p u v ≠ 0 := by
  let E (z : Shell 2 × Shell 3) := treeEntry c z.1 z.2 i j
  have hReal (z : Shell 2 × Shell 3) : ((E z).re : ℂ) = E z :=
    Complex.conj_eq_iff_re.mp (treeEntry_real c z.1 z.2 i j)
  have hNe : (E (k, l)).re ≠ 0 := by
    intro hz
    apply ht
    change E (k, l) = 0
    rw [← hReal (k, l), hz, Complex.ofReal_zero]
  obtain ⟨σ, hSign⟩ : ∃ σ : ℝ, 0 < σ * (E (k, l)).re := by
    rcases lt_or_gt_of_ne hNe with hNeg | hPos
    · exact ⟨-1, by simpa only [neg_one_mul] using neg_pos.mpr hNeg⟩
    · exact ⟨1, by simpa only [one_mul] using hPos⟩
  have hCont : ContinuousAt (fun z => σ * (E z).re) (k, l) :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (smooth_treeEntry c i j (k, l) hr.1.1 hr.2.1.1 hr.2.2).continuousAt)
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.mp (hCont.eventually (lt_mem_nhds hSign))
  have hRadius : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧
      Hard (Metric.closedBall k δ) (Metric.closedBall l δ) ∧
      ∀ z ∈ Metric.closedBall k δ ×ˢ Metric.closedBall l δ, 0 < σ * (E z).re := by
    filter_upwards [Ioo_mem_nhdsGT hε, hard_near k l hr.1 hr.2.1 hr.2.2] with δ hδ hHard
    refine ⟨hδ.1, hHard, fun z hz => hBall ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_closedBall.mp hz.1).trans_lt hδ.2,
      (Metric.mem_closedBall.mp hz.2).trans_lt hδ.2⟩
  obtain ⟨δ, hδ, hHard, hNear⟩ := hRadius.exists
  obtain ⟨u, v, hu, hv, hcu, hcv, hMixed, hNu, hNv, B, hBc, hB⟩ :=
    crossing_packets p k l hk hl i j hi ht δ hδ hHard
  have hSignedEntry (z : Shell 2 × Shell 3)
      (hz : z ∈ Metric.closedBall k δ ×ˢ Metric.closedBall l δ) : 0 < (σ : ℂ) * E z := by
    rw [← hReal z, ← Complex.ofReal_mul]
    exact Complex.pos_iff.mpr ⟨hNear z hz, rfl⟩
  have hSigned (z : Shell 2 × Shell 3)
      (hz : z ∈ Metric.closedBall k δ ×ˢ Metric.closedBall l δ) :
      contraction (treeEntry c) ((σ : ℂ) • u) v z = (B z : ℂ) * ((σ : ℂ) * E z) := by
    rw [crossing_contraction_smul, (hB z hz).2]
    exact mul_left_comm _ _ _
  have hCenter : (k, l) ∈ Metric.closedBall k δ ×ˢ Metric.closedBall l δ :=
    ⟨Metric.mem_closedBall_self hδ.le, Metric.mem_closedBall_self hδ.le⟩
  have hPos : 0 < bracketTree p ((σ : ℂ) • u) v := by
    refine bracketTree_pos p le_rfl (by decide) hHard (crossing_support_smul hu _) hv
      (fun i => continuous_const.mul (hcu i)) hcv ?_ (k, l) hc ?_
    · intro z hz
      rw [hSigned z hz]
      exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(hB z hz).1, rfl⟩) (hSignedEntry z hz).le
    · rw [hSigned (k, l) hCenter]
      exact mul_pos (Complex.pos_iff.mpr ⟨hBc, rfl⟩) (hSignedEntry (k, l) hCenter)
  refine ⟨_, _, u, v, hHard, hu, hv, hMixed, hNu, hNv, fun hZero => (ne_of_gt hPos) ?_⟩
  rw [crossing_bracket_smul, hZero, mul_zero]

end QG.Scalar.Scattering
