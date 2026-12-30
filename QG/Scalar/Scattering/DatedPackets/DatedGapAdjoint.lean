import QG.Scalar.Scattering.DatedPackets.DatedGapProjected
import QG.Scalar.Scattering.DatedPackets.DatedGapOpening
import QG.Scalar.Scattering.DatedPackets.DatedGapSum

/-! Read the signed adjoint on low pairs by summing the literal
one-to-two matrix. The parent test is unrestricted in energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {Z : Unitary x.H x.H}
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

open private datedGap_colourBlockPrefix from QG.Scalar.Scattering.DatedPackets.DatedGapOpening
open private colourPrefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum

private theorem datedGap_single_pair (p : Packets x) (h : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hF : x.F = S.fock c.hbar) {V : ℕ → Op x.H}
    (hV : w.DatedWindow C (ramp c) (profile c) S V) (n : ℕ)
    {u : x.H.E} (hu : orderedCount S 1 u = u) (v : x.H.E) :
    ((Complex.I / (c.hbar : ℂ)) * ⟪u,w.datedShell S V n v⟫_ℂ) =
      ⟪datedGapDaughters p S (lateShear c).cut (datedGapCut c W j₀ w.d) n u,v⟫_ℂ := by
  have hAdj : IsSelfAdjoint (w.datedShell S V n) := by
    apply wickVertexDyadic_projectedShell_selfAdjoint
    change star (V n + star (V n)) = V n + star (V n)
    rw [star_add, star_star, add_comm]
  have hSymm : (w.datedShell S V n).adjoint = w.datedShell S V n := hAdj.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_left, hSymm, datedGap_projected p h hd hF hV n hu,
    inner_smul_left, map_mul, Complex.conj_I, Complex.conj_ofReal, ← mul_assoc]
  have hh := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
    div_self hh, one_mul]

private theorem datedGap_prefix_partition (D : RareGapCut) (M : ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ colourPrefix D 0 M, F n + ∑ n ∈ colourPrefix D 1 M, F n =
      ∑ n ∈ Finset.range M, F n := by
  have h : colourPrefix D 1 M =
      (Finset.range M).filter (fun n => ¬rareReturn_gapColour D n = 0) := by
    unfold colourPrefix
    apply Finset.filter_congr
    intro n _
    have hn : rareReturn_gapColour D n < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [h]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- The two colours combine into an ordinary dyadic prefix. Use the
decreasing block on the pair input to avoid any cutoff on the parent test. -/
theorem DatedGapSum.adjoint (p : Packets x) {b : ℕ} {E : ℝ} {B : Op x.H}
    (hB : DatedGapSum x S Γ b E B) (hE : 0 < E) (hd : 25 ≤ w.d)
    (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i)) :
    ∃ e > (0 : ℝ), ∀ v, orderedCount S 2 v = v → boundedEnergy x e v →
      ∀ u, orderedCount S 1 u = u →
        Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M^2 - w.d),
          ⟪datedGapDaughters p S (lateShear c).cut (datedGapCut c W j₀ w.d) n u,v⟫_ℂ)
          atTop (𝓝 ⟪u,B.adjoint v⟫_ℂ) := by
  obtain ⟨L,hL,h₀,h₁⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hLimit 0 2).and (hLimit 1 2))).exists
  let R := c.hbar * (1/L)
  have hR : 0 < R := mul_pos c.quantum (by positivity)
  refine ⟨min E R,lt_min hE hR,?_⟩
  intro v hv he u hu
  have hlow := orderedLow_of_count S le_rfl hv
  have hsmall := boundedEnergy_mono (min_le_right E R) he
  have hE' := boundedEnergy_mono (min_le_left E R) he
  have hdown := hB.down 0 (Nat.zero_le _) v hE' hv
  rw [datedGap_block_zero_adjoint, hv] at hdown
  have hinner (z : x.H.E) : ⟪u,orderedCount S 1 z⟫_ℂ = ⟪u,z⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, orderedCount_adjoint, hu]
  have hEq : ⟪u,B.adjoint v⟫_ℂ = (Complex.I / (c.hbar : ℂ)) *
      ⟪u,datedColourApply (Γ 0) v + datedColourApply (Γ 1) v⟫_ℂ := by
    calc
      _ = -⟪u,B v⟫_ℂ := by
        rw [← hinner (B v), hdown, inner_neg_right, neg_neg, hinner]
      _ = _ := by
        rw [hB.eval v (orderedLow_mono S (by omega) hlow) hE', inner_smul_right, neg_div,
          neg_mul, neg_neg]
  rw [hEq]
  have ht := ((h₀ v hlow hsmall).add (h₁ v hlow hsmall))
  refine (((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) ht).const_mul
    (Complex.I / (c.hbar : ℂ))).congr' ?_
  refine Eventually.of_forall fun M => ?_
  let D := datedGapCut c W j₀ w.d
  let F (n : ℕ) := ⟪datedGapDaughters p S (lateShear c).cut D n u,v⟫_ℂ
  have hpart (i : Fin 2) :
      (Complex.I / (c.hbar : ℂ)) *
        ⟪u,(∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,w.datedShell S (U i) n) v⟫_ℂ =
      ∑ n ∈ colourPrefix D i.val (M^2-w.d), F n := by
    rw [sum_apply, inner_sum, Finset.mul_sum, datedGap_colourBlockPrefix c W j₀ w.d i M]
    exact Finset.sum_congr rfl fun n _ => datedGap_single_pair p h hd hF (hU i) n hu v
  dsimp only
  rw [inner_add_right, mul_add, hpart 0, hpart 1]
  exact datedGap_prefix_partition D _ F

end QG.Scalar.Scattering
