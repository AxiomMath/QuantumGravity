import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairUpSymmetry
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairColour

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private reachedPair reachedPair_eq from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairWindows
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private physicalShearLift_eq from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearRows

variable {H : Hilbert}

private theorem canonicalUp_sum (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (L : Finset ℕ) (v : H.E) :
    rareReturn_ordered_physicalTwoThree S c cut D L v =
      ∑ n ∈ L, rareReturn_ordered_physicalTwoThree S c cut D {n} v := by
  simp only [physicalShearLift_eq, Finset.sum_singleton, rareReturn_ordered_physicalLift,
    sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- The full signed graph on a reached pair for the original colour group,
conditional on covariance of the canonical unsigned upward shell. The graph
uses the same colour prefix, spectral windows and retained spectator as the
downward action. -/
theorem rareReturn_reachedPair_matchedColour_of_covariance {N : ℕ}
    (C : WickVertexCubeFamily N) (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (R : WickShellRamp) (hR : R.μ = cut.mu)
    {d : ℕ} (hd : 25 ≤ d) (hFirst : D.first = d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1 + (2 : ℝ)^(d+n)))
    (hJMatch : ∀ n, J n = D.stage ((2 : ℝ)^(d+n)))
    (hStage : ∀ n, D.firstStage ≤ D.stage ((2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N))
    (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1)
    (hCap : ∀ n a, cap n < a → F n a = 0) (hF₀ : ∀ n, F n 0 = 1)
    (hF₁ : ∀ n, F n 1 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {i j : Fin 2} (hij : i ≤ j) (U : ℕ → ℕ → Op H)
    (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (Gt : Spectrum H)
    (hStone : Stone Gt V) {M : ℕ} (hEven : M % 2 = 0)
    {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let B (k : ℕ) := (2*C₁+1)*((k : ℝ)+1)
    let L := wickVertexDyadic_colourBlockPrefix d j M
    let O (l : Fin 2) := rareReturn_ordered_physicalOpening S c cut D
      (wickVertexDyadic_colourBlockPrefix d l M)
    let v := rareReturn_orderedRaise S 1 (O i) a
    let T (n : ℕ) := rareReturn_ordered_physicalTwoThree S c cut D {n}
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    (∀ k n x y, ⟪x, U k n y⟫_ℂ =
      wickVertexDyadic_windowForm C c R D.rho (r n) (ℓ n) (I n) S (cap n) (F n) (B k) x y) →
    (∀ m (t : ℝ) (u : H.E), Tendsto
      (fun k => exp (((t : ℂ) * Complex.I) •
        (∑ n ∈ wickVertexDyadic_colourBlockPrefix d j m,
          wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
            (U k n + (U k n).adjoint))) u) atTop (𝓝 (W m t u))) →
    (∀ u : H.E, TendstoUniformly (fun m t => W m (-t/c.hbar) u) (fun t => V t u) atTop) →
    (∀ n ∈ L, ∀ (g : Rotation) x, S.sign x = -x →
      T n (wickVertexDyadic_physicalRotation S g x) =
        wickVertexDyadic_physicalRotation S g (T n x)) →
    (∀ n ∈ L, T n (S.mate v) = S.mate (T n v)) →
    Graph Gt.operator v (rareReturn_ordered_physicalSignedLow S ((-Complex.I) • O j)
      ((-Complex.I) • rareReturn_ordered_physicalTwoThree S c cut D L) v) := by
  intro r ℓ B L O v T hI hCover hU hW hV hRot hMate
  let P := rareReturn_orderedOccupation S 3
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  let A (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (U 1 n + (U 1 n).adjoint)
  let y := (((-c.hbar⁻¹ : ℝ) : ℂ) • (∑ n ∈ L, A n)) v
  have hScale (n : ℕ) : cutDyad D.first n = r n := by
    simp [r, cutDyad, hFirst, Nat.add_comm]
  have hWidth (n : ℕ) : gapStageWidth D (cutDyad D.first n) = ℓ n := by
    rw [hScale]
    exact congrArg wickVertexDyadicStageLength (hJMatch n).symm
  have hWidthAt (n : ℕ) : gapStageWidth D (r n) = ℓ n := hScale n ▸ hWidth n
  have hvOdd : S.sign v = -v := rareReturn_reachedPair_odd S c cut D _ ha
  have hvOcc : rareReturn_orderedOccupation S 2 v = v := by
    change rareReturn_orderedOccupation S 2 (reachedPair S c cut D _ a) =
      reachedPair S c cut D _ a
    rw [reachedPair_eq S c cut D _ ha]
    exact rareReturn_ordered_physical_pure S 2
      (fun _ hm => rareReturn_ordered_physicalOpening_pure S c cut D _ a hm)
  have hvClip : (S.fock c.hbar).energy.P (Iic (2*c.hbar)) v = v :=
    (rareReturn_reachedPair_colourWindows S c cut D hd hFirst hEven J hJ hWidth hij ha le_rfl).2
  have hShell (n : ℕ) (hn : n ∈ L) : P (A n v) = z • T n v := by
    have hLen : 1 ≤ ℓ n := by
      have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hJ n).1])
      have hLog' := Real.log_nonneg (show 1 ≤ 1 + Real.log (J n) by linarith)
      change 1 ≤ 2 + Real.log (1 + Real.log (J n))
      linarith
    have hBudget : 2*c.hbar + 2*c.hbar/cutDyad D.first n ≤ B 1 := by
      have hDiv : 2*c.hbar/cutDyad D.first n ≤ 2*c.hbar := by
        rw [hScale n]
        exact div_le_self (mul_nonneg (by norm_num) c.quantum.le)
          (one_le_pow₀ (by norm_num))
      simp only [B, Nat.cast_one]
      linarith [c.quantum]
    have hEval := rareReturn_reachedPair_matchedShell_up_of_covariance C S c cut D n R hR
      ((hScale n).symm ▸ hStage n) ((hWidth n).symm ▸ hLen) (I n)
      (by simpa only [hScale, hWidthAt] using hI n)
      (by simpa only [hScale, hWidthAt] using hCover n) (cap n) (F n) (hF n) (hCap n)
      (hF₀ n) (hF₁ n) hC₁ hC₂ (mul_nonneg (by norm_num) c.quantum.le) hBudget (U 1 n)
      (by simpa only [hScale, hWidthAt] using hU 1 n) v hvOdd hvOcc hvClip
      (hRot n hn) (hMate n hn)
    simpa only [hScale, P, A, z, T] using hEval
  have hPrefix : P ((∑ n ∈ L, A n) v) = z • rareReturn_ordered_physicalTwoThree S c cut D L v := by
    rw [sum_apply, map_sum, canonicalUp_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl hShell
  have hPure : P (rareReturn_ordered_physicalTwoThree S c cut D L v) =
      rareReturn_ordered_physicalTwoThree S c cut D L v := by
    rw [canonicalUp_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ => rareReturn_ordered_physical_pure S 3
      (rareReturn_reachedPair_canonicalUp_wave S c cut D n v).2
  have hPhase : ((-c.hbar⁻¹ : ℝ) : ℂ) * z = -Complex.I := by
    have hc : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    dsimp only [z]
    push_cast
    field_simp [hc]
  have hUp : P y = (-Complex.I) •
      rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalTwoThree S c cut D L) v := by
    change P (((-c.hbar⁻¹ : ℝ) : ℂ) • ((∑ n ∈ L, A n) v)) = _
    rw [map_smul, hPrefix, smul_smul, hPhase, orderedRaise_apply, hvOcc]
    change _ = (-Complex.I) • P (rareReturn_ordered_physicalTwoThree S c cut D L v)
    rw [hPure]
  obtain ⟨hGraph, hDown, hSum⟩ := rareReturn_reachedPair_matchedColourDown C S c cut D R hR
    hd hFirst J hJ hJMatch hStage I cap F hF hCap hF₀ hC₁ hC₂
    hij U W V Gt hStone hEven ha hI hCover hU hW hV 0
  exact rareReturn_reachedPair_installed_of_up S Gt (O j)
    (rareReturn_ordered_physicalTwoThree S c cut D L) hvOcc hGraph hDown hUp hSum

end QG.Scalar.Fields
