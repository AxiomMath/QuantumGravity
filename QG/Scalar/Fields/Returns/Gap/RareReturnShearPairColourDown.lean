import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairColour

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private orderedRaise_adjoint_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private pairOutput_components physicalDown_phase physicalOpening_adjoint_one from
  QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairColour

variable {H : Hilbert}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
/-- The stopped physical colour realizes its one-particle return on an
odd pair in its tail vacuum and energy window. -/
theorem rareReturn_shearPair_matchedColourDown {N : ℕ} (C : WickVertexCubeFamily N)
    (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    {d : ℕ} (hd : 25 ≤ d) (hFirst : D.first = d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1 + (2 : ℝ)^(d+n)))
    (hJMatch : ∀ n, J n = D.stage ((2 : ℝ)^(d+n)))
    (hStage : ∀ n, D.firstStage ≤ D.stage ((2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N))
    (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1)
    (hCap : ∀ n a, cap n < a → F n a = 0) (hF₀ : ∀ n, F n 0 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    (j : Fin 2) (U : ℕ → ℕ → Op H)
    (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (Gt : Spectrum H)
    (hStone : Stone Gt V) (M k : ℕ) {v : H.E} (hvOdd : S.sign v = -v)
    (hvOcc : rareReturn_orderedOccupation S 2 v = v)
    (hvTail : wickVertexDyadic_colourTailVacuum S d J j.val M v = v)
    (hvEnergy : (S.fock c.hbar).energy.P (Iic ((2*C₁+1)*((k : ℝ)+1))) v = v) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let B (k : ℕ) := (2*C₁+1)*((k : ℝ)+1)
    let A (m k : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d j m,
      wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
        (U k n + (U k n).adjoint)
    let O (l : Fin 2) := rareReturn_ordered_physicalOpening S c cut D
      (wickVertexDyadic_colourBlockPrefix d l M)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    (∀ k n x y, ⟪x, U k n y⟫_ℂ =
      wickVertexDyadic_windowForm C c R D.rho (r n) (ℓ n) (I n) S (cap n) (F n) (B k) x y) →
    (∀ m (t : ℝ) (u : H.E), Tendsto
      (fun k => exp (((t : ℂ) * Complex.I) • A m k) u) atTop (𝓝 (W m t u))) →
    (∀ u : H.E, TendstoUniformly (fun m t => W m (-t/c.hbar) u) (fun t => V t u) atTop) →
      let y := (((-c.hbar⁻¹ : ℝ) : ℂ) • A M (k+1) v)
      Graph Gt.operator v y ∧
        rareReturn_orderedOccupation S 1 y =
          Complex.I • (rareReturn_orderedRaise S 1 (O j)).adjoint v ∧
        rareReturn_orderedOccupation S 1 y + rareReturn_orderedOccupation S 3 y = y := by
  intro r ℓ B A O hI hCover hU hW hV y
  have hρ : ContDiff ℝ ∞ D.rho := contDiff_infty.mpr D.smooth
  have hρ₀ (t : ℝ) (ht : t ≤ 1/4) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).1.not_ge ht
  have hρ₁ (t : ℝ) (ht : 1 ≤ t) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).2.not_ge ht
  obtain ⟨U', hU', W', V', G', hW', _, _, hPhase', _, hV', _, hGraphs'⟩ :=
    wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd J hJ I cap F hF hCap hC₁ hC₂ j
      hI hCover
  have hUU : U' = U := by
    funext k n
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℂ
    intro x
    exact (hU' k n x z).trans (hU k n x z).symm
  subst U'
  have hWW (m : ℕ) (t : ℝ) (u : H.E) : W m t u = W' m t u :=
    tendsto_nhds_unique (hW m t u) (hW' m t u)
  have hVV (t : ℝ) (u : H.E) : V t u = V' t u := by
    refine tendsto_nhds_unique ((hV u).tendsto_at t) (((hV' u).tendsto_at t).congr ?_)
    exact fun m => (hWW m (-t/c.hbar) u).symm
  obtain ⟨Gt', hStone', hSigned'⟩ := rareReturn_physicalColour_signedStone c G' V' hPhase'
  have hScale (n : ℕ) : cutDyad D.first n = r n := by simp [r, cutDyad, hFirst, Nat.add_comm]
  have hWidth (n : ℕ) : gapStageWidth D (cutDyad D.first n) = ℓ n := by
    rw [hScale]
    exact congrArg wickVertexDyadicStageLength (hJMatch n).symm
  have hWidthAt (n : ℕ) : gapStageWidth D (r n) = ℓ n := hScale n ▸ hWidth n
  have hB (k : ℕ) : 2*c.hbar ≤ B k := by
    have hK : 0 < 2*C₁+1 := by linarith [c.quantum]
    have hk : 1 ≤ (k : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ ≤ 2*C₁+1 := by linarith [c.quantum]
      _ ≤ _ := by simpa only [mul_one, B] using mul_le_mul_of_nonneg_left hk hK.le
  have hGraph : Graph Gt'.operator v y :=
    hSigned' v _ (hGraphs' M k v hvTail hvEnergy)
  refine ⟨?_, ?_, ?_⟩
  · have hDeriv := (hStone'.2 v y).mpr hGraph
    apply (hStone.2 v y).mp
    simpa only [hVV] using hDeriv
  · let P := rareReturn_orderedOccupation S 1
    let z : ℂ := Complex.I * (c.hbar : ℂ)
    let Mₙ (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
      (U (k+1) n + (U (k+1) n).adjoint)
    let Oₙ := rareReturn_ordered_physicalOpeningShell S c cut D
    let L := wickVertexDyadic_colourBlockPrefix d j M
    have hShell (n : ℕ) : P (Mₙ n v) = (z • Oₙ n).adjoint v := by
      have hLen : 1 ≤ ℓ n := by
        have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hJ n).1])
        have hLog' := Real.log_nonneg (show 1 ≤ 1 + Real.log (J n) by linarith)
        change 1 ≤ 2 + Real.log (1 + Real.log (J n))
        linarith
      have hOut : 2*c.hbar/r n ≤ B (k+1) :=
        (div_le_self (mul_nonneg (by norm_num) c.quantum.le) (one_le_pow₀ (by norm_num))).trans (hB (k+1))
      have hEval := rareReturn_reachedPair_matchedShell_down C S c cut D n R hR
        ((hScale n).symm ▸ hStage n) ((hWidth n).symm ▸ hLen) (I n)
        (by simpa only [hScale, hWidthAt] using hI n)
        (by simpa only [hScale, hWidthAt] using hCover n) (cap n) (F n) (hF n) (hCap n)
        (hF₀ n) hC₁ hC₂ (by simpa only [hScale] using hOut) (U (k+1) n)
        (by simpa only [hScale, hWidthAt] using hU (k+1) n) v hvOdd
      dsimp only at hEval
      simpa only [hScale, P, Mₙ, z, Oₙ, countNumberSector, rareReturn_orderedOccupation] using hEval
    have hPrefix : P (A M (k+1) v) = (z • O j).adjoint v := by
      change P ((∑ n ∈ L, Mₙ n) v) = (z • ∑ n ∈ L, Oₙ n).adjoint v
      rw [Finset.smul_sum, map_sum, sum_apply, sum_apply, map_sum]
      exact Finset.sum_congr rfl fun n _ => hShell n
    rw [show y = (((-c.hbar⁻¹ : ℝ) : ℂ) • A M (k+1) v) from rfl,
      map_smul, hPrefix, map_smulₛₗ, smul_apply, physicalDown_phase,
      orderedRaise_adjoint_apply, hvOcc]
    change Complex.I • (O j).adjoint v = Complex.I • P ((O j).adjoint v)
    rw [physicalOpening_adjoint_one]
  · apply pairOutput_components S
    intro m hm₁ hm₃
    have hNonadj : ¬∃ p : ℕ, (m = 2+p ∧ 2 = 1+p) ∨ (m = 1+p ∧ 2 = 2+p) := by
      rintro ⟨p, hp | hp⟩ <;> omega
    let L := wickVertexDyadic_colourBlockPrefix d j M
    let Mₙ (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
      (U (k+1) n + (U (k+1) n).adjoint)
    have hShell (n : ℕ) : rareReturn_orderedOccupation S m (Mₙ n v) = 0 := by
      have hZero := DFunLike.congr_fun
        (wickVertexDyadic_projectedWindow_nonadjacent C c R D.rho (r n) (ℓ n) (I n)
          S (cap n) (F n) (B (k+1)) (C₁/r n) (C₂/(r n)^2) (U (k+1) n) (hU (k+1) n) hNonadj) v
      change rareReturn_orderedOccupation S m (Mₙ n (rareReturn_orderedOccupation S 2 v)) = 0 at hZero
      rwa [hvOcc] at hZero
    change rareReturn_orderedOccupation S m
      (((-c.hbar⁻¹ : ℝ) : ℂ) • (∑ n ∈ L, Mₙ n) v) = 0
    rw [map_smul, sum_apply, map_sum, Finset.sum_eq_zero (fun n _ => hShell n), smul_zero]

end QG.Scalar.Fields
