import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleColour

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private closingSingle_tailFixed closingSingle_energyFixed from
  QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private openingStone_phase from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleColour

variable {H : Hilbert}

set_option maxHeartbeats 950000 in
/-- The actual scalar graph already stabilizes at any boundary satisfying
the physical tail clearance. The energy index may be chosen independently. -/
theorem rareReturn_closingSingle_colourGraph_at_clearance {N : ℕ} (C : WickVertexCubeFamily N)
    (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    {d : ℕ} (hd : 25 ≤ d) (hFirst : D.first = d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1 + (2 : ℝ)^(d+n)))
    (hJMatch : ∀ n, J n = D.stage ((2 : ℝ)^(d+n)))
    (hStage : ∀ n, D.firstStage ≤ D.stage ((2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N))
    (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1)
    (hCap : ∀ n a, cap n < a → F n a = 0) (hF₀ : ∀ n, F n 0 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂) (i : Fin 2) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let Bcut (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∃ U : ℕ → ℕ → Op H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R D.rho (r n) (ℓ n) (I n) S (cap n) (F n) (Bcut j) u v) ∧
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
        wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U j n + (U j n).adjoint)
      let O (M : ℕ) := rareReturn_ordered_physicalOpening S c cut D
        (wickVertexDyadic_colourBlockPrefix d i M)
      ∃ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (Gt : Spectrum H),
        (∀ M (t : ℝ) (u : H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) ∧
        (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) ∧
        Stone Gt V ∧
        ∀ {b B : ℝ} (M : ℕ), 6/(2 : ℝ)^M < b →
          ∀ {a : H.E}, (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
          isScalarSingleWave (S.wave 1 a) →
          (∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ∈ Icc b B) →
          Graph Gt.operator a ((-Complex.I) • O M a) := by
  intro r ℓ Bcut hI hCover
  let E := (S.fock c.hbar).energy
  have hρ : ContDiff ℝ ∞ D.rho := contDiff_infty.mpr D.smooth
  have hρ₀ (t : ℝ) (ht : t ≤ 1/4) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).1.not_ge ht
  have hρ₁ (t : ℝ) (ht : 1 ≤ t) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).2.not_ge ht
  obtain ⟨U,hU,W,V,G,hW,_,_,hPhase,_,hV,_,hGraph⟩ :=
    wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd J hJ I cap F hF hCap
      hC₁ hC₂ i hI hCover
  obtain ⟨Gt,hStone,hSigned⟩ := rareReturn_physicalColour_signedStone c G V hPhase
  refine ⟨U,hU,W,V,Gt,hW,hV,hStone,?_⟩
  intro b B M hM a ha haScalar hAnn
  have hK : 0 < 2*C₁+1 := by linarith [c.quantum]
  obtain ⟨j,hj⟩ := exists_nat_gt (c.hbar * B / (2*C₁+1))
  have hBj : c.hbar * B ≤ Bcut j := by
    change c.hbar * B ≤ (2*C₁+1)*((j : ℝ)+1)
    rw [mul_comm (2*C₁+1)]
    exact (div_le_iff₀ hK).mp (hj.le.trans (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)))
  have hBjs : Bcut j ≤ Bcut (j+1) := by
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact_mod_cast Nat.add_le_add_right (Nat.le_succ j) 1
  have hTail := closingSingle_tailFixed S d J i M hM ha (hAnn.mono fun _ h hn => (h hn).1)
  have hCap₀ := closingSingle_energyFixed S c hBj ha (hAnn.mono fun _ h hn => (h hn).2)
  have hCap₁ := closingSingle_energyFixed S c (hBj.trans hBjs) ha
    (hAnn.mono fun _ h hn => (h hn).2)
  have haG := hGraph M j a hTail hCap₀
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  let P := wickVertexDyadic_colourBlockPrefix d i M
  let A := fun n => wickVertexDyadic_projectedShell S c.hbar
    (C₁/r n) (C₂/(r n)^2) (U (j+1) n + (U (j+1) n).adjoint)
  let O := rareReturn_ordered_physicalOpening S c cut D P
  have hScale (n : ℕ) : cutDyad D.first n = r n := by
    simp [r, cutDyad, hFirst, Nat.add_comm]
  have hWidth (n : ℕ) : gapStageWidth D (cutDyad D.first n) = ℓ n := by
    rw [hScale]
    exact congrArg wickVertexDyadicStageLength (hJMatch n).symm
  have hWidthAt (n : ℕ) : gapStageWidth D (r n) = ℓ n := hScale n ▸ hWidth n
  have hOut (n : ℕ) : 2*c.hbar/r n ≤ Bcut (j+1) := by
    have hr : 1 ≤ r n := one_le_pow₀ (by norm_num)
    have hj₀ : 1 ≤ ((j+1 : ℕ) : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ ≤ 2*c.hbar := div_le_self (mul_nonneg (by norm_num) c.quantum.le) hr
      _ ≤ 2*C₁+1 := by linarith [c.quantum]
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hj₀ hK.le
  have hEval (v : H.E) (hv : ∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0)
      (hvScalar : isScalarSingleWave (S.wave 1 v))
      (hvFixed : E.P (Iic (Bcut (j+1))) v = v) : (∑ n ∈ P, A n) v = z • O v := by
    rw [sum_apply, show O = rareReturn_ordered_physicalOpening S c cut D P from rfl,
      rareReturn_ordered_physicalOpening, sum_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hAct : D.firstStage ≤ D.stage (cutDyad D.first n) := (hScale n).symm ▸ hStage n
    have hLength : 1 ≤ ℓ n := by
      have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hJ n).1])
      have hLog' : 0 ≤ Real.log (1 + Real.log (J n)) := Real.log_nonneg (by linarith)
      change 1 ≤ 2 + Real.log (1 + Real.log (J n))
      linarith
    have hFormal := rareReturn_closingSingle_matchedShell C S c cut D n R hR hAct
      ((hWidth n).symm ▸ hLength) (I n)
      (by simpa only [hScale, hWidthAt] using hI n)
      (by simpa only [hScale, hWidthAt] using hCover n)
      (cap n) (F n) (hF n) (hCap n) (hF₀ n) hC₁ hC₂
      (by simpa only [hScale] using hOut n) (U (j+1) n)
      (by simpa only [hScale, hWidthAt] using hU (j+1) n)
      v hv hvScalar hvFixed
    dsimp only at hFormal
    simpa only [hScale] using hFormal
  have haEval := hEval a ha haScalar hCap₁
  change Graph G.operator a ((∑ n ∈ P, A n) a) at haG
  rw [haEval] at haG
  have h := hSigned _ _ haG
  change Graph Gt.operator a (((-c.hbar⁻¹ : ℝ) : ℂ) • ((Complex.I * (c.hbar : ℂ)) • O a)) at h
  rw [openingStone_phase] at h
  exact h

end QG.Scalar.Fields
