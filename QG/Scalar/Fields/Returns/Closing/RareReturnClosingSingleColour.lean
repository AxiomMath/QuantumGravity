import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private openingEnergy_wave_zero from QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningCommutator

variable {H : Hilbert}

private theorem scalarSingle_of_energyGraph (S : Sectors H) (c : Constants)
    {a aE : H.E} (hGraph : Graph ((S.fock c.hbar).energy.operator) a aE)
    (hScalar : isScalarSingleWave (S.wave 1 a)) : isScalarSingleWave (S.wave 1 aE) := by
  filter_upwards [(S.energy_graph freqMeas a aE).mp hGraph 1, hScalar] with k hk h d hd
  rw [hk, Pi.smul_apply, h d hd, smul_zero]

private theorem openingStone_phase (c : Constants) (w : H.E) :
    (((-c.hbar⁻¹ : ℝ) : ℂ) • ((Complex.I * (c.hbar : ℂ)) • w)) = (-Complex.I) • w := by
  rw [smul_smul]
  congr 1
  push_cast
  have h : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  field_simp [h]

set_option maxHeartbeats 1000000 in
/-- On the original laboratory Fock carrier the matched finite colour
prefix gives the exact canonical opening, for both the closing single and
its free-energy image. The physical-time graphs carry the negative phase. -/
theorem rareReturn_closingSingle_matchedColourGraphs {N : ℕ} (C : WickVertexCubeFamily N)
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
    let E := (S.fock c.hbar).energy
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
      ∃ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (G Gt : Spectrum H),
        (∀ M (t : ℝ) (u : H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) ∧
        (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) ∧
        (∀ t (u : H.E), V t u = G.bounded (wave (-t/c.hbar)) u) ∧ Stone Gt V ∧
        ∀ {b B : ℝ}, 0 < b → ∃ M₀ j₀ : ℕ, ∀ M j, M₀ ≤ M → j₀ ≤ j →
          ∀ {a aE : H.E}, (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
          isScalarSingleWave (S.wave 1 a) →
          (∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ∈ Icc b B) →
          Graph E.operator a aE →
          A M (j+1) a = (Complex.I * (c.hbar : ℂ)) • O M a ∧
          A M (j+1) aE = (Complex.I * (c.hbar : ℂ)) • O M aE ∧
          Graph G.operator a ((Complex.I * (c.hbar : ℂ)) • O M a) ∧
          Graph G.operator aE ((Complex.I * (c.hbar : ℂ)) • O M aE) ∧
          Graph Gt.operator a ((-Complex.I) • O M a) ∧
          Graph Gt.operator aE ((-Complex.I) • O M aE) := by
  intro r ℓ Bcut E hI hCover
  have hρ : ContDiff ℝ ∞ D.rho := contDiff_infty.mpr D.smooth
  have hρ₀ (t : ℝ) (ht : t ≤ 1/4) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).1.not_ge ht
  have hρ₁ (t : ℝ) (ht : 1 ≤ t) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).2.not_ge ht
  obtain ⟨U,hU,W,V,G,Gt,hW,hV,hPhase,hStone,hGraph⟩ :=
    rareReturn_closingSingle_maximalColourGraphs C c R hρ hρ₀ hρ₁ S hd J hJ I cap F
      hF hCap hC₁ hC₂ i hI hCover
  refine ⟨U,hU,W,V,G,Gt,hW,hV,hPhase,hStone,?_⟩
  intro b B hb
  obtain ⟨M₁,j₁,hGraphs⟩ := hGraph (B := B) hb
  have hK : 0 < 2*C₁+1 := by linarith [c.quantum]
  obtain ⟨M₂,j₂,hWindows⟩ := rareReturn_closingSingle_colourWindows
    S c d J i (B := B) hb hK
  refine ⟨max M₁ M₂,max j₁ j₂,?_⟩
  intro M j hM hj a aE ha haScalar hAnn hEa
  obtain ⟨haG,haEG,haGt,haEGt⟩ :=
    hGraphs M j ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hj) ha hAnn hEa
  obtain ⟨_,_,haFixed,haEFixed⟩ :=
    hWindows M (j+1) ((le_max_right _ _).trans hM)
      ((le_max_right _ _).trans (hj.trans (Nat.le_succ _))) ha hAnn hEa
  have haE : ∀ n, n ≠ 1 → S.wave n aE =ᵐ[volume] 0 :=
    fun n hn => openingEnergy_wave_zero S c hEa n (ha n hn)
  have haEScalar : isScalarSingleWave (S.wave 1 aE) := scalarSingle_of_energyGraph S c hEa haScalar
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
  have haEval := hEval a ha haScalar haFixed
  have haEEval := hEval aE haE haEScalar haEFixed
  change Graph G.operator a ((∑ n ∈ P, A n) a) at haG
  change Graph G.operator aE ((∑ n ∈ P, A n) aE) at haEG
  change Graph Gt.operator a (((-c.hbar⁻¹ : ℝ) : ℂ) • (∑ n ∈ P, A n) a) at haGt
  change Graph Gt.operator aE (((-c.hbar⁻¹ : ℝ) : ℂ) • (∑ n ∈ P, A n) aE) at haEGt
  rw [haEval] at haG
  rw [haEEval] at haEG
  rw [haEval, openingStone_phase] at haGt
  rw [haEEval, openingStone_phase] at haEGt
  exact ⟨haEval,haEEval,haG,haEG,haGt,haEGt⟩

end QG.Scalar.Fields
