import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleColour
import QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningSource

/-! The Hilbert splitting source from the two physical colour graphs along the free closing orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScalarSector from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private freeFlight_cis from QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport

private theorem colourBlock_opening_sum {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {d M : ℕ} (hM : d ≤ M ^ 2) :
    (∑ i : Fin 2, rareReturn_ordered_physicalOpening S c cut D
        (wickVertexDyadic_colourBlockPrefix d i M)) =
      rareReturn_ordered_physicalOpening S c cut D (Finset.range (M ^ 2 - d)) := by
  let B (i : Fin 2) := wickVertexDyadic_colourBlockPrefix d i M
  have hDisjoint : Disjoint (B 0) (B 1) := Finset.disjoint_left.mpr fun n h₀ h₁ => by
    have h₀' := (wickVertexDyadic_mem_colourBlockPrefix.mp h₀).2
    have h₁' := (wickVertexDyadic_mem_colourBlockPrefix.mp h₁).2
    omega
  have hUnion : B 0 ∪ B 1 = Finset.range (M ^ 2 - d) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_range, B, wickVertexDyadic_mem_colourBlockPrefix,
      Nat.sqrt_lt']
    omega
  simp only [Fin.sum_univ_two, rareReturn_ordered_physicalOpening]
  rw [← hUnion, Finset.sum_union hDisjoint]

private theorem closingOrbit_graph_annulus {H : Hilbert} (S : Sectors H) (c : Constants)
    {L : ℝ} (hL : 0 < L) (T : ℝ) {z : Label} {a : H.E}
    (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L (amplitude c.hbar z)))
    (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z)) :
    ∃ b > (0 : ℝ), ∃ B : ℝ, ∀ σ : ℝ,
      let u := (S.fock c.hbar).free (L * (T * σ)) a
      (∀ n, n ≠ 1 → S.wave n u =ᵐ[volume] 0) ∧ isScalarSingleWave (S.wave 1 u) ∧
      ∀ᵐ k ∂volume, S.wave 1 u k ≠ 0 → ‖k 0‖ ∈ Icc b B := by
  obtain ⟨b, B, hb, hB, hAnn⟩ := hz.2.2
  let f := amplitude c.hbar z
  let g := L • dilate L f
  have hScalar : ScalarOnly g := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hs]
      with k hk i j
    have h := hk i j
    simp only [g, f, Pi.smul_apply, dilate, h, mul_zero, smul_zero]
  refine ⟨b / L, div_pos hb hL, B / L, ?_⟩
  intro σ u
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · filter_upwards [free_wave S c.hbar (L*(T*σ)) n a, ha₀ n hn] with k hk hz
    rw [show S.wave n u k = _ from hk, hz, Pi.zero_apply, smul_zero]
  · unfold isScalarSingleWave
    have hScalar' := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin 1 => (volume : Measure Space3)) 0).ae hScalar
    filter_upwards [free_wave S c.hbar (L*(T*σ)) 1 a, ha, hScalar'] with k hk hu hsk d hd
    rw [show S.wave 1 u k = _ from hk, hu]
    rcases hd0 : d 0 with ⟨i,j⟩ | ⟨⟩
    · change (_ : ℂ) • g (k 0) (d 0) = 0
      rw [hd0]
      change (_ : ℂ) • g (k 0) (tt i j) = 0
      rw [hsk i j, smul_zero]
    · exact (hd hd0).elim
  · filter_upwards [free_wave S c.hbar (L*(T*σ)) 1 a, ha] with k hk hu hne
    have hNZ : g (k 0) ≠ 0 := by
      intro h
      apply hne
      rw [show S.wave 1 u k = _ from hk, hu]
      have hWave : rareSingleSector g k = 0 := by
        funext d
        rw [rareSingleSector, h]
        rfl
      rw [show L • dilate L (amplitude c.hbar z) = g from rfl, hWave, smul_zero]
    have hBoth : ‖L • k 0‖ ∈ Icc b B := by
      by_contra h
      apply hNZ
      have hZero := hAnn (L • k 0) h
      funext i
      simp [g, dilate, f, hZero]
    rw [norm_smul, Real.norm_of_nonneg hL.le] at hBoth
    exact ⟨(div_le_iff₀ hL).2 (by simpa only [mul_comm] using hBoth.1), (le_div_iff₀ hL).2
      (by simpa only [mul_comm] using hBoth.2)⟩

/-- Both original maximal colour groups give the exact carried Hilbert
source on the scalar closing orbit. Their first generator columns on
the single and its free-energy image are identified on one common
square prefix. The combined commutator has the dimensions of the
laboratory energy after undoing the physical-time generator phase. -/
theorem rareReturn_closingColourSource {H : Hilbert} {N : ℕ} (C : WickVertexCubeFamily N)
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
    {L : ℝ} (hL : 0 < L) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    {a : H.E} (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L (amplitude c.hbar z)))
    (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let E := (S.fock c.hbar).energy
    let u (σ : ℝ) := (S.fock c.hbar).free (L * (T * σ)) a
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∃ (V : Fin 2 → ℝ → Unitary H H) (G : Fin 2 → Spectrum H) (M : ℕ)
      (aE b source : ℝ → H.E),
      (∀ i, Stone (G i) (V i)) ∧
      let O i := rareReturn_ordered_physicalOpening S c cut D (wickVertexDyadic_colourBlockPrefix d i M)
      (∀ σ, Graph E.operator (u σ) (aE σ)) ∧
      (∀ i σ, Graph (G i).operator (u σ) ((-Complex.I) • O i (u σ)) ∧
        Graph (G i).operator (aE σ) ((-Complex.I) • O i (aE σ))) ∧
      (∀ σ, Graph E.operator (∑ i, O i (u σ)) (b σ)) ∧
      (∀ σ, (S.scaling L).symm ((S.fock c.hbar).free (L*(T-T*σ))
        (b σ - ∑ i, O i (aE σ))) = source σ) ∧
      Continuous source ∧
      (∀ σ, S.wave 2 (source σ) =ᵐ[volume] tensorScalarSector
        (rareReturn_hilbertOpeningSourceKernel c cut D L T (amplitude c.hbar z) σ)) ∧
      ∀ σ n, n ≠ 2 → S.wave n (source σ) =ᵐ[volume] 0 := by
  intro r ℓ E u hMesh hCover
  choose U hU W V G Gt hW hV hPhase hStone hGraph using fun i : Fin 2 =>
    rareReturn_closingSingle_matchedColourGraphs C S c cut D R hR hd hFirst J
      hJ hJMatch hStage I cap F hF hCap hF₀ hC₁ hC₂ i hMesh hCover
  obtain ⟨B₁, hB₁, B₂, hOrbit⟩ := closingOrbit_graph_annulus S c hL T ha ha₀ hz hs
  choose M₀ j₀ hBound using fun i : Fin 2 => hGraph i (b := B₁) (B := B₂) hB₁
  obtain ⟨b₀, hb₀, source, aE, b, hCont, hWave, hOther, hEnergy, hOpenEnergy,
    _, _, hSource, _⟩ := rareReturn_finiteOpening_source_eq S c cut D hL T z hz ha ha₀
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (L/b₀) (show (1 : ℝ) < 2 by norm_num)
  let M := max (max (M₀ 0) (M₀ 1)) (d + K + 1)
  have hM : d + K ≤ M ^ 2 := calc
    _ ≤ M := (Nat.le_succ _).trans (le_max_right _ _)
    _ ≤ M ^ 2 := by nlinarith
  have hScale : L/b₀ ≤ cutDyad D.first (M ^ 2 - d) := by
    have hPow : K ≤ D.first + (M ^ 2 - d) := by omega
    exact hK.le.trans ((pow_le_pow_right₀ (by norm_num) hPow).trans_eq
      (by simp only [cutDyad, Nat.add_comm]))
  let O i := rareReturn_ordered_physicalOpening S c cut D (wickVertexDyadic_colourBlockPrefix d i M)
  have hSum (v : H.E) : (∑ i, O i v) =
      rareReturn_ordered_physicalOpening S c cut D (Finset.range (M ^ 2 - d)) v := by
    rw [← sum_apply]
    exact congrArg (fun T : Op H => T v) (colourBlock_opening_sum S c cut D (by omega : d ≤ M^2))
  refine ⟨V, Gt, M, aE, b (M^2 - d), source, hStone, hEnergy, ?_, ?_, ?_, hCont, hWave, hOther⟩
  · intro i σ
    have hMi : M₀ i ≤ M := (show _ ≤ max (M₀ 0) (M₀ 1) by fin_cases i <;> simp).trans
      (le_max_left _ _)
    obtain ⟨hPure, hScalar, hAnn⟩ := hOrbit σ
    have h := hBound i M (j₀ i) hMi le_rfl hPure hScalar hAnn (hEnergy σ)
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro σ
    rw [hSum]
    exact hOpenEnergy (M^2 - d) σ
  · intro σ
    rw [hSum]
    exact congrFun (hSource (M^2 - d) hScale) σ

end QG.Scalar.Fields
