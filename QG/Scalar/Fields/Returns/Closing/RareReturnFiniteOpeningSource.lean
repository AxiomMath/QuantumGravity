import QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningCommutator

/-! Exact identification of the carried finite commutator with the Hilbert splitting source. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private GapKernel openingGap_sector_mul from QG.Scalar.Fields.Returns.Closing.RareReturnHilbertOpeningSource
open private tensorScalarSector from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private cutDyad rareSplitGap_smul from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn
open private freeTotal_one from QG.Scalar.Fields.Returns.Laws.RareSingle
open private pair_character freeFlight_cis from QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport
open private physicalOpening_laboratory_prefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrefix
open private gapFirstColumn_lab_annular from QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn
open private orderedPairTest from QG.Scalar.Fields.Returns.Gap.RareReturnBarePair
open private config_total from QG.Boson.Removal.Extension
open private cappedOpeningEnergy cappedOpeningEnergy_graph openingEnergy_single_wave
  openingEnergy_difference_wave openingEnergyAmplitude from QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningCommutator

private theorem movingOpening_single_wave {H : Hilbert} (S : Sectors H) (c : Constants)
    (t : ℝ) {a : H.E} {g : Amp} (ha : S.wave 1 a =ᵐ[volume] rareSingleSector g) :
    S.wave 1 ((S.fock c.hbar).free t a) =ᵐ[volume] rareSingleSector (freeFlight t g) := by
  filter_upwards [free_wave S c.hbar t 1 a, ha] with k hf hk
  have hChar : character c.hbar (-t,0) (freeTotal c.hbar k) = cis (-t*‖k 0‖) := by
    rw [freeTotal_one]
    unfold character cis
    congr 2
    simp only [quantum, nullVec, Prod.smul_fst, smul_eq_mul, inner_zero_left, sub_zero]
    field_simp [c.quantum.ne']
  rw [hf, hk, hChar]
  funext s
  exact (freeFlight_cis t g (k 0) (s 0)).symm

private theorem movingOpening_lab_flight {L : ℝ} (hL : 0 < L) (t : ℝ) (f : Amp) :
    freeFlight (L*t) (L • dilate L f) = L • dilate L (freeFlight t f) := by
  funext k i
  simp only [freeFlight_cis, Pi.smul_apply, Complex.real_smul, dilate,
    norm_smul, Real.norm_of_nonneg hL.le]
  rw [show -t * (L * ‖k‖) = -(L*t)*‖k‖ by ring]
  ring

private theorem openingPair_integral_dilation {L : ℝ} (hL : 0 < L) (u : realFrameSpace)
    (Klab K : GapKernel)
    (hScale : ∀ q i j, Klab q i j = ((L^3 : ℝ) : ℂ) * K (L • q) i j) :
    (∫ q, orderedPairTest (configuration (dilationFrame hL u)) Klab q) =
      ∫ q, orderedPairTest (configuration u) K q := by
  let F := orderedPairTest (configuration u) K
  let _ : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hDim : Module.finrank ℝ (Space3 × Space3) = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hpow : L ^ (3/2 : ℝ) * L ^ (3/2 : ℝ) = L ^ 3 := by
    rw [← Real.rpow_add hL, show (3/2 : ℝ) + 3/2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = ∫ q, (L^6 : ℝ) • F (L • q) := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dilationFrame_configuration hL u),
        Measure.quasiMeasurePreserving_snd.ae (dilationFrame_configuration hL u)] with q h₀ h₁
      simp only [F, orderedPairTest, h₀, h₁, dilate, hScale,
        map_mul, Complex.conj_ofReal, Complex.real_smul, Finset.mul_sum, Prod.smul_fst, Prod.smul_snd]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show L ^ 6 = L ^ 3 * L ^ 3 by ring, ← hpow, Complex.ofReal_mul, Complex.ofReal_mul]
      push_cast
      ring
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume F L (hR := hL.le),
        hDim, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_smul]

private theorem openingPair_undilate {H : Hilbert} (S : Sectors H) {L : ℝ} (hL : 0 < L)
    {w v : H.E} {Klab K : GapKernel}
    (hw : S.wave 2 w =ᵐ[volume] tensorScalarSector Klab)
    (hv : S.wave 2 v =ᵐ[volume] tensorScalarSector K)
    (hw₀ : ∀ n, n ≠ 2 → S.wave n w =ᵐ[volume] 0)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0)
    (hScale : ∀ q i j, Klab q i j = ((L^3 : ℝ) : ℂ) * K (L • q) i j) :
    (S.scaling L).symm w = v := by
  apply eqByTotal (config_total S)
  intro u
  rw [← LinearIsometryEquiv.inner_map_map (S.scaling L), LinearIsometryEquiv.apply_symm_apply,
    S.scalingLaw L hL _ (config_valid u),
    S.expVec_congr (dilate_valid hL (config_valid u)) (config_valid _)
      (dilationFrame_configuration hL u).symm,
    rareReturn_pair_coherent S (config_valid _) _ hw hw₀,
    openingPair_integral_dilation hL u Klab K hScale,
    ← rareReturn_pair_coherent S (config_valid u) _ hv hv₀]

private theorem openingSource_as_marker (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L : ℝ} (hL : 0 < L) (T : ℝ) (f : Amp) (σ : ℝ) (q : Space3 × Space3) (i j : Axis) :
    rareReturn_hilbertOpeningSourceKernel c cut D L T f σ q i j =
      cis (-(T-T*σ)*(‖q.1‖+‖q.2‖)) * (((c.hbar * rareSplitGap q / L : ℝ) : ℂ) *
        rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) (freeFlight (T*σ) f) q i j) := by
  rw [rareReturn_hilbertOpeningSourceKernel, rareReturn_openingGap_energyKernel c cut D hL]
  by_cases hq : q.1 = 0
  · have hδ : rareSplitGap q = 0 := by simp [rareSplitGap, hq]
    have hG := rareReturn_gapFilter_zero cut D hL hδ
    simp only [hG, Complex.ofReal_zero, zero_mul, zero_div, mul_zero]
  · rw [relativeEntry_wickShell_physicalScalarIncident_plane c q i j hq]

private theorem carriedOpening_marker_dilates
    (c : Constants) (cut : ShearCut) (D : RareGapCut) {L : ℝ} (hL : 0 < L)
    (T : ℝ) (f : Amp) (σ : ℝ) (q : Space3 × Space3) (i j : Axis) :
    cis (-(L*(T-T*σ))*(‖q.1‖+‖q.2‖)) * (((c.hbar * rareSplitGap q : ℝ) : ℂ) *
      rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1)
        (L • dilate L (freeFlight (T*σ) f)) q i j) =
      ((L^3 : ℝ) : ℂ) * rareReturn_hilbertOpeningSourceKernel c cut D L T f σ (L • q) i j := by
  rw [openingSource_as_marker c cut D hL, rareReturn_gapFirstColumn_scale c cut D hL,
    rareSplitGap_smul hL.le]
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hL.le]
  rw [show -(T-T*σ)*(L*‖q.1‖+L*‖q.2‖) = -(L*(T-T*σ))*(‖q.1‖+‖q.2‖) by ring,
    show c.hbar * (L*rareSplitGap q) / L = c.hbar*rareSplitGap q by field_simp [hL.ne']]
  ring

private theorem carriedOpening_wave {H : Hilbert} (S : Sectors H) (c : Constants) (t : ℝ)
    {w : H.E} {K : GapKernel} (hw : S.wave 2 w =ᵐ[volume] tensorScalarSector K) :
    S.wave 2 ((S.fock c.hbar).free t w) =ᵐ[volume] tensorScalarSector (fun q i j =>
      cis (-t*(‖q.1‖+‖q.2‖)) * K q i j) := by
  let m (q : Space3 × Space3) := cis (-t*(‖q.1‖+‖q.2‖))
  have hm (q : Space3 × Space3) : m q.swap = m q := by
    simp only [m, Prod.fst_swap, Prod.snd_swap, add_comm ‖q.2‖]
  filter_upwards [free_wave S c.hbar t 2 w, hw] with k hk hK
  rw [hk, hK, pair_character]
  exact (openingGap_sector_mul K m hm k).symm

/-- The signed Hilbert source is the undilated, freely carried commutator
of the actual physical finite opening row and laboratory free energy.
On the comoving graph, the laboratory commutator is the comoving one
divided by L. Every prefix that exhausts the incident annulus gives
the same whole source, so the prefix limit is eventual equality. -/
theorem rareReturn_finiteOpening_source_eq {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {L : ℝ} (hL : 0 < L)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {a : H.E}
    (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L (amplitude c.hbar z)))
    (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    let F := S.fock c.hbar
    let V := (S.scaling L).symm
    let u (σ : ℝ) := F.free (L*(T*σ)) a
    let O (N : ℕ) := rareReturn_ordered_physicalOpening S c cut D (Finset.range N)
    ∃ r > (0 : ℝ), ∃ (source aE : ℝ → H.E) (b : ℕ → ℝ → H.E),
      Continuous source ∧
      (∀ σ, S.wave 2 (source σ) =ᵐ[volume] tensorScalarSector
        (rareReturn_hilbertOpeningSourceKernel c cut D L T (amplitude c.hbar z) σ)) ∧
      (∀ σ n, n ≠ 2 → S.wave n (source σ) =ᵐ[volume] 0) ∧
      (∀ σ, Graph F.energy.operator (u σ) (aE σ)) ∧
      (∀ N σ, Graph F.energy.operator (O N (u σ)) (b N σ)) ∧
      (∀ σ, Graph F.energy.operator (V (u σ)) ((L : ℂ) • V (aE σ))) ∧
      (∀ N σ, Graph F.energy.operator (V (O N (u σ))) ((L : ℂ) • V (b N σ))) ∧
      let carry (N : ℕ) (σ : ℝ) := V (F.free (L*(T-T*σ)) (b N σ - O N (aE σ)))
      (∀ N, L/r ≤ cutDyad D.first N → carry N = source) ∧
      Tendsto carry atTop (𝓝 source) := by
  intro F V u O
  let f := amplitude c.hbar z
  let g (σ : ℝ) := L • dilate L (freeFlight (T*σ) f)
  obtain ⟨r, R, hr, hR, hAnn⟩ := hz.2.2
  have hR₀ : 0 < R := hr.trans hR
  have hu (σ : ℝ) : S.wave 1 (u σ) =ᵐ[volume] rareSingleSector (g σ) := by
    simpa only [u, F, g, f, movingOpening_lab_flight hL] using
      movingOpening_single_wave S c (L*(T*σ)) ha
  have hu₀ (σ : ℝ) (n : ℕ) (hn : n ≠ 1) : S.wave n (u σ) =ᵐ[volume] 0 := by
    filter_upwards [free_wave S c.hbar (L*(T*σ)) n a, ha₀ n hn] with k hk hz
    rw [show S.wave n (u σ) k = _ from hk, hz, Pi.zero_apply, smul_zero]
  have hAnnFlight (σ : ℝ) : ∀ᵐ k ∂volume,
      freeFlight (T*σ) f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R := by
    refine ae_of_all _ fun k hk => not_not.mp fun h => hk ?_
    rw [freeFlight_cis, show f k = 0 from hAnn k h, Pi.zero_apply, mul_zero]
  let B := c.hbar * (R/L)
  have hB : 0 ≤ B := mul_nonneg c.quantum.le (div_nonneg hR₀.le hL.le)
  let aE (σ : ℝ) := cappedOpeningEnergy S c B (u σ)
  have haE (σ : ℝ) : Graph F.energy.operator (u σ) (aE σ) := by
    apply cappedOpeningEnergy_graph S c hB
    intro n
    by_cases hn : n = 1
    · subst n
      filter_upwards [hu σ] with k hk he
      have hLen : R/L < ‖k 0‖ := by
        rw [freeTotal_one] at he
        exact lt_of_mul_lt_mul_left he c.quantum.le
      have hout : ‖L • k 0‖ ∉ Icc r R := by
        rw [norm_smul, Real.norm_of_nonneg hL.le]
        have hlt : R < L * ‖k 0‖ := by
          simpa only [mul_comm] using (div_lt_iff₀ hL).mp hLen
        exact fun hx => hlt.not_ge hx.2
      rw [hk]
      funext s
      have hf : f (L • k 0) = 0 := hAnn _ hout
      simp [rareSingleSector, g, dilate, freeFlight_cis, hf]
    · exact (hu₀ σ n hn).mono fun _ hk _ => hk
  obtain ⟨source, hCont, hSource, hSource₀, _⟩ :=
    rareReturn_exists_hilbert_opening_source S c cut D hL T z hz
  choose b hb hComA hComB _ _ hb₀ using fun (N : ℕ) (σ : ℝ) =>
    rareReturn_finiteOpening_commutator S c cut D N hL (hu σ) (haE σ)
  let carry (N : ℕ) (σ : ℝ) := V (F.free (L*(T-T*σ)) (b N σ - O N (aE σ)))
  have hCarry (N : ℕ) (hN : L/r ≤ cutDyad D.first N) : carry N = source := by
    funext σ
    have hLab : ∀ᵐ k ∂volume, g σ k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L :=
      gapFirstColumn_lab_annular hL (hAnnFlight σ)
    have hLabE : ∀ᵐ k ∂volume,
        openingEnergyAmplitude c (g σ) k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L :=
      hLab.mono fun k hk he => hk (fun h => he (by simp [openingEnergyAmplitude, h]))
    have hFull := physicalOpening_laboratory_prefix S c cut D hL hr hR₀ hLab N hN (hu σ)
    have hFullE := physicalOpening_laboratory_prefix S c cut D hL hr hR₀ hLabE N hN
      (openingEnergy_single_wave S c (haE σ) (hu σ))
    have hComm := openingEnergy_difference_wave S c (rareGapFilter cut D 1) (g σ)
      (hb N σ) hFull hFullE
    let w := F.free (L*(T-T*σ)) (b N σ - O N (aE σ))
    have hw₀ (n : ℕ) (hn : n ≠ 2) : S.wave n w =ᵐ[volume] 0 := by
      filter_upwards [free_wave S c.hbar (L*(T-T*σ)) n (b N σ - O N (aE σ)), hb₀ N σ n hn]
        with k hk hzero
      rw [show S.wave n w k = _ from hk, hzero, Pi.zero_apply, smul_zero]
    exact openingPair_undilate S hL (carriedOpening_wave S c _ hComm) (hSource σ) hw₀
      (hSource₀ σ) (carriedOpening_marker_dilates c cut D hL T f σ)
  refine ⟨r, hr, source, aE, b, hCont, hSource, hSource₀, haE, hb, hComA 0, hComB, hCarry, ?_⟩
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (L/r) (show (1 : ℝ) < 2 by norm_num)
  apply (tendsto_const_nhds (x := source)).congr'
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hDyad : L/r ≤ cutDyad D.first N := hN₀.le.trans
    (pow_le_pow_right₀ (by norm_num) (hN.trans (Nat.le_add_right N D.first)))
  exact (hCarry N hDyad).symm

end QG.Scalar.Fields
