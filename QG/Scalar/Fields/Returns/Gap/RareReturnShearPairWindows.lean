import QG.Scalar.Fields.Returns.Gap.RareReturnBareSector
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShear
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairWindows

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private carrierSign_wave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private tensorScalarSector tensorScalarValue pairMomenta_preserving pairMomenta_apply
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private incident_pair_ae from QG.Scalar.Fields.Returns.Gap.RareReturnGapAnnular
open private wickVertexDyadic_colourTailRadii_upper from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailVacuum

variable {H : Hilbert}

/-- The occupied physical shear pair has odd scalar parity and occupies only
the two-particle sector. -/
theorem rareReturn_shearPair_occupation_sign (S : Sectors H) (c : Constants) (cut : ShearCut)
    (f : Amp) {b : H.E}
    (hb : S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f)
    (hb₀ : ∀ m, m ≠ 2 → S.wave m b =ᵐ[volume] 0) :
    rareReturn_orderedOccupation S 2 b = b ∧ S.sign b = -b := by
  refine ⟨rareReturn_ordered_physical_pure S 2 hb₀, ?_⟩
  rw [← neg_one_smul ℂ b]
  apply S.ext
  intro m
  by_cases hm : m = 2
  · subst m
    filter_upwards [carrierSign_wave S b 2, S.wave_smul 2 (-1 : ℂ) b, hb] with k hk hneg hw
    funext s
    rw [hk s, hneg, Pi.smul_apply, hw]
    rcases h₀ : s 0 with ⟨i,j⟩ | e <;> rcases h₁ : s 1 with ⟨i',j'⟩ | e' <;>
      simp [QG.Scalar.Binding.RowSign.weight, Fin.prod_univ_two, sc, h₀, h₁,
        rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue]
  · filter_upwards [carrierSign_wave S b m, S.wave_smul m (-1 : ℂ) b, hb₀ m hm] with k hk hneg hw
    funext s
    change S.wave m b k = 0 at hw
    rw [hk s, hneg, Pi.smul_apply, hw, smul_zero, Pi.zero_apply, mul_zero]

private theorem shearKernel_legBounds (c : Constants) (cut : ShearCut)
    {L r M : ℝ} (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ M) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) :
    let lower := r / (2*L*rareReturn_annularLog r L)
    let upper := 2*(1+M)*rareReturn_annularLog r L/L
    ∀ᵐ z : Space3 × Space3 ∂volume, ∀ i j,
      rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f z i j ≠ 0 →
      (lower ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ upper) ∧ (lower ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ upper) := by
  intro lower upper
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hf
  filter_upwards [incident_pair_ae hf, incident_pair_ae hneg] with z h₁ h₂ i j hK
  have hcut : rareShearFilter cut 1 z ≠ 0 := fun h => hK (by simp [rareReturn_openingPairKernel, h])
  have hleg : r/L ≤ ‖planeTriple z 2‖ ∧ ‖planeTriple z 2‖ ≤ M/L := by
    rw [show planeTriple z 2 = -(z.1+z.2) by change -z.1-z.2 = _; abel]
    by_cases hp : f (z.1+z.2) sc = 0
    · apply h₂
      intro hz
      apply hK
      have hsum : -z.2 + -z.1 = -(z.1+z.2) := by abel
      have hz' : f (-z.2 + -z.1) sc = 0 := (congrArg (fun p => f p sc) hsum).trans hz
      simp [rareReturn_openingPairKernel, hp, hz']
    · simpa only [norm_neg] using h₁ hp
  have hw : cut.weight (planeTriple z) ≠ 0 := by simpa [rareShearFilter] using hcut
  exact ⟨rareReturn_cutoff_annular_scale cut hr hM hL (planeTriple z) hw 2 hleg 0,
    rareReturn_cutoff_annular_scale cut hr hM hL (planeTriple z) hw 2 hleg 1⟩

/-- Both legs of the actual occupied wave lie in the explicit
logarithmically widened incident annulus. -/
theorem rareReturn_shearPair_support (S : Sectors H) (c : Constants) (cut : ShearCut)
    {L r M : ℝ} (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ M) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)
    {b : H.E}
    (hb : S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f) :
    let lower := r / (2*L*rareReturn_annularLog r L)
    let upper := 2*(1+M)*rareReturn_annularLog r L/L
    ∀ᵐ k ∂volume, S.wave 2 b k ≠ 0 → ∀ j : Fin 2,
      lower ≤ ‖k j‖ ∧ ‖k j‖ ≤ upper := by
  intro lower upper
  have h := shearKernel_legBounds c cut hL hr hM hf
  have hswap := (Measure.measurePreserving_swap (α := Space3) (β := Space3)
    (μ := volume) (ν := volume)).comp pairMomenta_preserving
  filter_upwards [hb, pairMomenta_preserving.quasiMeasurePreserving.ae h,
    hswap.quasiMeasurePreserving.ae h] with k hk h₁ h₂ hn j
  by_contra hout
  have hK₁ (i l : Axis) : rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f
      (k 0, k 1) i l = 0 := by
    by_contra hn'
    obtain ⟨a,b⟩ := h₁ i l (by simpa only [pairMomenta_apply] using hn')
    fin_cases j
    · exact hout a
    · exact hout b
  have hK₂ (i l : Axis) : rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f
      (k 1, k 0) i l = 0 := by
    by_contra hn'
    obtain ⟨a,b⟩ := h₂ i l (by simpa only [Function.comp_apply, pairMomenta_apply,
      Prod.swap_prod_mk] using hn')
    fin_cases j
    · exact hout b
    · exact hout a
  apply hn
  rw [hk]
  funext s
  rcases h₀ : s 0 with ⟨i,l⟩ | e <;> rcases h₁' : s 1 with ⟨i',l'⟩ | e' <;>
    simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, h₀, h₁', hK₁, hK₂]

/-- Physical spectral windows on the same pair, for a block boundary
below the lower momentum edge and an energy ceiling above both legs. -/
theorem rareReturn_shearPair_windows (S : Sectors H) (c : Constants)
    (d : ℕ) (J : ℕ → ℝ) (colour N : ℕ) {b : H.E} {lower upper : ℝ}
    (hb : ∀ᵐ k ∂volume, S.wave 2 b k ≠ 0 → ∀ j : Fin 2,
      lower ≤ ‖k j‖ ∧ ‖k j‖ ≤ upper)
    (hb₀ : ∀ m, m ≠ 2 → S.wave m b =ᵐ[volume] 0)
    (hTail : 6 / (2 : ℝ)^N < lower) :
    wickVertexDyadic_colourTailVacuum S d J colour N b = b ∧
      (S.fock c.hbar).energy.P (Iic (2*c.hbar*upper)) b = b := by
  classical
  let band := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J colour N}
  let hband : MeasurableSet band :=
    (wickVertexDyadic_colourTailRadii_measurable d J colour N).preimage continuous_norm.measurable
  let B := relativeEntry_countBandNumber band hband
  constructor
  · change (B.spectral S).P (Iio 1) b = b
    apply S.ext
    intro m
    have hEv := B.spectral_event S (Iio (1 : ℝ)) measurableSet_Iio m b
    by_cases hm : m = 2
    · subst m
      filter_upwards [hEv, hb] with k hk hBounds
      rw [hk]
      by_cases hn : S.wave 2 b k = 0
      · simp [hn]
      · have hOut (j : Fin 2) : k j ∉ band := fun h =>
          (not_lt_of_ge ((hBounds hn j).1.trans (wickVertexDyadic_colourTailRadii_upper h))) hTail
        have hZero : B.value 2 k = 0 := by
          change (∑ j : Fin 2, if k j ∈ band then (1 : ℝ) else 0) = 0
          simp [hOut]
        simp [hZero]
    · filter_upwards [hEv, hb₀ m hm] with k hk hz
      change S.wave m b k = 0 at hz
      simp only [hk, hz, ite_self]
  · let A := ShellObservable.charge c.hbar
    change (A.spectral S).P (Prod.fst ⁻¹' Iic (2*c.hbar*upper)) b = b
    apply S.ext
    intro m
    have hEv := A.spectral_event S (Prod.fst ⁻¹' Iic (2*c.hbar*upper))
      (measurable_fst measurableSet_Iic) m b
    by_cases hm : m = 2
    · subst m
      filter_upwards [hEv, hb] with k hk hBounds
      rw [hk]
      by_cases hn : S.wave 2 b k = 0
      · simp [hn]
      · have hTotal : (freeTotal c.hbar k).1 ≤ 2*c.hbar*upper := by
          simp only [freeTotal, Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          nlinarith [mul_le_mul_of_nonneg_left (hBounds hn 0).2 c.quantum.le,
            mul_le_mul_of_nonneg_left (hBounds hn 1).2 c.quantum.le]
        have hMem : A.value 2 k ∈ Prod.fst ⁻¹' Iic (2*c.hbar*upper) := hTotal
        rw [ite_eq_left hMem]
    · filter_upwards [hEv, hb₀ m hm] with k hk hz
      change S.wave m b k = 0 at hz
      simp only [hk, hz, ite_self]

/-- A common even boundary can be chosen above any already required stage,
with its omitted bands below the lower momentum edge. -/
theorem rareReturn_shearPair_evenBoundary {lower : ℝ} (hLower : 0 < lower) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ N % 2 = 0 ∧ 6 / (2 : ℝ)^N < lower := by
  have hRadius : Tendsto (fun N : ℕ => 6 / (2 : ℝ)^N) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by positivity) (by norm_num)).const_mul (6 : ℝ)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hRadius.eventually_lt_const hLower)
  let N := 2*max N₀ m
  have hN₀ : N₀ ≤ N := by dsimp only [N]; omega
  have hmN : m ≤ N := by dsimp only [N]; omega
  exact ⟨N, hN₀, by simp [N], hm N hmN⟩

end QG.Scalar.Fields
