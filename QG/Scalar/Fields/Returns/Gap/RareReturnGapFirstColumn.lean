import QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSector
import QG.Boson.Removal.Extension

/-! The scalar incident column of the two-colour local rotation. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private colourPrefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private PairAmplitude tensorScalarValue tensorScalarSector pairMomenta_preserving pairMomenta_apply
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private orderedPairTest from QG.Scalar.Fields.Returns.Gap.RareReturnBarePair
open private config_total from QG.Boson.Removal.Extension

/-- Ordered scalar-incoming coefficient of the mixed cubic on one dyad.
The two scalar placements of the energy cubic are included in the prefactor.
`rarePairPrefactor` is normalized after the rotation phase, so the energy
vertex carries one power of `ħ`. -/
def rareReturn_scalarSplitVertex (c : Constants) (z : Space3 × Space3) (i j : Axis) : ℂ :=
  let R := ‖z.1‖
  let v := ‖z.2‖
  let w := ‖z.1 + z.2‖
  let S := R + v + w
  ((c.hbar : ℂ) * rarePairPrefactor c z i j) * ((1 - R / S - (v - w) / S : ℝ) : ℂ)

/-- The scalar-incoming part of the shell primitive before the unit-strength rotation
phase. The denominator is the physical energy difference `ħ δ` and the orientation is
tensor daughter first. -/
def rareReturn_gapDyadPrimitive (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (f : Amp) (z : Space3 × Space3) (i j : Axis) : ℂ :=
  (Complex.I * (c.hbar : ℂ) / ((c.hbar * rareSplitGap z : ℝ) : ℂ)) *
    (rareReturn_gapShell cut D n z : ℂ) * rareReturn_scalarSplitVertex c z i j *
    f (z.1 + z.2) sc

/-- The phase `-i/ħ` turns the scalar-incoming dyad primitive into the canonical ordered
opening coefficient, including the zero-gap set. -/
theorem rareReturn_gapDyadPrimitive_opening (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (f : Amp) (z : Space3 × Space3) (i j : Axis) :
    ((-1 / (c.hbar : ℂ)) * Complex.I) * rareReturn_gapDyadPrimitive c cut D n f z i j =
      rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f z i j := by
  by_cases hcut : rareReturn_gapShell cut D n z = 0
  · simp [rareReturn_gapDyadPrimitive, rareReturn_openingPairKernel, hcut]
  let R := ‖z.1‖
  let v := ‖z.2‖
  let w := ‖z.1 + z.2‖
  let S := R + v + w
  have hsup := rareReturn_gapShell_support cut D n z hcut
  have hbound : 0 < (4 * cutDyad D.first n * gapStageWidth D (cutDyad D.first n))⁻¹ :=
    inv_pos.mpr (mul_pos (mul_pos (by norm_num) (cutDyad_pos _ _)) hsup.2.1)
  have hδ : 0 < rareSplitGap z := hbound.trans hsup.2.2.2
  have hS : 0 < S := by
    dsimp [S, R, v, w]
    have hd := hδ
    unfold rareSplitGap at hd
    linarith [norm_nonneg (z.1 + z.2)]
  have hratio : (1 - R / S - (v - w) / S) = 1 - rareSplitGap z / S := by
    rw [sub_sub, ← add_div]
    congr 2
    change R + (v - w) = R + v - w
    ring
  have hS' : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hδ' : (rareSplitGap z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hħ : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  simp only [rareReturn_gapDyadPrimitive, rareReturn_scalarSplitVertex,
    rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add]
  change ((-1 / (c.hbar : ℂ)) * Complex.I) *
      ((Complex.I * (c.hbar : ℂ) / ((c.hbar * rareSplitGap z : ℝ) : ℂ)) *
        (rareReturn_gapShell cut D n z : ℂ) *
        (((c.hbar : ℂ) * rarePairPrefactor c z i j) * ((1 - R / S - (v - w) / S : ℝ) : ℂ)) *
        f (z.1 + z.2) sc) =
    rarePairPrefactor c z i j * ((rareReturn_gapShell cut D n z : ℂ) *
      ((1 / (rareSplitGap z : ℂ) - 1 / (S : ℂ)) * f (z.1 + z.2) sc))
  simp only [hratio, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hδ', hS', hħ]
  ring_nf
  simp only [Complex.I_sq]
  ring

def rareReturn_gapColourPrimitive (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (colour N : ℕ) (f : Amp) : PairAmplitude :=
  fun z i j => ∑ n ∈ colourPrefix D colour N, rareReturn_gapDyadPrimitive c cut D n f z i j

private theorem gapColourPartition (D : RareGapCut) (N : ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ colourPrefix D 0 N, F n) + (∑ n ∈ colourPrefix D 1 N, F n) =
      ∑ n ∈ Finset.range N, F n := by
  have h (n : ℕ) : rareReturn_gapColour D n = 1 ↔ rareReturn_gapColour D n ≠ 0 := by
    have hb : rareReturn_gapColour D n < 2 := Nat.mod_lt _ (by decide)
    omega
  have hfilter : colourPrefix D 1 N =
      (Finset.range N).filter (fun n => ¬ rareReturn_gapColour D n = 0) := by
    ext n
    simp only [colourPrefix, Finset.mem_filter]
    exact and_congr_right fun _ => h n
  rw [hfilter]
  exact Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => rareReturn_gapColour D n = 0) F

/-- On an incident laboratory annulus, the sum of the phased ordered
columns of the two colours is the actual laboratory gap coefficient. -/
theorem rareReturn_gapFirstColumn_twoColours (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)
    (N : ℕ) (hN : L/r ≤ cutDyad D.first N) :
    ∀ᵐ z : Space3 × Space3 ∂volume, ∀ i j : Axis,
      ((-1 / (c.hbar : ℂ)) * Complex.I) *
        (rareReturn_gapColourPrimitive c cut D 0 N f z i j + rareReturn_gapColourPrimitive c cut D 1 N f z i j) =
      rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) f z i j := by
  have ha := ae_all_iff.mpr (fun i : Axis => ae_all_iff.mpr
    (fun j : Axis => rareReturn_gapOpening_annular_sum cut D c hL hr hR hf N hN i j))
  filter_upwards [ha] with z hz i j
  rw [rareReturn_gapColourPrimitive, rareReturn_gapColourPrimitive, gapColourPartition, hz i j, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => rareReturn_gapDyadPrimitive_opening c cut D n f z i j)

/-- The laboratory column on the actual input `L • dilate L f` has
the two-leg dilation factor `L³`. -/
theorem rareReturn_gapFirstColumn_scale (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L : ℝ} (hL : 0 < L) (f : Amp) (z : Space3 × Space3) (i j : Axis) :
    rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) (L • dilate L f) z i j =
      ((L ^ 3 : ℝ) : ℂ) * rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f (L • z) i j := by
  have he : rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) (L • dilate L f) z i j =
      (L : ℂ) * rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) (dilate L f) z i j := by
    simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add,
      Pi.smul_apply, Complex.real_smul]
    ring
  rw [he, rareReturn_gapOpening_single_scale c cut D hL, ← mul_assoc, ← Complex.ofReal_mul,
    show L * L ^ 2 = L ^ 3 by ring]

private theorem gapFirstColumn_integral_scale (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L : ℝ} (hL : 0 < L) (f : Amp) (u : realFrameSpace) :
    (∫ p, orderedPairTest (configuration (dilationFrame hL u))
      (rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) (L • dilate L f)) p) =
      ∫ p, orderedPairTest (configuration u)
        (rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f) p := by
  let F := orderedPairTest (configuration u)
    (rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f)
  let _ : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hDim : Module.finrank ℝ (Space3 × Space3) = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hpow : L ^ (3/2 : ℝ) * L ^ (3/2 : ℝ) = L ^ 3 := by
    rw [← Real.rpow_add hL, show (3/2 : ℝ) + 3/2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = ∫ p, (L ^ 6 : ℝ) • F (L • p) := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dilationFrame_configuration hL u),
        Measure.quasiMeasurePreserving_snd.ae (dilationFrame_configuration hL u)] with p hp hq
      simp only [F, orderedPairTest, hp, hq, dilate, rareReturn_gapFirstColumn_scale c cut D hL,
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

private theorem gapFirstColumn_lab_annular {L r R : ℝ} (hL : 0 < L) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
    ∀ᵐ k ∂volume, (L • dilate L f) k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hf]
    with k hk hval
  have hne : f (L • k) sc ≠ 0 := fun h => hval (by simp [dilate, h])
  have hk' := hk hne
  rw [norm_smul, Real.norm_of_nonneg hL.le] at hk'
  exact ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hk'.1),
    (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hk'.2)⟩

/-- If the actual two translated-count generators have their prescribed
pure Wick graph columns on the opening single, the sum of their first
rotation columns is exactly the canonical comoving gap pair. The
generator wave premise is given separately for each colour and before
its rotation phase. -/
theorem rareReturn_gapFirstColumn_eq {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    {f : Amp} (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    (N : ℕ) (hN : L/r ≤ cutDyad D.first N) {q₀ q₁ v : H.E}
    (hq₀ : S.wave 2 q₀ =ᵐ[volume]
      tensorScalarSector (rareReturn_gapColourPrimitive c cut D 0 N (L • dilate L f)))
    (hq₁ : S.wave 2 q₁ =ᵐ[volume]
      tensorScalarSector (rareReturn_gapColourPrimitive c cut D 1 N (L • dilate L f)))
    (hzero : ∀ n, n ≠ 2 → S.wave n q₀ =ᵐ[volume] 0 ∧ S.wave n q₁ =ᵐ[volume] 0)
    (hv₂ : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D L) f)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    (S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • (q₀ + q₁)) = v := by
  let a := (-1 / (c.hbar : ℂ)) * Complex.I
  let q := a • (q₀ + q₁)
  have hq₂ : S.wave 2 q =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) (L • dilate L f) := by
    have hcolour := rareReturn_gapFirstColumn_twoColours c cut D hL hr hR
      (gapFirstColumn_lab_annular hL hf) N hN
    have hswap : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
      Measure.measurePreserving_swap
    filter_upwards [S.wave_smul 2 a (q₀+q₁), S.wave_add 2 q₀ q₁, hq₀, hq₁,
      pairMomenta_preserving.quasiMeasurePreserving.ae hcolour,
      (hswap.comp pairMomenta_preserving).quasiMeasurePreserving.ae hcolour] with k hm ha h₀ h₁ hTs hSt
    rw [show q = a • (q₀ + q₁) by rfl, hm]
    funext s
    simp only [Pi.smul_apply, ha, Pi.add_apply, h₀, h₁, smul_eq_mul]
    simp only [pairMomenta_apply, Function.comp_apply] at hTs hSt
    rcases hs₀ : s 0 with ⟨i, j⟩ | u <;> rcases hs₁ : s 1 with ⟨p, l⟩ | w
    all_goals simp only [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, hs₀, hs₁,
      zero_add, mul_zero]
    · rw [← add_div, ← mul_div_assoc, hTs i j]
    · rw [← add_div, ← mul_div_assoc, hSt p l]
  have hqz (n : ℕ) (hn : n ≠ 2) : S.wave n q =ᵐ[volume] 0 := by
    filter_upwards [S.wave_smul n a (q₀+q₁), S.wave_add n q₀ q₁, (hzero n hn).1, (hzero n hn).2]
      with k hm ha h₀ h₁
    simp only [q, hm, ha, h₀, h₁, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, add_zero, smul_zero]
  change (S.scaling L).symm q = v
  apply eqByTotal (config_total S)
  intro u
  rw [← LinearIsometryEquiv.inner_map_map (S.scaling L), LinearIsometryEquiv.apply_symm_apply,
    S.scalingLaw L hL _ (config_valid u),
    S.expVec_congr (dilate_valid hL (config_valid u)) (config_valid _)
      (dilationFrame_configuration hL u).symm]
  rw [rareReturn_pair_coherent S (config_valid _) _ hq₂ hqz,
    gapFirstColumn_integral_scale c cut D hL,
    ← rareReturn_pair_coherent S (config_valid u) _ hv₂ hv₀]

end QG.Scalar.Fields
