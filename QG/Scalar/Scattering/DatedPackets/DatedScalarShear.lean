import QG.Scalar.Fields.Returns.Gap.RareReturnBareSector
import QG.Scalar.Scattering.Products.MarkOccupations
import QG.Scalar.Scattering.Products.OrderedAnnular
import QG.Scalar.Scattering.DatedPackets.DatedFlightMark

/-! The scalar opening of the ordered vertex after inverse dilation. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private datedFlight_shift_component from QG.Scalar.Scattering.DatedPackets.DatedFlightMark
open private orderedCount_wave_same orderedCount_wave_other
  from QG.Scalar.Scattering.Products.OrderedPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private tensorScalarSector tensorScalarValue wave_sub_ae from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters

variable {c : Constants} {x : Realized c}

private theorem datedScalar_single_polar (p : Packets x) {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Amplitude f) :
    p.single f = (2 : ℂ)⁻¹ •
      (Complex.I • orderedShift S f + orderedShift S (Complex.I • f)) := by
  let a (u : Amp) := undoScalar (shiftAmp u)
  have hShift (u : Amp) (hu : Amplitude u) : Amplitude (a u) ∧
      orderedShift S u = p.single (a u) := by
    have ha : Amplitude (a u) := undo_valid (shift_real hu).1
    refine ⟨ha, ?_⟩
    rw [orderedShift, orderedPower_single p S hF]
    exact (single_eq_iff p (config_valid _) ha).mpr (undo_congr (shift_rep hu))
  have hPolar : (2 : ℂ)⁻¹ • (Complex.I • a f + a (Complex.I • f)) = f := by
    funext k i
    simp only [a, Pi.smul_apply, Pi.add_apply, smul_eq_mul, datedFlight_shift_component,
      mate_smul_apply, Complex.conj_I]
    split <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  obtain ⟨ha, e⟩ := hShift f hf
  obtain ⟨haI, eI⟩ := hShift (Complex.I • f) (amplitude_smul _ hf)
  rw [e, eI, ← single_linear p ha haI, ← single_smul p (amplitude_add (amplitude_smul _ ha) haI),
    hPolar]

private theorem datedScalar_real_wave (p : Packets x) {S : Sectors x.H} {A : Shear c}
    {T : Op x.H} (hT : OrderedVertex S A T) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {g : Amp} (hg : Amplitude g) (hs : ScalarOnly g) :
    S.wave 2 ((S.scaling L).symm (Complex.I •
      orderedCount S 2 (T (orderedShift S (L • dilate L g))))) =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 g := by
  let f := L • dilate L g
  have hf : Amplitude f := line_valid (dilate_valid hL hg) L
  obtain ⟨q, hq, hOther, hLine⟩ := cutLine_pair_column p A S B hF hf
  have hQ : orderedCount S 2 q = q := by
    rw [hF] at hOther
    apply S.ext
    intro n
    by_cases hn : n = 2
    · subst n
      exact orderedCount_wave_same S 2 q
    · exact (orderedCount_wave_other S hn q).trans (hOther n hn).symm
  have hOpen := OrderedVertex.opening_cut p hT B hF hf
  rw [orderedOpening, ContinuousLinearMap.comp_apply, hLine, add_sub_cancel_left] at hOpen
  have hAdj := congrArg (fun v => (orderedSplit S 1 1).adjoint v) hOpen
  change (orderedSplit S 1 1).adjoint (orderedSplit S 1 1 (T (orderedShift S f))) =
    (orderedSplit S 1 1).adjoint ((-Complex.I) •
      orderedSplit S 1 1 ((-Complex.I / (c.hbar : ℂ)) • q)) at hAdj
  rw [map_smul, orderedSplit_adjoint, orderedSplit_adjoint, map_smul, hQ] at hAdj
  change (2 : ℂ) • orderedCount S 2 (T (orderedShift S f)) =
    (-Complex.I) • ((2 : ℂ) • ((-Complex.I / (c.hbar : ℂ)) • q)) at hAdj
  rw [smul_comm (-Complex.I) (2 : ℂ)] at hAdj
  have hCount := smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hAdj
  change S.wave 2 ((S.scaling L).symm (Complex.I • orderedCount S 2
    (T (orderedShift S f)))) =ᵐ[volume] _
  rw [hCount, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    show -Complex.I / (c.hbar : ℂ) = (-1 / (c.hbar : ℂ)) * Complex.I by ring]
  exact (rareReturn_bare_opening_wave A S B hL hg hs hq).1

/-- Complex polarization isolates the scalar opening of the bounded ordered vertex. -/
theorem datedScalar_shear (p : Packets x) {S : Sectors x.H} {A : Shear c}
    {T : Op x.H} (hT : OrderedVertex S A T) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {g : Amp} (hg : Amplitude g) (hs : ScalarOnly g) :
    S.wave 2 ((S.scaling L).symm (orderedCount S 2 (T (p.single (L • dilate L g))))) =ᵐ[volume]
      (2 : ℂ)⁻¹ • (rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 g -
        Complex.I • rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 (Complex.I • g)) := by
  let f := L • dilate L g
  let P (v : x.H.E) := orderedCount S 2 (T v)
  let V (a : Amp) := (S.scaling L).symm (Complex.I • P (orderedShift S (L • dilate L a)))
  have hf : Amplitude f := line_valid (dilate_valid hL hg) L
  have hDilate : L • dilate L (Complex.I • g) = Complex.I • f := by
    rw [dilate_smul_amp, smul_comm]
  have hPolar : (S.scaling L).symm (P (p.single f)) =
      (2 : ℂ)⁻¹ • (V g - Complex.I • V (Complex.I • g)) := by
    rw [datedScalar_single_polar p hF hf]
    simp only [V, hDilate, f, P, map_add, map_smul, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add]
  have hsI : ScalarOnly (Complex.I • g) := by
    filter_upwards [hs] with k hk i j
    simp only [Pi.smul_apply, hk i j, smul_zero]
  have hw : S.wave 2 (V g) =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 g :=
    datedScalar_real_wave p hT B hF hL hg hs
  have hwI : S.wave 2 (V (Complex.I • g)) =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 (Complex.I • g) :=
    datedScalar_real_wave p hT B hF hL (amplitude_smul _ hg) hsI
  change S.wave 2 ((S.scaling L).symm (P (p.single f))) =ᵐ[volume] _
  rw [hPolar]
  refine (S.wave_smul 2 _ _).trans (EventuallyEq.const_smul ?_ _)
  exact (wave_sub_ae S 2 _ _).trans (hw.sub ((S.wave_smul 2 _ _).trans (hwI.const_smul _)))

private theorem datedScalar_shear_polar (c : Constants) (F : Space3 × Space3 → ℝ) (g : Amp) :
    (2 : ℂ)⁻¹ • (rareReturn_openingPairSector c F 0 g -
      Complex.I • rareReturn_openingPairSector c F 0 (Complex.I • g)) =
      tensorScalarSector (fun z i j =>
        rarePairPrefactor c z i j * ((F z : ℂ) *
          (g (z.1 + z.2) sc / ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)))) := by
  have hKernel (z : Space3 × Space3) (i j : Axis) :
      (2 : ℂ)⁻¹ * (rareReturn_openingPairKernel c F 0 g z i j -
        Complex.I * rareReturn_openingPairKernel c F 0 (Complex.I • g) z i j) =
      rarePairPrefactor c z i j * ((F z : ℂ) *
        (g (z.1 + z.2) sc / ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ))) := by
    simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      add_zero, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, div_eq_mul_inv]
    ring_nf
    rw [Complex.I_sq]
    ring
  funext k s
  rcases h₀ : s 0 with ⟨i, j⟩ | a <;> rcases h₁ : s 1 with ⟨l, m⟩ | b <;>
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, rareReturn_openingPairSector,
      tensorScalarSector, tensorScalarValue, h₀, h₁, mul_zero, sub_zero]
  all_goals rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc, hKernel]

/-- The polarized shear contains only the positive scalar amplitude.
The tensor–scalar occupation uses the ordered normalization (1 / √2). -/
theorem datedScalar_shear_positive (p : Packets x) {S : Sectors x.H} {A : Shear c}
    {T : Op x.H} (hT : OrderedVertex S A T) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {g : Amp} (hg : Amplitude g) (hs : ScalarOnly g) :
    S.wave 2 ((S.scaling L).symm (orderedCount S 2 (T (p.single (L • dilate L g))))) =ᵐ[volume]
      tensorScalarSector (fun z i j =>
        rarePairPrefactor c z i j * ((rareShearFilter A.cut L z : ℂ) *
          (g (z.1 + z.2) sc / ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)))) := by
  simpa only [datedScalar_shear_polar] using datedScalar_shear p hT B hF hL hg hs

end QG.Scalar.Scattering
