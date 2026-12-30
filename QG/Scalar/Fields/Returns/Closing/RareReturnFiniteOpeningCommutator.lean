import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalGenerator
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral
import QG.Scalar.Fields.Returns.Closing.RareReturnHilbertOpeningSource

/-! The physical free-energy commutator on the actual finite opening row. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private tensorScalarSector tensorScalarValue wave_sub_ae from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private physicalOpeningShell_kernel from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrefix
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private freeTotal_one from QG.Scalar.Fields.Returns.Laws.RareSingle
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private gapClip gapClip_eq openingGap_clip_borel
  from QG.Scalar.Fields.Returns.Closing.RareReturnHilbertOpeningSource

private def finiteOpeningFilter (cut : ShearCut) (D : RareGapCut) (N : ℕ)
    (q : Space3 × Space3) : ℝ :=
  ∑ n ∈ Finset.range N, rareReturn_gapShell cut D n q

private theorem finiteOpening_wave {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (N : ℕ) {u : H.E} {g : Amp}
    (hu : S.wave 1 u =ᵐ[volume] rareSingleSector g) :
    S.wave 2 (rareReturn_ordered_physicalOpening S c cut D (Finset.range N) u) =ᵐ[volume]
      rareReturn_openingPairSector c 0 (finiteOpeningFilter cut D N) g := by
  let V (n : ℕ) := rareReturn_ordered_physicalOpeningShell S c cut D n u
  simp only [rareReturn_ordered_physicalOpening, sum_apply]
  have hAll := ae_all_iff.mpr fun n => physicalOpeningShell_kernel S c cut D n hu
  have hKernel (q : Space3 × Space3) (i j : Axis) :
      (∑ n ∈ Finset.range N, rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) g q i j) =
        rareReturn_openingPairKernel c 0 (finiteOpeningFilter cut D N) g q i j := by
    simp only [rareReturn_openingPairKernel, finiteOpeningFilter, Pi.zero_apply, Complex.ofReal_zero,
      zero_mul, zero_add, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  filter_upwards [wave_sum S (Finset.range N) V 2, hAll] with k hk hV
  rw [hk]
  funext s
  simp only [Finset.sum_apply, V, hV]
  rcases h₀ : s 0 with ⟨i,j⟩ | a <;> rcases h₁ : s 1 with ⟨l,m⟩ | b
  all_goals simp only [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, h₀, h₁]
  · simp
  · rw [← Finset.sum_div, hKernel]
  · rw [← Finset.sum_div, hKernel]
  · simp

private theorem finiteOpening_filter_support (cut : ShearCut) (D : RareGapCut) (N : ℕ)
    (q : Space3 × Space3) (hq : finiteOpeningFilter cut D N q ≠ 0) :
    ‖q.1‖ + ‖q.2‖ ≤ 2 := by
  obtain ⟨n, _, hn⟩ : ∃ n ∈ Finset.range N, rareReturn_gapShell cut D n q ≠ 0 := by
    by_contra! hz
    exact hq (Finset.sum_eq_zero hz)
  have ht : (1 : ℝ) ≤ cutDyad D.first n := one_le_pow₀ (by norm_num)
  have hf (i : Fin 3) : ‖planeTriple q i‖ ≤ 1 :=
    ((rareReturn_gapShell_support cut D n q hn).2.2.1 i).2.le.trans (inv_le_one_of_one_le₀ ht)
  have h₀ : ‖q.1‖ ≤ 1 := hf 0
  have h₁ : ‖q.2‖ ≤ 1 := hf 1
  linarith

private theorem finiteOpening_energy_support {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (N : ℕ) {u : H.E} {g : Amp}
    (hu : S.wave 1 u =ᵐ[volume] rareSingleSector g) (m : ℕ) :
    let v := rareReturn_ordered_physicalOpening S c cut D (Finset.range N) u
    ∀ᵐ k ∂volume, 2*c.hbar < (freeTotal c.hbar k).1 → S.wave m v k = 0 := by
  intro v
  by_cases hm : m = 2
  · subst m
    filter_upwards [finiteOpening_wave S c cut D N hu] with k hk hE
    have hLen : 2 < ‖k 0‖ + ‖k 1‖ := by
      rw [freeTotal_time, Fin.sum_univ_two, ← mul_add, mul_comm 2 c.hbar] at hE
      exact lt_of_mul_lt_mul_left hE c.quantum.le
    have hf : finiteOpeningFilter cut D N (k 0,k 1) = 0 := by
      by_contra h
      exact hLen.not_ge (finiteOpening_filter_support cut D N (k 0,k 1) h)
    have hf' : finiteOpeningFilter cut D N (k 1,k 0) = 0 := by
      by_contra h
      apply hLen.not_ge
      have hs := finiteOpening_filter_support cut D N (k 1,k 0) h
      exact (le_trans (le_of_eq (add_comm ‖k 0‖ ‖k 1‖)) hs)
    rw [show S.wave 2 v k = _ from hk]
    funext s
    rcases h₀ : s 0 with ⟨i,j⟩ | a <;> rcases h₁ : s 1 with ⟨l,m⟩ | b <;>
      simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, h₀, h₁,
        rareReturn_openingPairKernel, hf, hf']
  · exact (rareReturn_ordered_physicalOpening_pure S c cut D (Finset.range N) u hm).mono
      fun _ hk _ => hk

private def cappedOpeningEnergy {H : Hilbert} (S : Sectors H) (c : Constants) (B : ℝ) : Op H :=
  (S.fock c.hbar).energy.bounded (fun e => (gapClip B e : ℂ))

private theorem cappedOpeningEnergy_graph {H : Hilbert} (S : Sectors H) (c : Constants)
    {B : ℝ} (hB : 0 ≤ B) (u : H.E)
    (hu : ∀ n, ∀ᵐ k ∂volume, B < (freeTotal c.hbar k).1 → S.wave n u k = 0) :
    Graph ((S.fock c.hbar).energy.operator) u (cappedOpeningEnergy S c B u) := by
  change Graph ((S.fock c.hbar).energy.mult freq) u _
  apply (S.energy_graph freqMeas _ _).mpr
  have hf := openingGap_clip_borel hB
  have hw := (S.energy_graph hf.1 _ _).mp (graphBounded (S.fock c.hbar).energy hf u)
  intro n
  filter_upwards [hw n, hu n] with k hk hz
  change S.wave n (cappedOpeningEnergy S c B u) k = _ at hk
  rw [hk]
  by_cases he : (freeTotal c.hbar k).1 ≤ B
  · have h₀ : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg c.quantum.le (norm_nonneg _)
    rw [gapClip_eq h₀ he]
    rfl
  · rw [hz (lt_of_not_ge he), smul_zero, smul_zero]

private def openingEnergyAmplitude (c : Constants) (g : Amp) : Amp :=
  fun k i => ((c.hbar * ‖k‖ : ℝ) : ℂ) * g k i

private theorem openingEnergy_single_wave {H : Hilbert} (S : Sectors H) (c : Constants)
    {u uE : H.E} {g : Amp} (hE : Graph ((S.fock c.hbar).energy.operator) u uE)
    (hu : S.wave 1 u =ᵐ[volume] rareSingleSector g) :
    S.wave 1 uE =ᵐ[volume] rareSingleSector (openingEnergyAmplitude c g) := by
  filter_upwards [(S.energy_graph freqMeas u uE).mp hE 1, hu] with k h₁ h₂
  rw [h₁, h₂, freeTotal_one]
  rfl

private theorem openingEnergy_wave_zero {H : Hilbert} (S : Sectors H) (c : Constants)
    {u uE : H.E} (hE : Graph ((S.fock c.hbar).energy.operator) u uE) (n : ℕ)
    (hu : S.wave n u =ᵐ[volume] 0) : S.wave n uE =ᵐ[volume] 0 := by
  filter_upwards [(S.energy_graph freqMeas u uE).mp hE n, hu] with k hk h₀
  rw [hk, h₀, Pi.zero_apply, smul_zero]

private theorem openingEnergy_kernel (c : Constants) (G : Space3 × Space3 → ℝ) (g : Amp)
    (q : Space3 × Space3) (i j : Axis) :
    ((c.hbar * (‖q.1‖ + ‖q.2‖) : ℝ) : ℂ) * rareReturn_openingPairKernel c 0 G g q i j -
      rareReturn_openingPairKernel c 0 G (openingEnergyAmplitude c g) q i j =
      ((c.hbar * rareSplitGap q : ℝ) : ℂ) * rareReturn_openingPairKernel c 0 G g q i j := by
  simp only [rareReturn_openingPairKernel, openingEnergyAmplitude, Pi.zero_apply, Complex.ofReal_zero,
    zero_mul, zero_add, rareSplitGap]
  push_cast
  ring

private theorem openingEnergy_difference_wave {H : Hilbert} (S : Sectors H) (c : Constants)
    (G : Space3 × Space3 → ℝ) (g : Amp) {v vE w : H.E}
    (hE : Graph ((S.fock c.hbar).energy.operator) v vE)
    (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 G g)
    (hw : S.wave 2 w =ᵐ[volume] rareReturn_openingPairSector c 0 G (openingEnergyAmplitude c g)) :
    S.wave 2 (vE - w) =ᵐ[volume] tensorScalarSector (fun q i j =>
      ((c.hbar * rareSplitGap q : ℝ) : ℂ) * rareReturn_openingPairKernel c 0 G g q i j) := by
  filter_upwards [wave_sub_ae S 2 vE w, (S.energy_graph freqMeas v vE).mp hE 2, hv, hw]
    with k hk hV h₁ h₂
  rw [hk, Pi.sub_apply, hV, h₁, h₂, freeTotal_time, Fin.sum_univ_two, ← mul_add]
  funext s
  rcases h₀ : s 0 with ⟨i,j⟩ | a <;> rcases h₁ : s 1 with ⟨l,m⟩ | b
  all_goals simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rareReturn_openingPairSector,
    tensorScalarSector, tensorScalarValue, h₀, h₁, freq]
  · simp
  · rw [← mul_div_assoc, ← sub_div, openingEnergy_kernel c G g (k 0,k 1) i j]
  · rw [add_comm ‖k 0‖]
    change ((c.hbar * (‖k 1‖ + ‖k 0‖) : ℝ) : ℂ) *
          (rareReturn_openingPairKernel c 0 G g (k 1,k 0) l m / (Real.sqrt 2 : ℂ)) -
        rareReturn_openingPairKernel c 0 G (openingEnergyAmplitude c g) (k 1,k 0) l m /
          (Real.sqrt 2 : ℂ) = _
    rw [← mul_div_assoc, ← sub_div, openingEnergy_kernel c G g (k 1,k 0) l m]
    rfl
  · simp

private theorem openingEnergy_undilate {H : Hilbert} (S : Sectors H) (c : Constants)
    {L : ℝ} (hL : 0 < L) {v w : H.E}
    (hw : Graph ((S.fock c.hbar).energy.operator) v w) :
    Graph ((S.fock c.hbar).energy.operator) ((S.scaling L).symm v)
      ((L : ℂ) • (S.scaling L).symm w) := by
  let EL := (S.fock (L*c.hbar)).energy
  let E := (S.fock c.hbar).energy
  have hScale : Graph EL.operator v ((L : ℂ) • w) := by
    apply (S.energy_graph (hbar := L*c.hbar) freqMeas _ _).mpr
    intro n
    filter_upwards [S.wave_smul n (L : ℂ) w, (S.energy_graph freqMeas v w).mp hw n]
      with k hk he
    rw [hk, Pi.smul_apply, he, smul_smul]
    simp only [freq, freeTotal_time, mul_assoc, ← Finset.mul_sum, Complex.ofReal_mul]
  have hGraph := (rareReturn_ordered_scaledGraph S c hL 1 v ((L : ℂ) • w + v)).mp
    ((powerOne EL _ _).mpr hScale)
  apply (powerOne E _ _).mp
  simpa only [map_add, map_smul] using hGraph

/-- On the actual finite physical opening row, the energy commutator has
only the mixed two-particle occupation. The laboratory multiplier is
the outgoing energy minus the energy of the incident total momentum.
The corresponding comoving energy graphs carry one factor of L. -/
theorem rareReturn_finiteOpening_commutator {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (N : ℕ) {L : ℝ} (hL : 0 < L)
    {a aE : H.E} {g : Amp} (ha : S.wave 1 a =ᵐ[volume] rareSingleSector g)
    (haE : Graph ((S.fock c.hbar).energy.operator) a aE) :
    let E := (S.fock c.hbar).energy
    let O := rareReturn_ordered_physicalOpening S c cut D (Finset.range N)
    let V := (S.scaling L).symm
    ∃ b, Graph E.operator (O a) b ∧
      Graph E.operator (V a) ((L : ℂ) • V aE) ∧
      Graph E.operator (V (O a)) ((L : ℂ) • V b) ∧
      ((L⁻¹ : ℝ) : ℂ) • ((L : ℂ) • V b - V (O (V.symm ((L : ℂ) • V aE)))) =
        V (b - O aE) ∧
      (S.wave 2 (b - O aE) =ᵐ[volume] tensorScalarSector (fun q i j =>
        ((c.hbar * rareSplitGap q : ℝ) : ℂ) *
          rareReturn_openingPairKernel c 0 (finiteOpeningFilter cut D N) g q i j)) ∧
      ∀ m, m ≠ 2 → S.wave m (b - O aE) =ᵐ[volume] 0 := by
  intro E O V
  let b := cappedOpeningEnergy S c (2*c.hbar) (O a)
  have hb := cappedOpeningEnergy_graph S c (show 0 ≤ 2*c.hbar by positivity [c.quantum.le])
    (O a) (finiteOpening_energy_support S c cut D N ha)
  refine ⟨b, hb, openingEnergy_undilate S c hL haE, openingEnergy_undilate S c hL hb, ?_, ?_, ?_⟩
  · simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, ← smul_sub, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne', Complex.ofReal_one, one_smul, map_sub]
  · exact openingEnergy_difference_wave S c _ g hb (finiteOpening_wave S c cut D N ha)
      (finiteOpening_wave S c cut D N (openingEnergy_single_wave S c haE ha))
  · intro m hm
    have hz := openingEnergy_wave_zero S c hb m
      (rareReturn_ordered_physicalOpening_pure S c cut D (Finset.range N) a hm)
    simpa only [sub_zero] using (wave_sub_ae S m b (O aE)).trans
      (hz.sub (rareReturn_ordered_physicalOpening_pure S c cut D (Finset.range N) aE hm))

/-- The signed finite generator acts by the same opening row with its
prescribed upward phase on a sole occupation-one input. -/
theorem rareReturn_finiteOpening_signedLow_on_single {H : Hilbert} (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (N : ℕ) (A : Op H) {a : H.E}
    (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    let O := rareReturn_ordered_physicalOpening S c cut D (Finset.range N)
    rareReturn_ordered_physicalSignedLow S ((-Complex.I) • O) ((-Complex.I) • A) a =
      (-Complex.I) • O a := by
  intro O
  have h₁ := rareReturn_ordered_physical_pure S 1 ha
  have h₂ := rareReturn_ordered_physical_pure S 2
    (fun m hm => rareReturn_ordered_physicalOpening_pure S c cut D (Finset.range N) a hm)
  rw [rareReturn_ordered_physicalSignedLow_eq, rareReturn_ordered_first_single S O A h₁,
    orderedRaise_apply, h₁, h₂]

end QG.Scalar.Fields
