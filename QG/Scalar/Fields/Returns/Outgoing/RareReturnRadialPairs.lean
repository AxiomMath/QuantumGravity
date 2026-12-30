import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
import QG.Scalar.Fields.Returns.Gap.RareReturnGapAnnular
import QG.Scalar.Fields.Returns.Closing.RareReturnAnnularScale

/-! The physical shear and gap opening kernels have a logarithmic comoving
energy ceiling at fixed incident annulus. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Scattering
open QG.Canonical
open private tensorScalarSector tensorScalarValue pairMomenta_preserving pairMomenta_apply
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private incident_pair_ae from QG.Scalar.Fields.Returns.Gap.RareReturnGapAnnular
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_le_stage from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

variable {c : Constants} {x : Realized c}

private theorem rareReturn_openingPair_boundedEnergy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {v : x.H.E} {A G : Space3 × Space3 → ℝ} {f : Amp} {D : ℝ}
    (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c A G f)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0)
    (hK : ∀ᵐ z : Space3 × Space3 ∂volume, D < c.hbar * (‖z.1‖ + ‖z.2‖) →
      ∀ i j, rareReturn_openingPairKernel c A G f z i j = 0) :
    boundedEnergy x D v ∧ finiteCount x 2 v := by
  have hswap := (Measure.measurePreserving_swap (α := Space3) (β := Space3)
    (μ := volume) (ν := volume)).comp pairMomenta_preserving
  change ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0 at hv₀
  have hF' (n : ℕ) : x.F.wave n v = S.wave n v := by rw [hF]; rfl
  refine ⟨(boundedEnergy_iff D v).mpr fun n => ?_,
    (finiteCount_iff 2 v).mpr fun n hn => by simpa only [hF'] using hv₀ n (by omega)⟩
  by_cases hn : n = 2
  · subst n
    filter_upwards [hv, pairMomenta_preserving.quasiMeasurePreserving.ae hK,
      hswap.quasiMeasurePreserving.ae hK] with k hw hK₁ hK₂ hE
    have hE' : D < c.hbar * (‖k 0‖ + ‖k 1‖) := by
      simp only [freeTotal, Fin.sum_univ_two, Prod.fst_add] at hE
      change D < c.hbar * ‖k 0‖ + c.hbar * ‖k 1‖ at hE
      simpa only [mul_add] using hE
    have h₁ : ∀ i j, rareReturn_openingPairKernel c A G f (k 0, k 1) i j = 0 := by
      simpa only [pairMomenta_apply] using hK₁ (by simpa only [pairMomenta_apply] using hE')
    have h₂ : ∀ i j, rareReturn_openingPairKernel c A G f (k 1, k 0) i j = 0 := by
      simpa only [Function.comp_apply, pairMomenta_apply, Prod.swap_prod_mk] using hK₂ (by
        change D < c.hbar * (‖k 1‖ + ‖k 0‖)
        rwa [add_comm])
    rw [hF', hw]
    funext s
    rcases hs₀ : s 0 with ⟨i, j⟩ | u <;> rcases hs₁ : s 1 with ⟨p, l⟩ | w <;>
      simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, hs₀, hs₁, h₁, h₂]
  · filter_upwards [hv₀ n hn] with k hk _
    simpa only [hF', Pi.zero_apply] using hk

/-- The laboratory shear pair from an annular input has a comoving ceiling
of order the square root of the logarithm, on the unchanged carrier. -/
theorem rareReturn_radial_shear_pair_ceiling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) {L r M : ℝ} (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ M) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)
    {v : x.H.E} (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    boundedEnergy x ((4*c.hbar*(1+M)*rareReturn_annularLog r L)/L) v ∧ finiteCount x 2 v := by
  apply rareReturn_openingPair_boundedEnergy S hF hv hv₀
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hf
  filter_upwards [incident_pair_ae hf, incident_pair_ae hneg] with z h₁ h₂ hE i j
  by_cases hcut : rareShearFilter cut 1 z = 0
  · simp [rareReturn_openingPairKernel, hcut]
  have hsharp : f (z.1+z.2) sc = 0 ∧ f (-(z.1+z.2)) sc = 0 := by
    by_contra h
    have hleg : r/L ≤ ‖planeTriple z 2‖ ∧ ‖planeTriple z 2‖ ≤ M/L := by
      rw [show planeTriple z 2 = -(z.1+z.2) by change -z.1-z.2 = _; abel]
      by_cases hp : f (z.1+z.2) sc = 0
      · exact h₂ (fun hn => h ⟨hp, hn⟩)
      · simpa only [norm_neg] using h₁ hp
    have hw : cut.weight (planeTriple z) ≠ 0 := by simpa [rareShearFilter] using hcut
    have e₀ := (rareReturn_cutoff_annular_scale cut hr hM hL (planeTriple z) hw 2 hleg 0).2
    have e₁ := (rareReturn_cutoff_annular_scale cut hr hM hL (planeTriple z) hw 2 hleg 1).2
    change ‖z.1‖ ≤ _ at e₀
    change ‖z.2‖ ≤ _ at e₁
    have htotal := mul_le_mul_of_nonneg_left (add_le_add e₀ e₁) c.quantum.le
    apply (not_le_of_gt hE)
    exact htotal.trans_eq (by ring)
  simp only [rareReturn_openingPairKernel, hsharp.1, hsharp.2, map_zero, add_zero, zero_div,
    Pi.zero_apply, Complex.ofReal_zero, mul_zero]

private theorem rareReturn_gap_shell_energy (cut : ShearCut) (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t)
    {L r M : ℝ} (hL : 0 < L) (hr : 0 < r) (hM : 0 < M) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) :
    ∀ᵐ z : Space3 × Space3 ∂volume, ∀ n : ℕ,
      rareReturn_gapShell cut D n z ≠ 0 → f (z.1+z.2) sc ≠ 0 →
      c.hbar * (‖z.1‖ + ‖z.2‖) ≤ (8*c.hbar*M*(5 + Real.log (L/r) / Real.log 2))/L := by
  filter_upwards [ae_all_iff.mpr (fun n => rareReturn_gapShell_annular_window cut D n hL hr hM hf)]
    with z hz n hd hfz
  let t := cutDyad D.first n
  let w := gapStageWidth D t
  obtain ⟨hlo,hhi⟩ : L / (4*M) < t*w ∧ t < L/r := hz n hd hfz
  obtain ⟨_,hw,hleg,_⟩ := rareReturn_gapShell_support cut D n z hd
  have ht : 0 < t := cutDyad_pos _ _
  have ht₁ : 1 ≤ t := one_le_pow₀ (by norm_num)
  have hw' : w ≤ 5 + Real.log (L/r) / Real.log 2 := by
    have hs := rareReturn_gapStage_le_log D T h₃ hGrow hStage ht₁
    have hl := Real.log_le_log ht hhi.le
    have hd := div_le_div_of_nonneg_right hl (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hb := gapWidth_le_stage D t
    dsimp only [w] at *
    linarith only [hs, hd, hb]
  have hratio : t⁻¹ ≤ 4*M*w/L := by
    rw [inv_eq_one_div, div_le_div_iff₀ ht hL]
    have hh := (div_lt_iff₀ (show 0 < 4*M by positivity)).mp hlo
    nlinarith only [hh]
  have he₀ : ‖z.1‖ ≤ t⁻¹ := (hleg 0).2.le
  have he₁ : ‖z.2‖ ≤ t⁻¹ := (hleg 1).2.le
  calc
    _ ≤ c.hbar * (t⁻¹ + t⁻¹) := mul_le_mul_of_nonneg_left (add_le_add he₀ he₁) c.quantum.le
    _ ≤ c.hbar * (4*M*w/L + 4*M*w/L) :=
      mul_le_mul_of_nonneg_left (add_le_add hratio hratio) c.quantum.le
    _ = (8*c.hbar*M*w)/L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by positivity [c.quantum])) hL.le

/-- The laboratory splitting pair has a logarithmic comoving ceiling under
the same stage rule used to sum its actual dyads. -/
theorem rareReturn_radial_gap_pair_ceiling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t)
    {L r M : ℝ} (hL : 0 < L) (hr : 0 < r) (hM : 0 < M) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)
    {v : x.H.E} (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) f)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    boundedEnergy x ((8*c.hbar*M*(5 + Real.log (L/r) / Real.log 2))/L) v ∧ finiteCount x 2 v := by
  apply rareReturn_openingPair_boundedEnergy S hF hv hv₀
  filter_upwards [rareReturn_gap_shell_energy (c := c) cut D T h₃ hGrow hStage hL hr hM hf]
    with z hz hE i j
  by_cases hfz : f (z.1+z.2) sc = 0
  · simp [rareReturn_openingPairKernel, hfz]
  have hsum : rareGapFilter cut D 1 z = 0 := by
    have hzero (n : ℕ) : rareReturn_gapShell cut D n z = 0 :=
      by_contra fun hd => (not_le_of_gt hE) (hz n hd hfz)
    have hsum : (∑' n, rareReturn_gapShell cut D n z) = 0 := by simp only [hzero, tsum_zero]
    simpa only [rareGapFilter, inv_one, one_smul, rareReturn_gapShell] using hsum
  simp [rareReturn_openingPairKernel, hsum]

end QG.Scalar.Fields
