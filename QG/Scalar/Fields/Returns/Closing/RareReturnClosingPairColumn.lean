import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearPhysical
import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingBoundary
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral

/-! Fixed-order graphs of the exact bare closing pair. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering
open private rarePlane_smul from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

variable {c : Constants} {x : Realized c}

/-- The two occupied momenta of the bare filtered closing pair have a
logarithmic comoving energy ceiling on the unchanged Fock carrier. -/
private theorem closing_pair_energy_ceiling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ)
    {δ M L : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L)
    (hf : ∀ k, ‖k‖ ∉ Icc δ M → amplitude c.hbar z k = 0)
    {a : x.H.E}
    (ha : S.wave 2 a =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
      (rareShearFilter x.θ.boundary.cut.cut L) 0)
    (ha₀ : ∀ m, m ≠ 2 → S.wave m a =ᵐ[volume] 0) :
    boundedEnergy x (4*c.hbar*(1+M)*rareReturn_annularLog δ L) a := by
  let A := rareShearFilter x.θ.boundary.cut.cut L
  let d := closingPulse c T z hz
  let J := 4*c.hbar*(1+M)*rareReturn_annularLog δ L
  have hKernel (k : Space3 × Space3) (hk : J < c.hbar*(‖k.1‖+‖k.2‖)) (i j : Axis) :
      filteredRarePair c d A 0 k i j = 0 := by
    by_cases hA : A k = 0
    · simp [filteredRarePair, hA]
    have hBand : ‖k.1+k.2‖ ∉ Icc δ M := by
      intro hB
      let l := planeTriple (L⁻¹ • k)
      have hScale (n : Fin 3) : ‖l n‖ = ‖planeTriple k n‖ / L := by
        simp only [l, rarePlane_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hL.le), div_eq_mul_inv, mul_comm]
      have hLeg : δ/L ≤ ‖l 2‖ ∧ ‖l 2‖ ≤ M/L := by
        have he : planeTriple k 2 = -(k.1+k.2) := by
          change -k.1-k.2 = _
          abel
        rw [hScale, he, norm_neg]
        exact ⟨div_le_div_of_nonneg_right hB.1 hL.le, div_le_div_of_nonneg_right hB.2 hL.le⟩
      have hOut (n : Fin 3) : ‖planeTriple k n‖ ≤ 2*(1+M)*rareReturn_annularLog δ L := by
        have hn := (rareReturn_cutoff_annular_scale x.θ.boundary.cut.cut hδ hM hL l hA 2 hLeg n).2
        rw [hScale] at hn
        exact (div_le_div_iff_of_pos_right hL).mp hn
      have h₁ : ‖k.1‖ ≤ 2*(1+M)*rareReturn_annularLog δ L := hOut 0
      have h₂ : ‖k.2‖ ≤ 2*(1+M)*rareReturn_annularLog δ L := hOut 1
      exact hk.not_ge ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) c.quantum.le).trans_eq
        (by dsimp [J]; ring))
    have hZero := congrFun (hf _ hBand) sc
    have hNeg := congrFun (hf (-(k.1+k.2)) (by simpa only [norm_neg] using hBand)) sc
    simp only [d, filteredRarePair, closingPulse_openLeg_positive, closingPulse_openLeg_negative,
      hZero, hNeg, map_zero, mul_zero, add_zero, zero_div, Pi.zero_apply, Complex.ofReal_zero]
  have hWave (n : ℕ) : x.F.wave n a = S.wave n a := by rw [hF]; rfl
  apply (boundedEnergy_iff J a).mpr
  intro m
  by_cases hm : m = 2
  · subst m
    filter_upwards [ha] with k hk hE
    have hE' : J < c.hbar*(‖k 0‖+‖k 1‖) := by
      simpa only [freeTotal, Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_add] using hE
    have h₁ : ∀ i j, filteredRarePair c d A 0 (k 0,k 1) i j = 0 := hKernel _ hE'
    have h₂ : ∀ i j, filteredRarePair c d A 0 (k 1,k 0) i j = 0 := hKernel _ (by
      change J < c.hbar*(‖k 1‖+‖k 0‖)
      rwa [add_comm])
    rw [hWave, hk]
    funext s
    rcases hs₀ : s 0 with ⟨i, j⟩ | u <;> rcases hs₁ : s 1 with ⟨p, l⟩ | w <;>
      simp [filteredRarePairSector, tensorScalarSector, tensorScalarValue, hs₀, hs₁, h₁, h₂, d, A]
  · filter_upwards [ha₀ m hm] with k hk _
    simpa only [hWave, Pi.zero_apply] using hk

private theorem closing_pair_power_of_cap (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {a : x.H.E} {J p : ℝ} (hp : 0 ≤ p) (hJ : 0 ≤ J) (hCap : boundedEnergy x J a) :
    x.F.energy.graphBound p a ((1+J)^p * ‖a‖) := by
  have hWave : ∀ m, x.F.wave m a = S.wave m a := by intro m; rw [hF]; rfl
  have hSupport := (boundedEnergy_iff J a).mp hCap
  rw [hF]
  apply rareReturn_ordered_sectorEnergy_price S c.quantum.le hJ hp
  intro m
  filter_upwards [hSupport m] with k hk hn
  exact le_of_not_gt fun ht => hn (by simpa only [hWave] using hk ht)

/-- At every fixed nonnegative order, the exact positive-phase first
column has a subpower graph price along the original scale sequence. -/
theorem rareReturn_closing_pair_column_graph (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0)) {p : ℝ} (hp : 0 ≤ p) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound p (rareReturn_centeredFreeColumn A S B z T (L n)) (E n) := by
  obtain ⟨δ, M, hδ, hδM, hf⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  let J L := 4*c.hbar*(1+M)*rareReturn_annularLog δ L
  have hJ₀ (L : ℝ) : 0 ≤ J L := by
    have hLog := zero_le_one.trans (le_max_left 1 (Real.sqrt (Real.log (2 + (1 + 2/δ)*L))))
    dsimp only [J]
    positivity [c.quantum, hLog]
  have hJ : subpower atTop id J 0 :=
    radialSubpower_mul (radialSubpower_const _) (rareReturn_scheduledClosing_annularLog_subpower hδ)
  have hCap : subpower atTop id (fun L => (1+J L)^p) 0 :=
    radialSubpower_rpow hp (freePrice_add (radialSubpower_const 1) hJ)
      (Eventually.of_forall fun L => by positivity [hJ₀ L])
  obtain ⟨K, hK, hJet⟩ := rareReturn_closing_nonlinear_bare_jet A S B hx z hz hscalar T
  obtain ⟨_, _, hIdeal⟩ := rareReturn_closing_nonlinear_positive_ideal A S B hx z hz hscalar T L b hsmall hcount
  refine ⟨fun n => (1+J (L n))^p * K (L n), fun ε hε =>
    hsmall.1.eventually ((radialSubpower_mul hCap hK) ε hε), ?_⟩
  filter_upwards [hIdeal, hsmall.1.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hL
  obtain ⟨a, ha, ha₀, hDeriv, _⟩ := hn
  have ha' : rareReturn_centeredFreeColumn A S B z T (L n) = a := hDeriv.deriv
  rw [ha']
  obtain ⟨v, _, hv, hv₀, u, hu, huN⟩ := hJet hL
  have hEq : v = a := by
    apply S.ext
    intro m
    by_cases hm : m = 2
    · subst m
      exact hv.trans ha.symm
    · exact (hv₀ m hm).trans (ha₀ m hm).symm
  have hNorm : ‖a‖ ≤ K (L n) := by
    rw [hEq] at hu
    obtain ⟨y, hy, hyN⟩ := powerMono (S.energyScale c.quantum).nonnegative
      (by norm_num : (0 : ℝ) ≤ 1/2) hu
    rw [← (powerZero _ _ _).mp hy] at hyN
    exact hyN.trans huN
  obtain ⟨y, hy, hyN⟩ := closing_pair_power_of_cap S hF hp (hJ₀ (L n))
    (closing_pair_energy_ceiling S hF z hz T hδ hM hL hf ha ha₀)
  exact ⟨y, hy, hyN.trans (mul_le_mul_of_nonneg_left hNorm (by positivity [hJ₀ (L n)]))⟩

end QG.Scalar.Fields
