import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical
import QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-! The physical scalar-incoming splitting vertex in the signed opening wait. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private freeFlight_cis from QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private cis_comp_hasDerivAt from QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-- The opening column of the two-colour rotation acquires the splitting
energy difference under the free generator commutator. In the comoving
momentum variables that difference is the physical gap divided by `L`. -/
theorem rareReturn_openingGap_energyKernel (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {L : ℝ} (hL : 0 < L) (f : Amp) (q : Space3 × Space3) (i j : Axis) :
    ((c.hbar * rareSplitGap q / L : ℝ) : ℂ) *
        rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f q i j =
      (rareGapFilter cut D L q : ℂ) * rareReturn_scalarSplitVertex c q i j *
        f (q.1 + q.2) sc / (L : ℂ) := by
  by_cases hδ : rareSplitGap q = 0
  · rw [hδ, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
      rareReturn_gapFilter_zero cut D hL hδ, Complex.ofReal_zero, zero_mul, zero_mul, zero_div]
  · rw [rareReturn_gapOpeningKernel_of_rotation c cut D hL]
    simp only [rareReturn_scalarSplitVertex, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hδ, Complex.ofReal_ne_zero.mpr hL.ne']

/-- On the original ordered tensor--scalar plane the carried trial source
is the literal physical cubic vertex, with the continued incident leg
and the original signed remaining flight. Its integral gives the
prescribed pure splitting-gap closing column. This identity preserves
both signs of the wait and includes zero duration. -/
theorem rareReturn_closing_openingGap_kernel_integral (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {L : ℝ} (hL : 0 < L) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (q : Space3 × Space3) (hq : q.1 ≠ 0) (i j : Axis) :
    let f := amplitude c.hbar z
    let A := ‖q.1‖ + ‖q.2‖
    let V := relativeEntry_wickShell_physicalVertex c (tt i j) sc sc (wickVertexPlane q)
    let source (σ : ℝ) := cis (-(T-T*σ)*A) *
      ((rareGapFilter cut D L q : ℂ) * V * freeFlight (T*σ) f (q.1+q.2) sc / (L : ℂ))
    (∫ σ in (0 : ℝ)..1, ((-(L*T)/c.hbar : ℝ) : ℂ) * (Complex.I * source σ)) =
      filteredRarePair c (closingPulse c T z hz) 0 (rareGapFilter cut D L) q i j := by
  intro f A V source
  let K (g : Amp) := rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) g q i j
  let w := ‖q.1+q.2‖
  have hK (σ : ℝ) : K (freeFlight (T*σ) f) = cis (-(T*σ)*w) * K f := by
    simp only [K, rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero,
      zero_mul, zero_add, freeFlight_cis, w]
    ring
  have hV : V = rareReturn_scalarSplitVertex c q i j :=
    relativeEntry_wickShell_physicalScalarIncident_plane c q i j hq
  have hSource (σ : ℝ) : source σ = cis (-(T-T*σ)*A) *
      (((c.hbar * rareSplitGap q / L : ℝ) : ℂ) * K (freeFlight (T*σ) f)) := by
    dsimp only [source]
    rw [hV, rareReturn_openingGap_energyKernel c cut D hL]
  let P (σ : ℝ) := -(cis (-(T-T*σ)*A) * K (freeFlight (T*σ) f))
  let dP (σ : ℝ) := ((-(L*T)/c.hbar : ℝ) : ℂ) * (Complex.I * source σ)
  have hTime (σ : ℝ) : HasDerivAt (fun s : ℝ => T*s) T σ := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id σ).const_mul T
  have hDeriv (σ : ℝ) : HasDerivAt P (dP σ) σ := by
    have hLeft := cis_comp_hasDerivAt (((hTime σ).const_sub T).neg.mul_const A)
    have hRight := (cis_comp_hasDerivAt ((hTime σ).neg.mul_const w)).mul_const (K f)
    simp only [hK, P]
    convert (hLeft.mul hRight).neg using 1
    simp only [dP, hSource, hK, rareSplitGap, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_neg, Pi.neg_apply, neg_neg]
    dsimp only [w, A]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne', Complex.ofReal_ne_zero.mpr hL.ne']
    ring
  have hc : Continuous dP := by
    have hh : dP = fun s => ((-(L*T)/c.hbar : ℝ) : ℂ) * (Complex.I *
        (cis (-(T-T*s)*A) * (((c.hbar * rareSplitGap q / L : ℝ) : ℂ) *
          (cis (-(T*s)*w) * K f)))) := by
      funext s
      simp only [dP, hSource, hK]
    rw [hh]
    unfold cis
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hDeriv σ)
    (hc.intervalIntegrable _ _)]
  have hKNeg : K (-freeFlight T f) = -K (freeFlight T f) := by
    simp only [K, rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      zero_add, Pi.neg_apply, mul_neg]
  have hKZero : K (freeFlight 0 f) = K f := by
    simpa [cis] using hK 0
  have hEnd : P 1 - P 0 = cis (-T*A)*K f + K (-freeFlight T f) := by
    simp only [P, mul_one, sub_self, neg_zero, zero_mul, mul_zero, sub_zero, hKZero, hKNeg]
    simp [cis]
    ring
  rw [hEnd]
  exact rareReturn_openingPairKernel_close c T z hz 0 (rareGapFilter cut D L) q i j

end QG.Scalar.Fields
