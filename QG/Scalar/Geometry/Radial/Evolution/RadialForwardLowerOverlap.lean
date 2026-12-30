import QG.Scalar.Geometry.Radial.Evolution.RadialForwardWeakChart
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardLowerChart
import QG.Scalar.Geometry.MassVariation.UniformSegmentMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalKernel
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactResidual
import QG.Scalar.Geometry.MassVariation.MassRayCompactValueRates

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

open private canonicalSegmentValues_eq from QG.Scalar.Geometry.MassVariation.MassRaySelectedSecant
open private freezeAuxiliaryMultipliers_regular freezeAuxiliaryMultipliers_two auxFields_two_combination from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant

open private canonicalSegmentRates_eq_of_smooth from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalKernel

/-- The original radial weak inverse and its compact-date margin
compare any represented lower-order stationary endpoints. Freezing
the multipliers avoids an extra comparison of the second lapse and
shift along the primal segment. -/
theorem radial_lowerStationary_eq_of_frozenPrimal_close_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    ∃ v > (0 : ℝ), ∃ d > (0 : ℝ), ∀ t ∈ K,
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    ∀ (y : Amp) (a b : Aux),
      SmoothEnergy y → Energy.RegularPoint units y a → Energy.RegularPoint units y b →
      (∀ f ∈ auxFields a, ContDiff ℝ 2 f) → (∀ f ∈ auxFields b, ContDiff ℝ 2 f) →
      (∀ w : TestAux, compactAux w → weakVariation units y a (testAux w) = 0) →
      (∀ w : TestAux, compactAux w → weakVariation units y b (testAux w) = 0) →
      ∀ u z : AuxiliarySlot → ScalarCompletion (s+1+2),
        (∀ q x, dirichletValue (s+1) (u q) x = auxiliarySlot a q x) →
        (∀ q x, dirichletValue (s+1) (z q) x = auxiliarySlot b q x) →
        let f := freezeAuxiliaryMultipliers a b
        let V (c : Aux) (x : Space3) := (baseDensityValues units y c x).coords
        let D (c : Aux) (x : Space3) := (baseDensityRates units y c x).coords
        (Continuous (V a) ∧ Continuous (V f) ∧ Continuous (D a) ∧ Continuous (D f) ∧
          MemLp (D a) 3 volume ∧ MemLp (D f) 3 volume) →
        (∀ x, ‖V a x - V₀ x‖ < v ∧ ‖V f x - V₀ x‖ < v) →
        (lpNorm (D a - D₀) 3 volume < d ∧ lpNorm (D f - D₀) 3 volume < d) →
        a = b := by
  obtain ⟨_,_,B,hB⟩ := A.stationary K hK 6
  let C := max (B 0) 0
  have hC : 0 ≤ C := le_max_right _ _
  let S := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  let Q := C * (2*S)
  have hQ : 0 ≤ Q := mul_nonneg hC (by dsimp only [S]; positivity)
  let ε := 1/(Q+1)
  have hε : 0 < ε := div_pos zero_lt_one (by positivity)
  have hsmall : C * (2 * (S * ε)) < 1 := by
    rw [← mul_assoc 2 S ε, ← mul_assoc C (2*S) ε]
    change Q * (1/(Q+1)) < 1
    rw [mul_one_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨R,hcentre⟩ := continuation_centre_value_margin_on_compact A hK
  obtain ⟨L,hL,hrate⟩ := continuation_centre_rate_spatialWord_bound_on_compact A hK []
  obtain ⟨v,hv,d,hd,hbound⟩ := interpolation_multiplier_bound_of_uniform_close units
    (R := R) zero_lt_one hL hε
  refine ⟨v,hv,d,hd,fun t ht => ?_⟩
  intro V₀ D₀
  obtain ⟨T,hT,hInv⟩ := continuationCentreHessian_inverse A t (hB t ht).2.2.1
  have hCinv (z : WeakAuxiliary) : ‖T.symm z‖ ≤ C * ‖z‖ :=
    (hInv z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hV₀ : Continuous V₀ := ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
  have hD₀ := continuation_centre_rate_spatialJetMemLp A t
  have hD₀bound : lpNorm D₀ 3 volume ≤ L := hrate t ht
  have hcentre' (x : Space3) :
      ‖V₀ x‖ ≤ R ∧ 1 ≤ (DensityValues.ofCoords (V₀ x)).metric.det := hcentre t ht x
  intro y a b hy ha hb hA hB' hZeroA hZeroB u z hu hz f V D hreg hval hrate'
  have h := hbound V₀ D₀ hV₀ (hD₀.smooth 0).continuous (hD₀.memLp []) hD₀bound hcentre'
    (V a) (V f) (D a) (D f) hreg hval hrate'
  refine lower_weak_auxiliary_eq_of_frozenPrimal_kernelBound hy ha hb hA hB' hZeroA hZeroB u z hu hz T
    (continuationCentreHessianCoefficients A t) (canonicalHessianKernel units (A.y t) (A.a t))
    hT (continuationCentreHessianCoefficients_ae A t) hCinv hC hε.le hsmall (fun θ hθ => ?_)
  let c := (1-θ) • a + θ • f
  have hV (x : Space3) : (1-θ) • V a x + θ • V f x =
      (baseDensityValues units y c x).coords := (canonicalSegmentValues_eq hy _ _ θ x).symm
  have hD (x : Space3) : (1-θ) • D a x + θ • D f x =
      (baseDensityRates units y c x).coords :=
    (canonicalSegmentRates_eq_of_smooth ha hA (freezeAuxiliaryMultipliers_two hy ha hb hA hB').2 θ x).symm
  have hrV (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hrD (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
  have hK (i j : AuxiliaryJet) : MemLp (canonicalHessianKernel units y c i j)
      (coefficientExponent i j) volume := by
    change MemLp (fun x => densityJetCoefficient units (baseDensityValues units y c x)
      (baseDensityRates units y c x) i j) (coefficientExponent i j) volume
    simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD] using (h θ hθ).1 i j
  refine ⟨fun i j => (hK i j).toLp _,fun i j => (hK i j).coeFn_toLp,?_⟩
  simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD,canonicalHessianKernel,V₀,D₀,Pi.sub_def]
    using (h θ hθ).2

/-- Restricting a completed auxiliary representative preserves the
literal physical field on the whole spatial domain. -/
theorem lower_dirichletValue_forget {p q : ℕ} (h : p ≤ q) (v : ScalarCompletion (q+2)) :
    dirichletValue p (dirichletForget (Nat.add_le_add_right h 2) v) = dirichletValue q v := by
  refine (dense_scalar (q+2)).induction_on v
    (isClosed_eq ((dirichletValue p).continuous.comp (dirichletForget _).continuous)
      (dirichletValue q).continuous) ?_
  intro f
  ext x
  simp only [dirichletForget_test, dirichletValue_test]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On the common chart domain the literal solve and the lower-order
stationary graph agree whenever their actual frozen physical fields
fit the weak inverse neighbourhood. The order-six upper chart is the
one supplied by the buffered motion. -/
theorem radial_forward_lower_chart_overlap
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {s : ℕ}
    (hOrder : s+3 ≤ 6) :
    ∃ v > (0 : ℝ), ∃ k > (0 : ℝ), ∀ t ∈ K,
      ∀ {d₆ dₗ : ℝ} {B₆ Bₗ : ℕ → ℝ} {solve : Amp → Aux},
        Canonical.BH.onBranch (A.y t) (A.a t) 6 d₆ B₆ (A.solve t) →
        Canonical.BH.onBranch (A.y t) (A.a t) (s+3) dₗ Bₗ solve →
        ∀ Y, SmoothEnergy Y → xNorm 6 (Y - A.y t) < d₆ →
          xNorm (s+3) (Y - A.y t) < dₗ →
          let a := solve Y
          let b := A.solve t Y
          let f := freezeAuxiliaryMultipliers a b
          let V (c : Aux) (x : Space3) := (baseDensityValues units Y c x).coords
          let D (c : Aux) (x : Space3) := (baseDensityRates units Y c x).coords
          let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
          let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
          (Continuous (V a) ∧ Continuous (V f) ∧ Continuous (D a) ∧ Continuous (D f) ∧
            MemLp (D a) 3 volume ∧ MemLp (D f) 3 volume) →
          (∀ x, ‖V a x - V₀ x‖ < v ∧ ‖V f x - V₀ x‖ < v) →
          (lpNorm (D a-D₀) 3 volume < k ∧ lpNorm (D f-D₀) 3 volume < k) →
          solve Y = A.solve t Y := by
  obtain ⟨v, hv, k, hk, hUnique⟩ := radial_lowerStationary_eq_of_frozenPrimal_close_on_compact A hK s
  refine ⟨v,hv,k,hk,fun t ht d₆ dₗ B₆ Bₗ solve hSix hLow Y hY hNearSix hNearLow => ?_⟩
  intro a b f V D V₀ D₀ hReg hVal hRate
  have ha : Energy.Stationary units Y 0 a := (hLow.2 Y hY hNearLow).1
  have hb : Energy.Stationary units Y 0 b := (hSix.2 Y hY hNearSix).1
  choose u _ hu using fun q =>
    radial_chart_auxiliary_representative (s := s+1) (by omega) hLow hY hNearLow q
  choose w _ hw using fun q =>
    radial_chart_auxiliary_representative (s := s+1) (by omega) hSix hY hNearSix q
  exact hUnique t ht Y a b hY (Energy.regularPoint_of_stationary ha hY)
    (Energy.regularPoint_of_stationary hb hY)
    (fun g hg => (ha.regular g hg).1 2) (fun g hg => (hb.regular g hg).1 2)
    (stationary_compact_weak_zero ha hY) (stationary_compact_weak_zero hb hY)
    u w hu hw hReg hVal hRate

end QG.Scalar.Geometry.Dirichlet
