import QG.Scalar.Fields.Peierls.WaitLongitudinalFourierRegularity
import QG.Scalar.Fields.Peierls.WaitFreeBoundaryFourier
import QG.Scalar.Fields.Peierls.WaitFreeAmplitude
import QG.Scalar.Geometry.Dirichlet.StationaryRateJets

/-! The strong vector represented by the real angular longitudinal spectrum. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private unitFrequency unitFrequency_neg normalizedMomentumDivergence normalizedLongitudinalVector
  from QG.Scalar.Fields.Peierls.WaitAngularMomentumProjection
open private inverseReal_ae_congr from QG.Canonical.StrongFields
open private positionGradientFourier from QG.Scalar.Fields.Peierls.WaitFreeBoundaryFourier
open private position_gradient_jet from QG.Scalar.Geometry.Dirichlet.StationaryRateJets
open private canonicalEnergyAmplitude_screen from QG.Scalar.Fields.Peierls.WaitFreeAmplitude

set_option maxHeartbeats 1000000

/-- The angular longitudinal potential of a real tensor is real under conjugate reflection. -/
theorem angularMomentumPotential_reality {p : Amp}
    (hp : realMate p =ᵐ[volume] p) (j : Axis) :
    (fun k => conj (angularMomentumPotential p j (-k))) =ᵐ[volume] angularMomentumPotential p j := by
  filter_upwards [hp] with k hk
  have hP (a : Component) : conj (p (-k) a) = p k a := congrFun hk a
  have hD (i : Axis) : conj (normalizedMomentumDivergence p (-k) i) =
      -normalizedMomentumDivergence p k i := by
    simp only [normalizedMomentumDivergence, map_sum, map_mul, unitFrequency_neg, hP,
      neg_mul, Finset.sum_neg_distrib]
  have hDot : conj (∑ l, unitFrequency (-k) l * normalizedMomentumDivergence p (-k) l) =
      ∑ l, unitFrequency k l * normalizedMomentumDivergence p k l := by
    simp only [map_sum, map_mul, unitFrequency_neg, hD, neg_mul_neg]
  have hV : conj (normalizedLongitudinalVector p (-k) j) =
      -normalizedLongitudinalVector p k j := by
    simp only [normalizedLongitudinalVector, map_sub, map_mul, map_div₀,
      map_ofNat, unitFrequency_neg, hD, hDot]
    ring
  simp only [angularMomentumPotential, map_div₀, map_mul, map_neg, Complex.conj_I,
    hV, norm_neg, Complex.conj_ofReal]
  ring

private def scalarPositionSpectrum (s : Space3 → ℂ) : Amp :=
  fun k => Sum.elim (fun _ => 0) (fun _ => s k)

private theorem scalarPositionSpectrum_screen (s : Space3 → ℂ) (k : Space3) :
    Screen k (scalarPositionSpectrum s k) := by
  refine ⟨fun _ _ => rfl, ?_, fun j => ?_⟩
  · simp [scalarPositionSpectrum, tt]
  · simp [scalarPositionSpectrum, tt]

private theorem scalarPositionSpectrum_smooth {s : Space3 → ℂ}
    (h : ∀ n : ℕ, MemLp (fun k => ScalarModel.bracket k ^ n • (‖k‖ • s k)) 2 volume) :
    SmoothEnergy (canonicalEnergyAmplitude (scalarPositionSpectrum s) 0) := by
  intro n
  refine ⟨fun b => ?_, ?_⟩
  · rcases b with ⟨i,j⟩ | ⟨⟩
    · convert (MemLp.zero : MemLp (0 : Space3 → ℂ) 2 volume) using 1
      funext k
      simp [xWeight, weightedAmp, canonicalEnergyAmplitude, scalarPositionSpectrum]
    · apply ((h n).const_mul ((Real.sqrt 2 : ℂ)⁻¹)).ae_eq
      exact .of_forall fun k => by
        simp only [xWeight, weightedAmp, canonicalEnergyAmplitude, scalarPositionSpectrum,
          Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Complex.real_smul,
          smul_eq_mul, mul_zero, add_zero]
        ring
  · exact .of_forall fun k => by
      change Screen k (ScalarModel.bracket k ^ n • canonicalEnergyAmplitude (scalarPositionSpectrum s) 0 k)
      have hc := canonicalEnergyAmplitude_screen (p := 0) (scalarPositionSpectrum_screen s k)
        (show Screen k ((0 : Amp) k) from screen_zero k)
      exact screen_smul (↑(ScalarModel.bracket k ^ n) : ℂ) hc

private theorem scalarPositionSpectrum_boundary {s : Space3 → ℂ}
    (h : (fun k => conj (s (-k))) =ᵐ[volume] s) :
    (fun k => boundaryPositionSpectrum (canonicalEnergyAmplitude (scalarPositionSpectrum s) 0) k sc)
      =ᵐ[volume] s := by
  have hq : realMate (scalarPositionSpectrum s) =ᵐ[volume] scalarPositionSpectrum s := by
    filter_upwards [h] with k hk
    funext a
    rcases a with ⟨i,j⟩ | ⟨⟩
    · simp [realMate, scalarPositionSpectrum]
    · exact hk
  have h0 : realMate (0 : Amp) =ᵐ[volume] 0 := .of_forall fun k => by
    funext a
    simp [realMate]
  exact ((canonicalEnergyAmplitude_boundary hq h0).1).mono fun k hk => congrFun hk sc

/-- Real angular spectra with the ordered gradient weights have strong
vector realizations, with the prescribed inverse representative and the
prescribed angular Fourier transform of each spatial derivative. -/
theorem exists_strongVector_of_angularSpectrum {Y : Axis → Space3 → ℂ}
    (hR : ∀ i, (fun k => conj (Y i (-k))) =ᵐ[volume] Y i)
    (hW : ∀ i (n : ℕ), MemLp (fun k => ScalarModel.bracket k ^ n • (‖k‖ • Y i k)) 2 volume) :
    ∃ (U : VectorField 2) (hD : ∀ i j, SpatialLpJets 2 1 (partialD
        (fun x => scalarValue x (vectorComponent i U)) j)),
      (∀ i x, scalarValue x (vectorComponent i U) = inverseReal (Y i) x) ∧
      (∀ i, ContDiff ℝ ∞ (fun x => scalarValue x (vectorComponent i U))) ∧
      ∀ i j, slotFourier _ (hD i j).value =ᵐ[volume] fun k => Complex.I * (k j : ℂ) * Y i k := by
  let y (i : Axis) := canonicalEnergyAmplitude (scalarPositionSpectrum (Y i)) 0
  have hy (i : Axis) : SmoothEnergy (y i) := scalarPositionSpectrum_smooth (hW i)
  let U := assembleVector fun i => positionInput sc (coordinates 2 (y i))
  have hV (i : Axis) : (fun x => scalarValue x (vectorComponent i U)) = position (y i) sc := by
    funext x
    rw [vectorComponent_assembleVector]
    exact positionInput_apply (hy i) sc x
  have hD (i j : Axis) : SpatialLpJets 2 1 (partialD (fun x => scalarValue x (vectorComponent i U)) j) := by
    rw [hV i]
    exact position_gradient_jet (hy i) sc j 1
  refine ⟨U,hD,fun i x => ?_,fun i => ?_,fun i j => ?_⟩
  · rw [congrFun (hV i) x]
    exact congrFun (inverseReal_ae_congr (scalarPositionSpectrum_boundary (hR i))) x
  · rw [hV i]
    exact contDiff_infty.mpr (position_smooth_order (hy i) sc)
  · have he : partialD (fun x => scalarValue x (vectorComponent i U)) j =
        partialD (position (y i) sc) j := congrArg (fun f => partialD f j) (hV i)
    have hm := (hD i j).value
    exact (EventuallyEq.of_eq (slotFourier_congr hm (he ▸ hm) he)).trans
      ((positionGradientFourier (hy i) sc j (he ▸ hm)).trans
        ((scalarPositionSpectrum_boundary (hR i)).mono fun k hk =>
          congrArg (fun z => Complex.I * (k j : ℂ) * z) hk))

end QG.Scalar.Fields
