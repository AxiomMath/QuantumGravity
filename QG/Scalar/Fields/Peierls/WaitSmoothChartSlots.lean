import QG.Scalar.Fields.Peierls.WaitRestoredFullChart
import QG.Scalar.Fields.Peierls.WaitLongitudinalRealization
import QG.Scalar.Fields.Peierls.WaitLongitudinalSymbol

/-! Smooth realizations of all the strong auxiliary directions on the full chart. -/

noncomputable section

open Filter MeasureTheory Matrix
open scoped ComplexConjugate ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private momentumSpectrum_screen from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm
open private velocity_jet from QG.Scalar.Geometry.Dirichlet.StationaryRateJets
open private velocityFourier from QG.Scalar.Fields.Peierls.WaitFreeBoundaryFourier
open private amplitude_of_smoothEnergy from QG.Scalar.Fields.Peierls.WaitRestoredTensorSlots
open private normalizedLongitudinalVector normalizedMomentumDivergence
  from QG.Scalar.Fields.Peierls.WaitAngularMomentumProjection
open private inverseReal_ae_congr from QG.Canonical.StrongFields
open private vectorRate vectorRate_ae tensorRates tensorRates_vectorRate
  from QG.Scalar.Geometry.Dirichlet.StrongLongitudinal

set_option maxHeartbeats 1400000

private theorem slotFourier_longitudinal {V : Vector3} {Y : Axis → Space3 → ℂ}
    (hD : ∀ i j, SpatialLpJets 2 1 (partialD (V i) j))
    (hY : ∀ i j, slotFourier _ (hD i j).value =ᵐ[volume] fun k => Complex.I * (k j : ℂ) * Y i k)
    (i j : Axis) {h : MemLp (longitudinal V i j) 2 volume} :
    slotFourier _ h =ᵐ[volume] fun k => boundaryLongitudinalSpectrum Y k i j := by
  let d := divergence V
  have hd : MemLp d 2 volume :=
    ((SpatialLpJets.sum Finset.univ fun l _ => hD l l).value).ae_eq (.of_forall fun r => by
      simp [d, divergence])
  have hsum := slotFourier_sum Finset.univ (fun l => (hD l l).value) hd (by
    funext r
    simp [d, divergence, Finset.sum_apply])
  let f := partialD (V j) i + partialD (V i) j
  have hf : MemLp f 2 volume := (hD j i).value.add (hD i j).value
  have hF := slotFourier_add_scaled hf (hD j i).value (hD i j).value 1
    (fun r => by simp [f])
  have hL := slotFourier_add_scaled h hf hd (-(2 / 3 * kr i j))
    (fun r => by simp only [longitudinal, f, d, Pi.add_apply, neg_mul]; ring)
  filter_upwards [hsum,hF,hL, hY j i, hY i j, ae_all_iff.mpr (fun l => hY l l)]
    with k hs hF hL hJi hIj hYY
  simp only [hL,hF,hs,hJi,hIj,hYY,Complex.ofReal_one,one_mul,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,boundaryLongitudinalSpectrum]
  have hSumI : (∑ l, Complex.I * (k l : ℂ) * Y l k) =
      Complex.I * (∑ l, (k l : ℂ) * Y l k) := by simp only [Finset.mul_sum, mul_assoc]
  rw [hSumI]
  ring

/-- For a smooth canonical direction, the Fourier longitudinal spectrum
gives a strong lift with the exact full tensor momentum. Equality of
spectra and fields is in spatial Lebesgue measure and pointwise, respectively. -/
theorem canonicalDirection_realizeLongitudinal {c : Constants} {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U) (H : ∀ n, CanonicalDirectionJets U n)
    {v : Amp} (hv : SmoothEnergy v) {Y : Axis → Space3 → ℂ}
    (hP : canonicalMomentumFourier hL =ᵐ[volume]
      boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y) :
    ∃ u : VectorField 2,
      let V (j : Axis) (x : Space3) := scalarValue x (vectorComponent j u)
      (∀ j x, V j x = inverseReal (Y j) x) ∧ (∀ j, ContDiff ℝ ∞ (V j)) ∧
      ∀ i j x, velocity v (tt i j) x / c.kappa + longitudinal V i j x = (U x).momentum i j := by
  let P := canonicalMomentumFourier hL
  let Y₀ := angularMomentumPotential P
  have hY (j : Axis) : Y₀ j =ᵐ[volume] Y j := by
    filter_upwards [hP, momentumSpectrum_screen (amplitude_of_smoothEnergy hv),
      Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hs hne
    have he : ∀ a, P k a = boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y k a :=
      congrFun hk
    calc
      Y₀ j k = angularMomentumPotential
          (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y) j k := by
        simp only [Y₀, angularMomentumPotential, normalizedLongitudinalVector,
          normalizedMomentumDivergence, he]
      _ = Y j k := angularMomentumPotential_boundary hne hs j
  have hReal : realMate P =ᵐ[volume] P := by
    have hh (a : Component) : (fun k => conj (P (-k) a)) =ᵐ[volume] fun k => P k a := by
      rcases a with ⟨i,j⟩ | ⟨⟩
      · exact angularFourierL2_reality ((H 1).momentum i j)
      · exact angularFourierL2_reality ((H 1).scalarMomentum)
    filter_upwards [ae_all_iff.mpr hh] with k hk
    exact funext (hk ·)
  have hW (n : ℕ) (i j : Axis) : MemLp (fun k => ScalarModel.bracket k ^ n • P k (tt i j)) 2 volume := by
    exact memLp_bracket_pow_smul (Lp.memLp _) (angularFourierL2_norm_pow_memLp ((H n).momentum i j))
  obtain ⟨u,hD,hu,hSmooth,hF⟩ := exists_strongVector_of_angularSpectrum
    (angularMomentumPotential_reality hReal)
    (fun j n => angularMomentumPotential_gradient_weight_memLp (hW n) j)
  let V (j : Axis) (x : Space3) := scalarValue x (vectorComponent j u)
  refine ⟨u,fun j x => (hu j x).trans (congrFun (inverseReal_ae_congr (hY j)) x),hSmooth,?_⟩
  intro i j
  let D := longitudinal V i j
  have hd : SpatialLpJets 2 1 D := by
    change SpatialLpJets 2 1 (fun x => partialD (V j) i x + partialD (V i) j x -
      (2 / 3 * kr i j) * (∑ l, partialD (V l) l x))
    simpa only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply] using
      ((hD j i).add (hD i j)).sub ((SpatialLpJets.sum Finset.univ fun l _ => hD l l).scale
        (2 / 3 * kr i j))
  let f (x : Space3) := velocity v (tt i j) x / c.kappa + D x
  have hm := (velocity_jet hv (tt i j) 1).1
  have hf : SpatialLpJets 2 1 f := by
    simpa only [f, Pi.add_apply] using (hm.divConst c.kappa).add hd
  have hFourierF := slotFourier_add_scaled hf.value hd.value hm.value c.kappa⁻¹
    (fun r => by simp [f, div_eq_inv_mul, add_comm])
  have hLong := slotFourier_longitudinal hD hF i j (h := hd.value)
  let g (x : Space3) := (U x).momentum i j
  have hg := (H 2).momentum i j
  have he : slotFourier f hf.value =ᵐ[volume] slotFourier g hg.value := by
    filter_upwards [hFourierF,hLong, velocityFourier hv (tt i j) hm.value,hP,
      ae_all_iff.mpr hY] with k hF hD hVel hP hY
    change _ = P k (tt i j)
    rw [hF,hD,hVel,Complex.ofReal_inv,add_comm]
    have hp := congrFun hP (tt i j)
    change P k (tt i j) = (c.kappa : ℂ)⁻¹ * boundaryMomentumSpectrum v k (tt i j) +
      boundaryLongitudinalSpectrum Y k i j at hp
    rw [hp]
    have hY' (l : Axis) : angularMomentumPotential P l k = Y l k := hY l
    simp only [boundaryLongitudinalSpectrum,hY']
  have hg' : SpatialLpJets 2 1 g := hg.lower (by decide)
  have hInt := slotFourier_integrable hg
  have hEq := (slotFourier_inverse_ae hf hInt he).trans
    (slotFourier_inverse_ae hg' hInt .rfl).symm
  exact congrFun (Measure.eq_of_ae_eq hEq (hf.smooth 0).continuous (hg.smooth 0).continuous)

private theorem vectorField_eq_of_longitudinal {a b : VectorField 2}
    (h : ∀ i j x, longitudinal (fun k r => scalarValue r (vectorComponent k a)) i j x =
      longitudinal (fun k r => scalarValue r (vectorComponent k b)) i j x) :
    a = b := by
  have he (i j : Axis) : vectorRate a i j = vectorRate b i j := by
    apply rate_ext
    apply Lp.ext
    filter_upwards [vectorRate_ae a i j, vectorRate_ae b i j] with x ha hb
    exact ha.trans ((h i j x).trans hb.symm)
  apply Subtype.ext
  rw [← tensorRates_vectorRate a, ← tensorRates_vectorRate b, show vectorRate a = vectorRate b from
    funext fun i => funext fun j => he i j]

/-- A full chart witness already realizing the canonical momentum has
the same strong longitudinal vector as the explicit inverse spectrum. -/
theorem canonicalDirection_chartLongitudinal {c : Constants} {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U) (H : ∀ n, CanonicalDirectionJets U n)
    {v : Amp} (hv : SmoothEnergy v) {Y : Axis → Space3 → ℂ}
    (hP : canonicalMomentumFourier hL =ᵐ[volume]
      boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y)
    {w : Auxiliary 2} (hw : ∀ x, candidateRayMomentumRate c v w x = (U x).momentum) :
    (∀ j x, (realizeAux w).1.2 j x = inverseReal (Y j) x) ∧
    ∀ j, ContDiff ℝ ∞ ((realizeAux w).1.2 j) := by
  obtain ⟨u,hu,hSmooth,hEq⟩ := canonicalDirection_realizeLongitudinal hL H hv hP
  have he : w.1.2 = u := by
    apply vectorField_eq_of_longitudinal
    intro i j x
    apply add_left_cancel (a := velocity v (tt i j) x / c.kappa)
    exact (congrArg (fun M : Mat3 => M i j) (hw x)).trans (hEq i j x).symm
  constructor
  · intro j x
    change scalarValue x (vectorComponent j w.1.2) = _
    rw [he]
    exact hu j x
  · intro j
    change ContDiff ℝ ∞ (fun x => scalarValue x (vectorComponent j w.1.2))
    rw [he]
    exact hSmooth j

end QG.Scalar.Fields
