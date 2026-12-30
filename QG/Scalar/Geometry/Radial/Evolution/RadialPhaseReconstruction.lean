import QG.Scalar.Geometry.Radial.Evolution.RadialWeakRowsNorm
import QG.Scalar.Fields.Peierls.WaitFreeAmplitude
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalPhaseLimit

/-! Reconstruction and norm control of the screened phase from its physical rows. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Fields QG.Geometry QG.Boson.Labels QG.Scalar.Geometry
open private radial_axis_norm_sq from QG.Scalar.Geometry.Radial.Evolution.RadialFreeNormSymbol
open private realInverseAngular spectralMultiplier spectralMultiplier_ae weightedSpectrum_ae
  weightedSpectrum_measurable
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private radial_lpNorm_mono_ae_real from QG.Scalar.Geometry.Radial.Evolution.RadialWeakRowsNorm
open private physicalDerivativeSixLp from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixFourier

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

private def radialUnitCoord (j : Axis) (k : Space3) : ℝ := k j / ‖k‖

private theorem radial_unit_coord_neg (j : Axis) (k : Space3) :
    radialUnitCoord j (-k) = -radialUnitCoord j k := by
  simp [radialUnitCoord, neg_div]

private theorem radial_unit_coord_bound (j : Axis) (k : Space3) :
    ‖(radialUnitCoord j k : ℂ)‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk, radialUnitCoord]
  rw [Complex.norm_real, radialUnitCoord, norm_div, Real.norm_of_nonneg (norm_nonneg k)]
  exact (div_le_one (norm_pos_iff.mpr hk)).2 (PiLp.norm_apply_le k j)

private def radialLongitudinalSpectrum (D : Axis → Amp) : Amp :=
  fun k c => ∑ i, (radialUnitCoord i k : ℂ) * D i k c

private theorem radial_longitudinal_gradient {D : Axis → Amp} {k : Space3} (hk : k ≠ 0)
    (h : ∀ i j c, (k i : ℂ) * D j k c = (k j : ℂ) * D i k c)
    (j : Axis) (c : Component) :
    (radialUnitCoord j k : ℂ) * radialLongitudinalSpectrum D k c = D j k c := by
  let r : ℂ := ‖k‖
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hq : (∑ i : Axis, (k i : ℂ)^2) = r^2 := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using
      congrArg (fun x : ℝ => (x : ℂ)) (radial_axis_norm_sq k)
  have hS : (∑ i : Axis, (k i : ℂ) * D i k c) * (k j : ℂ) =
      r^2 * D j k c := by
    rw [← hq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (k i : ℂ) * D i k c * (k j : ℂ) = (k i : ℂ) * ((k j : ℂ) * D i k c) := by ring
      _ = (k i : ℂ)^2 * D j k c := by rw [← h i j c]; ring
  unfold radialLongitudinalSpectrum radialUnitCoord
  simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  change ((k j : ℂ) * r⁻¹) * (∑ i : Axis, (k i : ℂ) * r⁻¹ * D i k c) = _
  have hFactor : (∑ i : Axis, (k i : ℂ) * r⁻¹ * D i k c) =
      (∑ i : Axis, (k i : ℂ) * D i k c) * r⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  rw [hFactor]
  calc
    _ = ((∑ i : Axis, (k i : ℂ) * D i k c) * (k j : ℂ)) * (r^2)⁻¹ := by
      rw [← inv_pow]
      ring
    _ = D j k c := by rw [hS]; field_simp

private theorem radial_longitudinal_memLp {D : Axis → Amp} {w : Space3 → ℝ}
    (hD : ∀ i c, MemLp (fun k => w k • D i k c) 2 volume) (c : Component) :
    MemLp (fun k => w k • radialLongitudinalSpectrum D k c) 2 volume := by
  have h (i : Axis) : MemLp (fun k => (radialUnitCoord i k : ℂ) * (w k • D i k c)) 2 volume := by
    have hmeas : Measurable (fun k => (radialUnitCoord i k : ℂ)) := by
      unfold radialUnitCoord
      fun_prop
    refine (hD i c).mono (hmeas.aestronglyMeasurable.mul (hD i c).aestronglyMeasurable)
      (.of_forall fun k => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (radial_unit_coord_bound i k)
  apply (memLp_finsetSum' (μ := volume) Finset.univ (fun i _ => h i)).ae_eq
  exact .of_forall fun k => by
    simp only [radialLongitudinalSpectrum, Complex.real_smul, Finset.mul_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem radial_longitudinal_screen {D : Axis → Amp} {k : Space3}
    (hD : ∀ i, Screen k (D i k)) : Screen k (radialLongitudinalSpectrum D k) := by
  change Screen k (∑ i : Axis, (radialUnitCoord i k : ℂ) • D i k)
  exact Finset.sum_induction _ (Screen k) (fun _ _ => screen_add) (screen_zero k)
    (fun i _ => screen_smul _ (hD i))

private def radialGradientPotential (D : Axis → Amp) : Amp :=
  fun k => (-Complex.I * (‖k‖ : ℂ)⁻¹) • radialLongitudinalSpectrum D k

private theorem radial_gradient_potential_reality {D : Axis → Amp}
    (hD : ∀ᵐ k ∂volume, ∀ i c, realMate (D i) k c = D i k c) :
    realMate (radialGradientPotential D) =ᵐ[volume] radialGradientPotential D := by
  filter_upwards [hD] with k hk
  funext c
  simp only [realMate, radialGradientPotential, radialLongitudinalSpectrum, Pi.smul_apply,
    smul_eq_mul, norm_neg, map_mul, map_neg, map_inv₀, Complex.conj_I, neg_neg,
    Complex.conj_ofReal, map_sum, radial_unit_coord_neg, Complex.ofReal_neg]
  have he (i : Axis) : conj (D i (-k) c) = D i k c := hk i c
  simp_rw [he, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem radial_gradient_potential_correct {D : Axis → Amp} {k : Space3} (hk : k ≠ 0)
    (h : ∀ i j c, (k i : ℂ) * D j k c = (k j : ℂ) * D i k c)
    (j : Axis) (c : Component) :
    (k j : ℂ) * Complex.I * radialGradientPotential D k c = D j k c := by
  rw [← radial_longitudinal_gradient hk h j c]
  simp only [radialGradientPotential, Pi.smul_apply, smul_eq_mul, radialUnitCoord, Complex.ofReal_div]
  have hI := Complex.I_sq
  linear_combination -((k j : ℂ) * (‖k‖ : ℂ)⁻¹ * radialLongitudinalSpectrum D k c) * hI

private theorem radial_coordinates_readout {a : Amp} (ha : X 6 a) (c : Component)
    (s : ℝ) (w : Space3 → ℂ) (hm : Measurable w)
    (hb : ∀ k, ‖energyFourierWeight 6 w k‖ ≤ 1) (u : PhysicalL2)
    (hu : (fun k => w k * (a k c + s • realMate a k c)) =ᵐ[volume] ⇑(angularFourierL2 u)) :
    physicalDerivativeSixLp s c w hm hb (coordinates 6 a) = u := by
  unfold physicalDerivativeSixLp
  simp only [ContinuousLinearMap.comp_apply]
  have h : spectralMultiplier (weightedSpectrum_measurable 6 hm) hb
      (fourierSlot s c (coordinates 6 a)) = angularFourierL2 u :=
    Lp.ext ((spectralMultiplier_ae (weightedSpectrum_measurable 6 hm) hb _).trans
      ((weightedSpectrum_ae ha s c).trans hu))
  rw [h, radial_angularFourier_inverse]

/-- Norm comparison constant for the ordered physical weak rows. -/
def radialScreenedRateConstant (m : ℕ) : ℝ :=
  Real.sqrt (Fintype.card Component) * (‖(Real.sqrt 2 : ℂ)⁻¹‖ *
    ((1 + Fintype.card Axis) * (2 ^ m * (1 + Fintype.card (Fin m → Axis)) * ‖angularFourierL2‖)))

theorem radialScreenedRateConstant_nonneg (m : ℕ) : 0 ≤ radialScreenedRateConstant m := by
  unfold radialScreenedRateConstant
  positivity

/-- Ordered real weak rows through order `m` give an order-`m`
screened Fourier amplitude with the prescribed physical rows through six. -/
theorem radial_screened_amplitude_of_weak_rows_with_price {m : ℕ} (hm : 6 ≤ m)
    (U : Component → Option Axis → (l : List Axis) → l.length ≤ m → PhysicalL2)
    (hWeak : ∀ c b, RadialWeakWords (U c b))
    (hCurl : ∀ c (i j : Axis) (q : Test),
      ⟪scalarL2 (testD i q), U c (some j) [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD j q), U c (some i) [] (by simp)⟫_ℝ)
    (hTT : ∀ b, WithLp.toLp 2 (fun ij : Axis × Axis => U (tt ij.1 ij.2) b [] (by simp)) ∈ spatialTT) :
    ∃ a : Amp, X m a ∧
      (∀ B₀ : ℝ, 0 ≤ B₀ → (∀ c b l hl, ‖U c b l hl‖ ≤ B₀) →
        xNorm m a ≤ radialScreenedRateConstant m * B₀) ∧
      ∀ c b l (hl : l.length ≤ 6),
      radialLinearWord (coordinates 6 a) c b l hl = U c b l (hl.trans hm) := by
  let B (b : Option Axis) : Amp := fun k c => angularFourierL2 (U c b [] (by simp)) k
  let D (i : Axis) := B (some i)
  let q := radialGradientPotential D
  let p := B none
  let a := canonicalEnergyAmplitude q p
  have hFourierTT (b : Option Axis) : ∀ᵐ k ∂volume, Screen k (B b k) :=
    radial_weak_tt_screen (show 1 ≤ m by omega) (fun c => hWeak c b) (hTT b)
  have hReality (b : Option Axis) : realMate (B b) =ᵐ[volume] B b := by
    filter_upwards [ae_all_iff.mpr (fun c => radial_angularFourier_reality (U c b [] (by simp)))]
      with k hk
    exact funext hk
  have hD (c : Component) (i j : Axis) : ∀ᵐ k ∂volume,
      (k i : ℂ) * D j k c = (k j : ℂ) * D i k c :=
    radial_weak_gradient_curl (show 1 ≤ m by omega) (fun i => hWeak c (some i)) (hCurl c) i j
  have hGrad : ∀ᵐ k ∂volume, ∀ (j : Axis) (c : Component),
      (k j : ℂ) * Complex.I * q k c = D j k c := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun c => hD c i j)))]
      with k hk h
    exact radial_gradient_potential_correct hk h
  have hq : realMate q =ᵐ[volume] q := by
    apply radial_gradient_potential_reality
    filter_upwards [ae_all_iff.mpr (fun i : Axis => hReality (some i))] with k hk
    exact fun i c => congrFun (hk i) c
  have hqW (c : Component) : MemLp (fun k => ScalarModel.bracket k ^ m • ((‖k‖ : ℂ) * q k c)) 2 volume := by
    have h := radial_longitudinal_memLp (D := D) (w := fun k => ScalarModel.bracket k ^ m)
      (fun i c => radial_weak_word_bracket (hWeak c (some i))) c
    apply (h.const_mul (-Complex.I)).ae_eq
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    simp only [q, radialGradientPotential, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    field_simp
  have hpW (c : Component) : MemLp (fun k => ScalarModel.bracket k ^ m • p k c) 2 volume :=
    radial_weak_word_bracket (hWeak c none)
  have ha : X m a := by
    refine ⟨fun c => ?_, ?_⟩
    · apply (((hqW c).add ((hpW c).const_mul Complex.I)).const_mul ((Real.sqrt 2 : ℂ)⁻¹)).ae_eq
      exact .of_forall fun k => by
        simp only [xWeight, weightedAmp, a, canonicalEnergyAmplitude, Pi.smul_apply,
          smul_eq_mul, Complex.real_smul, Pi.add_apply]
        ring
    · filter_upwards [hFourierTT none, ae_all_iff.mpr (fun i : Axis => hFourierTT (some i))]
        with k hp hD
      have hs := radial_longitudinal_screen (D := D) hD
      have hqS : Screen k (q k) := screen_smul _ hs
      have haS : Screen k (a k) :=
        screen_smul _ (screen_add (screen_smul _ hqS) (screen_smul _ hp))
      change Screen k ((ScalarModel.bracket k ^ m : ℝ) • a k)
      exact screen_smul ((ScalarModel.bracket k ^ m : ℝ) : ℂ) haS
  have hEnergy : ∀ B₀ : ℝ, 0 ≤ B₀ → (∀ c b l hl, ‖U c b l hl‖ ≤ B₀) →
      xNorm m a ≤ radialScreenedRateConstant m * B₀ := by
    intro B₀ hB₀ hBound
    let C := ((2 : ℝ) ^ m * (1 + Fintype.card (Fin m → Axis)) * ‖angularFourierL2‖)
    let E (b : Option Axis) (c : Component) (k : Space3) := ScalarModel.bracket k ^ m • B b k c
    let bound := ‖(Real.sqrt 2 : ℂ)⁻¹‖ * ((1 + Fintype.card Axis) * C)
    have hE (b : Option Axis) (c : Component) : MemLp (E b c) 2 volume :=
      radial_weak_word_bracket (hWeak c b)
    have hEB (b : Option Axis) (c : Component) : lpNorm (E b c) 2 volume ≤ C * B₀ :=
      radial_weak_word_bracket_price (hWeak c b) (hBound c b)
    have hNorm (c : Component) : ‖coordinates m a c‖ ≤ bound * B₀ := by
      let V (k : Space3) := ‖E none c k‖ + ∑ i : Axis, ‖E (some i) c k‖
      have hSum : MemLp (fun k => ∑ i : Axis, ‖E (some i) c k‖) 2 volume :=
        memLp_finsetSum _ fun i _ => (hE (some i) c).norm
      have hV : MemLp V 2 volume := (hE none c).norm.add hSum
      have hVB : lpNorm V 2 volume ≤ (1 + Fintype.card Axis) * (C * B₀) := by
        have hs : lpNorm (fun k => ∑ i : Axis, ‖E (some i) c k‖) 2 volume ≤
            (Fintype.card Axis : ℝ) * (C * B₀) := by
          change lpNorm ((∑ i : Axis, fun k => ‖E (some i) c k‖) : Space3 → ℝ) 2 volume ≤ _
          refine (lpNorm_sum_le (fun i _ => (hE (some i) c).norm) (by norm_num)).trans ?_
          simp_rw [lpNorm_norm (hE (some _) c).aestronglyMeasurable]
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
            Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Axis)) => hEB (some i) c)
        refine (lpNorm_add_le (g := fun k => ∑ i : Axis, ‖E (some i) c k‖)
          (hE none c).norm (by norm_num)).trans ?_
        rw [lpNorm_norm (hE none c).aestronglyMeasurable]
        exact (add_le_add (hEB none c) hs).trans_eq (by ring)
      have hPoint : ∀ᵐ k ∂volume, ‖xWeight m a k c‖ ≤ ‖(Real.sqrt 2 : ℂ)⁻¹‖ * V k := by
        filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
        have hqE : ScalarModel.bracket k ^ m • ((‖k‖ : ℂ) * q k c) =
            -Complex.I * ∑ i : Axis, (radialUnitCoord i k : ℂ) * E (some i) c k := by
          have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
          calc
            _ = (-Complex.I) * (ScalarModel.bracket k ^ m • radialLongitudinalSpectrum D k c) := by
              simp only [q, radialGradientPotential, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
              field_simp
            _ = _ := by
              congr 1
              simp only [radialLongitudinalSpectrum, E, D, Complex.real_smul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
        have hEq : xWeight m a k c = (Real.sqrt 2 : ℂ)⁻¹ *
            (ScalarModel.bracket k ^ m • ((‖k‖ : ℂ) * q k c) + Complex.I * E none c k) := by
          simp only [xWeight, weightedAmp, a, canonicalEnergyAmplitude, Pi.smul_apply,
            smul_eq_mul, Complex.real_smul, Pi.add_apply, E, p]
          ring
        rw [hEq, norm_mul, hqE]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, V]
        rw [add_comm]
        apply add_le_add_right
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (radial_unit_coord_bound i k)
      have hLp := radial_lpNorm_mono_ae_real (ha.1 c)
        (hV.const_mul ‖(Real.sqrt 2 : ℂ)⁻¹‖) hPoint
      rw [show (fun k => ‖(Real.sqrt 2 : ℂ)⁻¹‖ * V k) = ‖(Real.sqrt 2 : ℂ)⁻¹‖ • V from rfl,
        lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg _)] at hLp
      have hL : ‖coordinates m a c‖ = lpNorm (fun k => xWeight m a k c) 2 volume := by
        simp only [coordinates, dite_eq_left (ha.1 c), Lp.norm_def]
        rw [eLpNorm_congr_ae ((ha.1 c).coeFn_toLp), toReal_eLpNorm]
      rw [hL]
      exact hLp.trans ((mul_le_mul_of_nonneg_left hVB (norm_nonneg _)).trans_eq (by dsimp [bound]; ring))
    have hB : 0 ≤ bound := by dsimp [bound, C]; positivity
    exact (xNorm_le_coordinates ha).trans
        ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (mul_nonneg hB hB₀)).mpr hNorm)
          (Real.sqrt_nonneg _)).trans_eq (by dsimp [bound, C, radialScreenedRateConstant]; ring))
  obtain ⟨hPos, hVel⟩ := canonicalEnergyAmplitude_boundary hq (hReality none)
  refine ⟨a, ha, hEnergy, fun c b => ?_⟩
  have h6 := (lower_X hm ha).1
  apply radial_linear_word_eq_of_zero _ c b (fun l hl => U c b l (hl.trans hm)) _
    (fun i l hl q => hWeak c b i l (hl.trans hm) q)
  cases b with
  | none =>
    unfold radialLinearWord phaseSixVelocityDerivativeLp
    apply radial_coordinates_readout h6
    filter_upwards [hVel] with k hk
    have he := congrFun hk c
    change boundaryMomentumSpectrum a k c = p k c at he
    change _ = p k c
    rw [← he]
    simp only [spatialWeight, List.foldr_nil, velocityFourierWeight, Complex.real_smul,
      boundaryMomentumSpectrum, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  | some j =>
    unfold radialLinearWord phaseSixPositionDerivativeLp
    apply radial_coordinates_readout h6
    filter_upwards [hPos, hGrad] with k hk hd
    have he := congrFun hk c
    change _ = D j k c
    rw [← hd j c, ← he]
    simp only [boundaryPositionSpectrum, spatialWeight, List.nil_append, List.foldr_cons,
      List.foldr_nil, derivWeight, positionFourierWeight, one_smul, div_eq_mul_inv]
    ring

/-- Ordered real weak rows through order `m` give an order-`m`
screened Fourier amplitude with the prescribed physical rows through six. -/
theorem radial_screened_amplitude_of_weak_rows {m : ℕ} (hm : 6 ≤ m)
    (U : Component → Option Axis → (l : List Axis) → l.length ≤ m → PhysicalL2)
    (hWeak : ∀ c b, RadialWeakWords (U c b))
    (hCurl : ∀ c (i j : Axis) (q : Test),
      ⟪scalarL2 (testD i q), U c (some j) [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD j q), U c (some i) [] (by simp)⟫_ℝ)
    (hTT : ∀ b, WithLp.toLp 2 (fun ij : Axis × Axis => U (tt ij.1 ij.2) b [] (by simp)) ∈ spatialTT) :
    ∃ a : Amp, X m a ∧ ∀ c b l (hl : l.length ≤ 6),
      radialLinearWord (coordinates 6 a) c b l hl = U c b l (hl.trans hm) := by
  obtain ⟨a,ha,_,hRows⟩ := radial_screened_amplitude_of_weak_rows_with_price hm U hWeak hCurl hTT
  exact ⟨a,ha,hRows⟩

/-- A real spatial velocity and a curl-free configuration gradient, with
their compatible ordered weak derivatives through order six and the
physical TT constraint on the tensor slots, give a single screened phase
realizing every one of these rows. -/
theorem radial_screened_phase_of_weak_rows
    (U : Component → Option Axis → (l : List Axis) → l.length ≤ 6 → PhysicalL2)
    (hWeak : ∀ c b, RadialWeakWords (U c b))
    (hCurl : ∀ c (i j : Axis) (q : Test),
      ⟪scalarL2 (testD i q), U c (some j) [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD j q), U c (some i) [] (by simp)⟫_ℝ)
    (hTT : ∀ b, WithLp.toLp 2 (fun ij : Axis × Axis => U (tt ij.1 ij.2) b [] (by simp)) ∈ spatialTT) :
    ∃ F : Phase, F ∈ freeSpace ∧ ∀ c b l hl, radialLinearWord F c b l hl = U c b l hl := by
  obtain ⟨a,ha,hRows⟩ := radial_screened_amplitude_of_weak_rows le_rfl U hWeak hCurl hTT
  exact ⟨coordinates 6 a,coordinates_mem_freeSpace_of_order ha,hRows⟩

end QG.Scalar.Geometry.Dirichlet
