import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedQuadratic
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierAccelerationTame
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedConvolutionBound

/-! Tame prices for the actual flux, gradient and quadratic rows of the
divided Duhamel equation, and for the full unprojected acceleration. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

private theorem memLp_one_cylinderCut (n : ℕ) (v : CylinderL2) :
    MemLp (⇑(cylinderCut n v)) 1 phaseFrequencyMeasure := by
  let I : Fin 0 → Option Index := fun _ => none
  have h := (carrierCutJet_sourcePrices_finite n v 1 0 I).1
  have hId : cylinderEnvelopeDifferentiated 1 I (carrierCutJetDensity n v) =
      carrierCutJetDensity n v := by
    funext l k
    simp [I, cylinderEnvelopeDifferentiated]
  rw [hId, ← eLpNorm_cylinderMode_L1_eq _ (carrierCutJetDensity_measurable n v)] at h
  exact (show MemLp (fun p => carrierCutJetDensity n v p.1 p.2) 1 phaseFrequencyMeasure from h).ae_eq
    (carrierCutJetDensity_ae n v)

private theorem exists_eLpNorm_cutConvolution_le (m : ℕ) (hm : 3 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (C : CylinderL1) (v : CylinderL2)
      {B E H : ℝ}, 0 ≤ B → 0 ≤ E → 0 ≤ H →
      ModeConjugateSymmetric (fun l ξ => C (l,ξ)) →
      ModeConjugateSymmetric (carrierCutJetDensity n v) →
      (∀ t x, ‖(evalMode 0 (fun l ξ => C (l,ξ)) t x).re‖ ≤ B) →
      (∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l ξ => C (l,ξ)) ≤ ENNReal.ofReal H →
      carrierRescaledNorm ε m (fun l ξ => cylinderCut n v (l,ξ)) ≤ ENNReal.ofReal E →
      carrierRescaledNorm ε m (fun l ξ => cylinderConvolution C (cylinderCut n v) (l,ξ)) ≤
        ENNReal.ofReal (K * B * (E+H)) := by
  let L := max 1 (Real.exp (Real.log (2 * ((2*m : ℕ) : ℝ)) * ((2*m : ℕ) : ℝ)^2))
  let A : ℝ≥0∞ := ‖(auxFourierNormalization : ℂ)‖ₑ⁻¹ *
    ((Fintype.card (Fin (2*m) → Option Index) : ℝ≥0∞) * 2^(2*m))
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hA : A ≠ ∞ := by
    dsimp only [A]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ?_) (by finiteness)
    exact enorm_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by unfold auxFourierNormalization; positivity))
  refine ⟨A.toReal * L, mul_nonneg ENNReal.toReal_nonneg hL, ?_⟩
  intro ε hε hε₁ n C v B E H hB hE hH hCr hvr hCs hvs hCH hVE
  have hvr' := modeConjugateSymmetric_congr (cylinder_ae_section (carrierCutJetDensity_ae n v).symm) hvr
  have h := eLpNorm_cylinderRescaledMode_convolution_physical_tame_le C (cylinderCut n v)
    hε hε₁ hm hB hB (memLp_one_cylinderCut n v) hCs hvs hCr hvr'
    (hCH.trans_lt ENNReal.ofReal_lt_top) (hVE.trans_lt ENNReal.ofReal_lt_top)
  have hE' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVE
  have hH' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCH
  rw [ENNReal.toReal_ofReal hE] at hE'
  rw [ENNReal.toReal_ofReal hH] at hH'
  refine h.trans ?_
  rw [← mul_assoc]
  change A * ENNReal.ofReal (L * _) ≤ _
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hE' hB) (mul_le_mul_of_nonneg_right hH' hB)
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum hL) (show 0 ≤ A.toReal from ENNReal.toReal_nonneg)
    linarith only [hm])

set_option maxHeartbeats 3000000 in
/-- Once the actual coefficient and lifted derivative representatives have
their instantaneous tame prices, the ordinary Duhamel products and the
full divided acceleration have uniform top-order bounds. -/
theorem exists_carrierReachedDuhamel_products_le {c : Constants}
    (P : ReducedTaylorData c) (m : ℕ) (hm : 3 ≤ m)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧
    ∀ {s : ℕ} (hs : 0 < s) (n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) {μ E H : ℝ},
      0 ≤ μ → μ ≤ 1 → 0 ≤ E → 0 ≤ H →
      let Z := configurationSources s n a u
      let C k := normalizedCylinderCoefficient s (coefficientTail P s Z k)
      let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
        (coefficientTail P s Z (.inl (i,b)))
      let v (k : ReducedRate) := cylinderCut n (u (.inr k))
      let T := μ + E + H
      let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l ξ => v (l,ξ))
      let W := carrierDividedRescaledNorm ε Q m
      (∀ k, ModeConjugateSymmetric (carrierCutJetDensity n (u (.inr k))) ∧
        (∀ t x, ‖(evalMode 0 (fun l ξ => v k (l,ξ)) t x).re‖ ≤ A * μ) ∧
        N (v k) ≤ ENNReal.ofReal E) →
      (∀ k, ModeConjugateSymmetric (fun l ξ => C k (l,ξ)) ∧
        (∀ t x, ‖(evalMode 0 (fun l ξ => C k (l,ξ)) t x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => C k (l,ξ)) ≤ ENNReal.ofReal (A*T)) →
      (∀ i b, ModeConjugateSymmetric (fun l ξ => dC i b (l,ξ)) ∧
        (∀ t x, ‖(evalMode 0 (fun l ξ => dC i b (l,ξ)) t x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => dC i b (l,ξ)) ≤ ENNReal.ofReal (A*T)) →
      ∀ j : ReducedComponent,
      let L (k l : ReducedRate) := accelerationToCylinder s
        (applyCoefficient P s Z (.inr (j,k,l))
          (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      (∀ i b, N (cylinderConfigurationFlux P s n a u j i b) ≤ ENNReal.ofReal (K * (μ*T))) ∧
      (∀ i b, N (cylinderConvolution (dC i b) (v (b,j))) ≤ ENNReal.ofReal (K * (μ*T))) ∧
      (∀ k l, N (L k l) ≤ ENNReal.ofReal (K * (μ*T))) ∧
      W f ≤ ENNReal.ofReal (J*T) := by
  obtain ⟨Kc,hKc,hConv⟩ := exists_eLpNorm_cutConvolution_le m hm
  obtain ⟨Kq,hKq,hQuad⟩ := exists_eLpNorm_cylinderQuadratic_le m hm
  let q₀ := ‖fun (j : ReducedComponent) (k l : ReducedRate) => reducedQuadratic c 0 j k l‖
  let p₀ := ‖fun (i : Axis) (b : Index) => reducedPrincipal 0 i b‖
  let K := max (Kc*A*(1+A)) (Kq.toReal * ((q₀+A)*A + A^3))
  let J := ((Fintype.card Axis : ℝ) * Fintype.card Index) * (p₀ + 2*K) +
    (Fintype.card ReducedRate : ℝ)^2 * K
  have hA₀ := zero_le_one.trans hA
  have hK : 0 ≤ K := (by positivity : 0 ≤ Kc*A*(1+A)).trans (le_max_left _ _)
  refine ⟨K,J,hK,by dsimp [J]; positivity,?_⟩
  intro s hs n ε hε hε₁ Q a u μ E H hμ hμ₁ hE hH Z C dC v T N W hv hC hdC j L f
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hE' : E ≤ T := by dsimp [T]; linarith
  have hB : 0 ≤ A*μ := by positivity
  have hT' : 0 ≤ A*T := by positivity
  have hp : 0 ≤ μ*T := mul_nonneg hμ hT
  have hp' : μ*T ≤ T := mul_le_of_le_one_left hT hμ₁
  have hc (D : CylinderL1) (k : ReducedRate)
      (hD : ModeConjugateSymmetric (fun l ξ => D (l,ξ)) ∧
        (∀ t x, ‖(evalMode 0 (fun l ξ => D (l,ξ)) t x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => D (l,ξ)) ≤ ENNReal.ofReal (A*T)) :
      N (cylinderConvolution D (v k)) ≤ ENNReal.ofReal (K * (μ*T)) := by
    refine (hConv hε hε₁ n D (u (.inr k)) hB hE hT' hD.1 (hv k).1 hD.2.1
      (hv k).2.1 hD.2.2 (hv k).2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    have hbase := mul_le_mul_of_nonneg_left (add_le_add_right hE' (A*T))
      (mul_nonneg hKc hB)
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (Kc*A*(1+A)) (Kq.toReal * ((q₀+A)*A + A^3))) hp
    nlinarith only [hbase,hmax]
  have hFlux (i : Axis) (b : Index) :
      N (cylinderConfigurationFlux P s n a u j i b) ≤ ENNReal.ofReal (K * (μ*T)) := hc _ _ (hC (.inl (i,b)))
  have hGrad (i : Axis) (b : Index) :
      N (cylinderConvolution (dC i b) (v (b,j))) ≤ ENNReal.ofReal (K * (μ*T)) := hc _ _ (hdC i b)
  have hL (k l : ReducedRate) : N (L k l) ≤ ENNReal.ofReal (K * (μ*T)) := by
    let b := C (.inr (j,k,l))
    have hRate (k : ReducedRate) : (N (v k)).toReal ≤ E := by
      simpa only [ENNReal.toReal_ofReal hE] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hv k).2.2
    have hQ := hQuad (c := c) b s n hε hε₁ u j k l hB hE hB hT'
      (hv k).2.1 (hv l).2.1 (hv k).1 (hv l).1 (hRate k) (hRate l)
      (hC (.inr (j,k,l))).2.1 (hC (.inr (j,k,l))).1 (hC (.inr (j,k,l))).2.2
    dsimp only [L]
    rw [accelerationToCylinder_applyCoefficient_eq]
    refine hQ.trans ?_
    rw [← ENNReal.ofReal_toReal hKq.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hq₀ : ‖reducedQuadratic c 0 j k l‖ ≤ q₀ :=
      (norm_le_pi_norm (fun i : ReducedRate => reducedQuadratic c 0 j k i) l).trans
        ((norm_le_pi_norm (fun k' : ReducedRate => reducedQuadratic c 0 j k') k).trans
          (norm_le_pi_norm (fun j' : ReducedComponent => reducedQuadratic c 0 j') j))
    have hprod := mul_le_mul (add_le_add hq₀ (mul_le_of_le_one_right hA₀ hμ₁))
      (mul_le_mul_of_nonneg_left hE' hB) (mul_nonneg hB hE) (by positivity : 0 ≤ q₀ + A)
    have hsq : (A*T) * (A*μ)^2 ≤ A^3*(μ*T) := by
      have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hμ hμ₁)
        (show 0 ≤ A^3*T by positivity)
      nlinarith only [h]
    calc
      _ ≤ Kq.toReal * (((q₀+A)*A + A^3) * (μ*T)) := by
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        rw [show ((‖reducedQuadratic c 0 j k l‖ + A * μ) * (A * μ) * E) =
          (‖reducedQuadratic c 0 j k l‖ + A * μ) * ((A * μ) * E) by ring]
        nlinarith only [hprod,hsq]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp
  refine ⟨hFlux,hGrad,hL,?_⟩
  refine (carrierDividedRescaledNorm_reducedAcceleration_tame_le P s n hs ε Q m a u j).trans ?_
  have hTerm : ENNReal.ofReal (K*(μ*T)) ≤ ENNReal.ofReal (K*T) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp' hK)
  have hFlat (i : Axis) (b : Index) :
      ‖(reducedPrincipal 0 i b : ℂ)‖ₑ * N (v (b,j)) ≤ ENNReal.ofReal (p₀*T) := by
    rw [← ofReal_norm,Complex.norm_real,ENNReal.ofReal_mul (show 0 ≤ p₀ from norm_nonneg _)]
    exact mul_le_mul'
      (ENNReal.ofReal_le_ofReal ((norm_le_pi_norm (fun b' => reducedPrincipal 0 i b') b).trans
        (norm_le_pi_norm (fun i' => reducedPrincipal 0 i') i)))
      ((hv (b,j)).2.2.trans (ENNReal.ofReal_le_ofReal hE'))
  change (∑ i : Axis, ∑ b : Index, (‖(reducedPrincipal 0 i b : ℂ)‖ₑ * N (v (b,j)) +
      (N (cylinderConfigurationFlux P s n a u j i b) + N (cylinderConvolution (dC i b) (v (b,j)))))) +
      ∑ k : ReducedRate, ∑ l : ReducedRate, N (L k l) ≤ _
  refine (add_le_add
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => add_le_add (hFlat i b)
      (add_le_add ((hFlux i b).trans hTerm) ((hGrad i b).trans hTerm)))
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => (hL k l).trans hTerm)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show J*T = (Fintype.card Axis : ℝ) * ((Fintype.card Index : ℝ) * (p₀*T+(K*T+K*T))) +
    (Fintype.card ReducedRate : ℝ) * ((Fintype.card ReducedRate : ℝ) * (K*T)) by dsimp [J]; ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_natCast]

end QG.Scalar.Geometry.AuxiliaryPrice
