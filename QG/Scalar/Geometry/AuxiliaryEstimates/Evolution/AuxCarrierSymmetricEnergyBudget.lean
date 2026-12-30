import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSignedEnergyRoot
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeRhs

/-! The exact quadratic cutoff energy summed over the original rescaled
derivative words and reduced components. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 2500000

private def carrierEnergyColumn {d : ℕ} (ε : ℝ) (I : Fin d → Option Index) (n : ℕ)
    (B : Index → Index → CylinderL1) (w : ReducedRate → CylinderL2) (j : ReducedComponent) : ℝ :=
  let v b := cylinderRescaledCutJet ε I n (w (b,j))
  ∑ b, ∑ k, (⟪v b, cylinderMatrixTimeBlock n B b k (v k)⟫_ℂ).re

/-- The square of the symmetric energy in the original cutoff norm. -/
def carrierSymmetricEnergySq (ε : ℝ) (m n : ℕ) (B : Index → Index → CylinderL1)
    (w : ReducedRate → CylinderL2) : ℝ :=
  ∑ j : ReducedComponent, ∑ I : Fin (2*m) → Option Index, carrierEnergyColumn ε I n B w j

private theorem carrierSymmetricEnergySq_bounds (ε : ℝ) (m n : ℕ)
    (B : Index → Index → CylinderL1) (w : ReducedRate → CylinderL2)
    (hB : (∑ b, ∑ k, ‖B b k‖) ≤ 1/2) :
    let S := ∑ j : ReducedComponent, ∑ I : Fin (2*m) → Option Index,
      ∑ b : Index, ‖cylinderRescaledCutJet ε I n (w (b,j))‖^2
    (1/2 : ℝ) * S ≤ carrierSymmetricEnergySq ε m n B w ∧
      carrierSymmetricEnergySq ε m n B w ≤ (3/2 : ℝ) * S := by
  intro S
  unfold carrierSymmetricEnergySq
  constructor
  · simp only [S, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun I _ => by
      rw [← Finset.mul_sum]
      exact (cylinderMatrixTimeBlock_energy_bounds n B (fun b => cylinderRescaledCutJet ε I n (w (b,j))) hB).1
  · simp only [S, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun I _ => by
      rw [← Finset.mul_sum]
      exact (cylinderMatrixTimeBlock_energy_bounds n B (fun b => cylinderRescaledCutJet ε I n (w (b,j))) hB).2

open private carrierCutRescaledNorm_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval

private theorem sum_norm_sq_cylinderRescaledCutJet (ε : ℝ) (m n : ℕ) (v : CylinderL2) :
    (∑ I : Fin (2*m) → Option Index, ‖cylinderRescaledCutJet ε I n v‖^2) =
      ((eLpNorm (cylinderRescaledMode ε m (fun l ξ => cylinderCut n v (l,ξ)))
        2 phaseFrequencyMeasure).toReal)^2 := by
  have h := congrArg ENNReal.toReal (sum_enorm_sq_cylinderRescaledCutJet ε n m v)
  simp only [ENNReal.toReal_sum (fun _ _ => ENNReal.pow_ne_top enorm_ne_top),
    ENNReal.toReal_pow, toReal_enorm] at h
  exact h

/-- Every individual rate norm is controlled by the square root of the
summed physical energy. The estimate is uniform in cutoff and scaling. -/
theorem enorm_carrierSymmetricEnergySq_controls_rate (ε : ℝ) (m n : ℕ)
    (B : Index → Index → CylinderL1) (w : ReducedRate → CylinderL2)
    (hB : (∑ b, ∑ k, ‖B b k‖) ≤ 1/2) (k : ReducedRate) :
    eLpNorm (cylinderRescaledMode ε m (fun l ξ => cylinderCut n (w k) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal (2 * Real.sqrt (carrierSymmetricEnergySq ε m n B w)) := by
  let S := ∑ j : ReducedComponent, ∑ I : Fin (2*m) → Option Index,
    ∑ b : Index, ‖cylinderRescaledCutJet ε I n (w (b,j))‖^2
  let v := eLpNorm (cylinderRescaledMode ε m (fun l ξ => cylinderCut n (w k) (l,ξ))) 2 phaseFrequencyMeasure
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBounds := (carrierSymmetricEnergySq_bounds ε m n B w hB).1
  change (1/2 : ℝ) * S ≤ _ at hBounds
  have hU : 0 ≤ carrierSymmetricEnergySq ε m n B w := by linarith only [hS,hBounds]
  have hvS : v.toReal^2 ≤ S := by
    change ((eLpNorm (cylinderRescaledMode ε m (fun l ξ => cylinderCut n (w k) (l,ξ)))
      2 phaseFrequencyMeasure).toReal)^2 ≤ S
    rw [← sum_norm_sq_cylinderRescaledCutJet]
    calc
      _ ≤ ∑ I : Fin (2*m) → Option Index, ∑ b : Index,
          ‖cylinderRescaledCutJet ε I n (w (b,k.2))‖^2 :=
        Finset.sum_le_sum fun I _ => Finset.single_le_sum (f := fun b : Index => ‖cylinderRescaledCutJet ε I n (w (b,k.2))‖^2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k.1)
      _ ≤ S := Finset.single_le_sum
        (f := fun j : ReducedComponent => ∑ I : Fin (2*m) → Option Index, ∑ b : Index,
          ‖cylinderRescaledCutJet ε I n (w (b,j))‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ k.2)
  change v ≤ _
  rw [← ENNReal.ofReal_toReal (show v ≠ ∞ from (carrierCutRescaledNorm_lt_top n (w k) ε m).ne)]
  apply ENNReal.ofReal_le_ofReal
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp
  have he := Real.sq_sqrt hU
  nlinarith only [he,hBounds,hU,hvS]

/-- The exact summed energy is initially bounded by a common entrance
rate price. The normalization factor counts only the reduced rates. -/
theorem sqrt_carrierSymmetricEnergySq_le_of_rate (ε : ℝ) (m n : ℕ)
    (B : Index → Index → CylinderL1) (w : ReducedRate → CylinderL2)
    (hB : (∑ b, ∑ k, ‖B b k‖) ≤ 1/2) {E : ℝ} (hE : 0 ≤ E)
    (hw : ∀ k, eLpNorm (cylinderRescaledMode ε m (fun l ξ => cylinderCut n (w k) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal E) :
    Real.sqrt (carrierSymmetricEnergySq ε m n B w) ≤
      Real.sqrt ((3/2 : ℝ) * (Fintype.card ReducedComponent : ℝ) * Fintype.card Index) * E := by
  let S := ∑ j : ReducedComponent, ∑ I : Fin (2*m) → Option Index,
    ∑ b : Index, ‖cylinderRescaledCutJet ε I n (w (b,j))‖^2
  have hBound := (carrierSymmetricEnergySq_bounds ε m n B w hB).2
  change _ ≤ (3/2 : ℝ) * S at hBound
  have hv (k : ReducedRate) :
      (∑ I : Fin (2*m) → Option Index, ‖cylinderRescaledCutJet ε I n (w k)‖^2) ≤ E^2 := by
    rw [sum_norm_sq_cylinderRescaledCutJet]
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
    simpa only [ENNReal.toReal_ofReal hE] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hw k)
  have hS : S ≤ (Fintype.card ReducedComponent : ℝ) * Fintype.card Index * E^2 := by
    dsimp [S]
    calc
      _ = ∑ j : ReducedComponent, ∑ b : Index, ∑ I : Fin (2*m) → Option Index,
          ‖cylinderRescaledCutJet ε I n (w (b,j))‖^2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ _ : ReducedComponent, ∑ _ : Index, E^2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => hv (b,j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine (Real.sqrt_le_sqrt (hBound.trans (mul_le_mul_of_nonneg_left hS (by norm_num)))).trans_eq ?_
  rw [show (3/2 : ℝ) * ((Fintype.card ReducedComponent : ℝ) * Fintype.card Index * E^2) =
    ((3/2 : ℝ) * (Fintype.card ReducedComponent : ℝ) * Fintype.card Index) * E^2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hE]

set_option maxHeartbeats 2500000 in
/-- The signed physical energy estimate from the per-word symmetric
energy identity, after obtaining common physical bounds for the
coefficient derivatives and for the three commuted forcing rows. -/
theorem carrierSymmetricEnergy_signed_le_of_columns (ε : ℝ) (m n : ℕ)
    (B : ℝ → Index → Index → CylinderL1) (w : ℝ → ReducedRate → CylinderL2)
    {r P K : ℝ} (hr : 0 < r) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (q : ℝ → ℝ) (hq : ContinuousOn q (Ioo (-r) r)) (hq₀ : ∀ t ∈ Ioo (-r) r, 0 ≤ q t)
    (hB : ∀ t ∈ Ioo (-r) r, (∑ b, ∑ k, ‖B t b k‖) ≤ 1/2)
    (hBd : ∀ t ∈ Ioo (-r) r, ∀ b k, DifferentiableAt ℝ (fun x => B x b k) t)
    (hwd : ∀ t ∈ Ioo (-r) r, ∀ k, DifferentiableAt ℝ (fun x => w x k) t) :
    let U t := carrierSymmetricEnergySq ε m n (B t) (w t)
    let E t := Real.sqrt (U t)
    let C := (Fintype.card ReducedComponent : ℝ) * Fintype.card (Fin (2*m) → Option Index)
    let I₀ := (Fintype.card Index : ℝ)
    (∀ t ∈ Ioo (-r) r, ∀ j (I : Fin (2*m) → Option Index),
      let v b := cylinderRescaledCutJet ε I n (w t (b,j))
      |deriv (fun x => carrierEnergyColumn ε I n (B x) (w x) j) t| ≤
        P * (∑ b, ∑ k, ‖v b‖ * ‖v k‖) +
          2 * (∑ b, ‖v b‖ * (K * (E t + q t)))) →
    ContinuousOn E (Ioo (-r) r) ∧
    ∀ t ∈ Ioo (-r) r, E t ≤ E 0 + C*(2*P*I₀^2+2*I₀*K) * ∫ x in Ι 0 t, (E x + q x) := by
  intro U E C I₀ hCol
  let S t := ∑ j : ReducedComponent, ∑ I : Fin (2*m) → Option Index,
    ∑ b : Index, ‖cylinderRescaledCutJet ε I n (w t (b,j))‖^2
  have hS (t : ℝ) : 0 ≤ S t :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCoerce (t : ℝ) (ht : t ∈ Ioo (-r) r) : (1/2 : ℝ)*S t ≤ U t :=
    (carrierSymmetricEnergySq_bounds ε m n (B t) (w t) (hB t ht)).1
  have hU (t : ℝ) (ht : t ∈ Ioo (-r) r) : 0 ≤ U t := by linarith only [hS t,hCoerce t ht]
  have hE (t : ℝ) : 0 ≤ E t := Real.sqrt_nonneg _
  have hV (t : ℝ) (ht : t ∈ Ioo (-r) r) (j : ReducedComponent)
      (I : Fin (2*m) → Option Index) (b : Index) :
      ‖cylinderRescaledCutJet ε I n (w t (b,j))‖ ≤ 2*E t := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have he := Real.sq_sqrt (hU t ht)
    change (E t)^2 = U t at he
    have hh : ‖cylinderRescaledCutJet ε I n (w t (b,j))‖^2 ≤ S t := by
      let V (j : ReducedComponent) (I : Fin (2*m) → Option Index) (b : Index) :=
        ‖cylinderRescaledCutJet ε I n (w t (b,j))‖^2
      calc
        V j I b ≤ ∑ b' : Index, V j I b' :=
          Finset.single_le_sum (f := V j I) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        _ ≤ ∑ I' : Fin (2*m) → Option Index, ∑ b' : Index, V j I' b' :=
          Finset.single_le_sum (f := fun I' => ∑ b' : Index, V j I' b')
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ I)
        _ ≤ S t := Finset.single_le_sum (f := fun j' => ∑ I' : Fin (2*m) → Option Index,
          ∑ b' : Index, V j' I' b')
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
    nlinarith only [he,hU t ht,hCoerce t ht,hh]
  have hCd (t : ℝ) (ht : t ∈ Ioo (-r) r) (j : ReducedComponent) (I : Fin (2*m) → Option Index) :
      DifferentiableAt ℝ (fun x => carrierEnergyColumn ε I n (B x) (w x) j) t := by
    let : InnerProductSpace ℝ CylinderL2 := InnerProductSpace.complexToReal
    let V x b := cylinderRescaledCutJet ε I n (w x (b,j))
    let M x b k := cylinderMatrixTimeBlock n (B x) b k
    have hVd b : DifferentiableAt ℝ (fun x => V x b) t :=
      ((cylinderRescaledCutJet ε I n).restrictScalars ℝ).differentiableAt.comp t (hwd t ht (b,j))
    have hMd b k : DifferentiableAt ℝ (fun x => (M x b k).restrictScalars ℝ) t :=
      ((ContinuousLinearMap.restrictScalarsL ℂ CylinderL2 CylinderL2 ℝ ℝ).differentiableAt.comp t
        (hasDerivAt_cylinderMatrixTimeBlock n B b k t _ (hBd t ht b k).hasDerivAt).differentiableAt)
    exact (HasDerivAt.fun_sum (fun b (_ : b ∈ Finset.univ) =>
      HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) =>
        (hVd b).hasDerivAt.inner ℝ ((hMd b k).hasDerivAt.clm_apply (hVd k).hasDerivAt)))).differentiableAt
  have hUd (t : ℝ) (ht : t ∈ Ioo (-r) r) : HasDerivAt U
      (∑ j : ReducedComponent, ∑ I : Fin (2*m) → Option Index,
        deriv (fun x => carrierEnergyColumn ε I n (B x) (w x) j) t) t :=
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun I (_ : I ∈ Finset.univ) => (hCd t ht j I).hasDerivAt
  have hEc : ContinuousOn E (Ioo (-r) r) := Real.continuous_sqrt.comp_continuousOn
    (fun t ht => (hUd t ht).continuousAt.continuousWithinAt)
  let D := C*(2*P*I₀^2+2*I₀*K)
  have hD : 0 ≤ D := by dsimp [D,C,I₀]; positivity
  let f (t : ℝ) := D*(E t+q t)
  have hF (t : ℝ) (ht : t ∈ Ioo (-r) r) : 0 ≤ f t :=
    mul_nonneg hD (add_nonneg (hE t) (hq₀ t ht))
  have hd (t : ℝ) (ht : t ∈ Ioo (-r) r) : |deriv U t| ≤ 2*E t*f t := by
    have hQt : 0 ≤ q t := hq₀ t ht
    have hCt (j : ReducedComponent) (I : Fin (2*m) → Option Index) :
        |deriv (fun x => carrierEnergyColumn ε I n (B x) (w x) j) t| ≤
          (2*E t)*((2*P*I₀^2+2*I₀*K)*(E t+q t)) := by
      let v b := cylinderRescaledCutJet ε I n (w t (b,j))
      have hA : (∑ b, ∑ k, ‖v b‖ * ‖v k‖) ≤ I₀^2 * (2*E t)^2 := by
        calc
          _ ≤ ∑ _ : Index, ∑ _ : Index, (2*E t)*(2*E t) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ =>
              mul_le_mul (hV t ht j I b) (hV t ht j I k) (norm_nonneg _) (by positivity)
          _ = _ := by simp only [I₀,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
      have hB' : (∑ b, ‖v b‖ * (K * (E t + q t))) ≤ I₀*(2*E t)*(K*(E t+q t)) := by
        calc
          _ ≤ ∑ _ : Index, (2*E t)*(K*(E t+q t)) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hV t ht j I b) (by positivity)
          _ = _ := by simp only [I₀,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
      refine (hCol t ht j I).trans ((add_le_add (mul_le_mul_of_nonneg_left hA hP)
        (mul_le_mul_of_nonneg_left hB' (by norm_num))).trans ?_)
      have hpos : 0 ≤ (2*E t)*(2*P*I₀^2)*q t := by positivity
      nlinarith only [hpos]
    rw [(hUd t ht).deriv]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => hCt j I))).trans_eq ?_
    simp only [f,D,C,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  refine ⟨hEc,fun t ht => ?_⟩
  have h := sqrt_le_add_signed_integral_of_abs_deriv_le hr U f
    (fun x hx => ⟨hU x hx,(hUd x hx).differentiableAt⟩)
    (continuousOn_const.mul (hEc.add hq)) hF hd ht
  change E t ≤ E 0 + ∫ x in Ι 0 t, D * (E x + q x) at h
  rw [integral_const_mul] at h
  exact h

end QG.Scalar.Geometry.AuxiliaryPrice
