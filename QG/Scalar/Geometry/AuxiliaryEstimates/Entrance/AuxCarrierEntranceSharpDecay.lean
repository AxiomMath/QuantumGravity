import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalGreen
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceScalarGreen

/-! Sharp inverse-distance values and inverse-square gradients on the
original periodic Newton entrance, at a fixed carrier, frequency and phase. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private CylinderInitialSlice.newton_flux_regular from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCriticalEquation
open private partialD_add_smooth from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceVectorGreenCurrent
open private radialConstant from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxTail

/-- Coefficients of the original vector blocks in the two flat flux slots. -/
private def vectorBlockCoeff (c : Constants) : Bool → ℝ × ℝ
  | false => (4 * c.gamma, 2)
  | true => (2, 0)

def vectorVacuumPotential (c : Constants) (a : Aux) (b : Bool) (i : Axis) : Function3 :=
  fun x => (vectorBlockCoeff c b).1 * a.1.2 i x + (vectorBlockCoeff c b).2 * a.2.2 i x

private theorem partialD_vectorVacuumPotential {c : Constants} {a : Aux}
    (ha : ∀ l, ContDiff ℝ 1 (auxiliarySlot a l)) (b : Bool) (i k : Axis) (x : Space3) :
    partialD (vectorVacuumPotential c a b i) k x =
      (vectorBlockCoeff c b).1 * partialD (a.1.2 i) k x +
        (vectorBlockCoeff c b).2 * partialD (a.2.2 i) k x := by
  have h₀ : ContDiff ℝ 1 (a.1.2 i) := ha (false,some i)
  have h₁ : ContDiff ℝ 1 (a.2.2 i) := ha (true,some i)
  unfold vectorVacuumPotential
  rw [partialD_add_smooth (contDiff_const.mul h₀) (contDiff_const.mul h₁),
    partialD_scale, partialD_scale]

private theorem longitudinal_vectorVacuumPotential {c : Constants} {a : Aux}
    (ha : ∀ l, ContDiff ℝ 1 (auxiliarySlot a l)) (b : Bool) (j k : Axis) (x : Space3) :
    longitudinal (vectorVacuumPotential c a b) j k x = physicalVacuumFlux c a x k (b,some j) := by
  have hkr : kr k j = kr j k := by simp only [kr, eq_comm (a := k)]
  cases b <;> simp only [longitudinal, divergence, partialD_vectorVacuumPotential ha,
    vectorBlockCoeff, Finset.sum_add_distrib, ← Finset.mul_sum, physicalVacuumFlux, hkr] <;> ring

private theorem vectorVacuumPotential_smooth {c : Constants} {a : Aux}
    (ha : ∀ l, ContDiff ℝ 2 (auxiliarySlot a l)) (b : Bool) (j : Axis) :
    ContDiff ℝ 2 (vectorVacuumPotential c a b j) :=
  (contDiff_const.mul (ha (false,some j))).add (contDiff_const.mul (ha (true,some j)))

private theorem norm_vector_linearCombination_le {p q a b P : ℝ}
    (hp : ‖p‖ ≤ P) (hq : ‖q‖ ≤ P) : ‖a * p + b * q‖ ≤ (‖a‖ + ‖b‖) * P := by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)))

/-- Both actual vector combinations have the signed physical Green representation. -/
theorem CarrierEntranceSlice.vector_green_representation
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume)
    (b : Bool) (x : Space3) (hx : 0 < ‖x‖) (i : Axis) :
    let H := baseDensityValues c (E.amplitude t) (a t)
    let D := baseDensityRates c (E.amplitude t) (a t)
    vectorVacuumPotential c (a t) b i x =
      -(∑ j : Axis, ∫ y, longitudinalGreen j i (x-y) *
        valueSource c (H y) (D y) (D y) (b,some j)) +
      ∑ j : Axis, ∑ k : Axis, ∫ y, longitudinalGreenGradient j i k (x-y) *
        fluxSource c (H y) (D y) ((b,some j),k) := by
  let H := baseDensityValues c (E.amplitude t) (a t)
  let D := baseDensityRates c (E.amplitude t) (a t)
  let V (j : Axis) : Function3 := fun y => valueSource c (H y) (D y) (D y) (b,some j)
  let F (j k : Axis) : Function3 := fun y => fluxSource c (H y) (D y) ((b,some j),k)
  let U := vectorVacuumPotential c (a t) b
  have ha₁ (j : AuxiliarySlot) : ContDiff ℝ 1 (auxiliarySlot (a t) j) := (ha j).of_le (by simp)
  have hU : ∀ j, ContDiff ℝ 2 (U j) := vectorVacuumPotential_smooth (fun j => (ha j).of_le (by simp)) b
  have hV (j : Axis) : Continuous (V j) :=
    (CylinderInitialSlice.newton_flux_regular (E.slice t) (b,some j)).1
  have hF (j k : Axis) : ContDiff ℝ 1 (F j k) := E.newtonFlux_contDiff t (b,some j) k
  have hEq (y : Space3) (j : Axis) : vectorLap U j y + divergence (F j) y = V j y := by
    have hSplit (k : Axis) : partialD (fun z => physicalVacuumFlux c (a t) z k (b,some j) + F j k z) k y =
        partialD (longitudinal U j k) k y + partialD (F j k) k y := by
      simp_rw [← longitudinal_vectorVacuumPotential ha₁ b j k]
      have hLt : ContDiff ℝ 1 (longitudinal U j k) := by
        unfold longitudinal
        exact ((partialD_smooth (m := 1) (hU k) j).add (partialD_smooth (m := 1) (hU j) k)).sub
          (contDiff_const.mul (divergence_smooth hU))
      exact partialD_add_smooth hLt (hF j k) k y
    have he := E.newtonEquation hu t (b,some j) y
    change divergence (fun k z => physicalVacuumFlux c (a t) z k (b,some j) + F j k z) y = V j y at he
    simp only [divergence, hSplit, Finset.sum_add_distrib] at he
    rw [← longitudinal_div hU]
    exact he
  obtain ⟨R,A,hR,hA,hFirst⟩ := E.first_spatial_decay hu t ha
  obtain ⟨T,C,hT,hC,hPoint⟩ := E.newtonSource_decay_of_decay hu t hR hA hFirst
  obtain ⟨_,_,_,_,hSup⟩ := E.newtonSources_of_decay hu t hR hA hFirst hL2
  let L := ‖(vectorBlockCoeff c b).1‖ + ‖(vectorBlockCoeff c b).2‖
  let P := L * A + C
  have hL : 0 ≤ L := by unfold L; positivity
  have hP : 0 ≤ P := add_nonneg (mul_nonneg hL hA) hC
  have hUE (y : Space3) (hy : T ≤ ‖y‖) (j : Axis) :
      ‖U j y‖ ≤ P * ‖y‖ ^ (-1 / 2 : ℝ) ∧
        ∀ k, ‖partialD (U j) k y‖ ≤ P * ‖y‖ ^ (-3 / 2 : ℝ) := by
    have h₀ := hFirst y (hT.trans hy) (false,some j)
    have h₁ := hFirst y (hT.trans hy) (true,some j)
    refine ⟨?_, fun k => ?_⟩
    · change ‖(vectorBlockCoeff c b).1 * (a t).1.2 j y +
        (vectorBlockCoeff c b).2 * (a t).2.2 j y‖ ≤ _
      exact ((norm_vector_linearCombination_le h₀.1 h₁.1).trans_eq (mul_assoc L A _).symm).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
    · rw [partialD_vectorVacuumPotential ha₁]
      exact ((norm_vector_linearCombination_le (h₀.2 k) (h₁.2 k)).trans_eq (mul_assoc L A _).symm).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
  have hFE (y : Space3) (hy : T ≤ ‖y‖) (j k : Axis) : ‖F j k y‖ ≤ P * ‖y‖ ^ (-2 : ℝ) := by
    have h := (hPoint y hy (b,some j) k).2.1
    rw [Real.rpow_neg (norm_nonneg y), Real.rpow_two]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hL hA)) (by positivity))
  exact longitudinal_newton_with_flux hU hV (fun j => (hSup (b,some j)).1) hF hEq hP hUE hFE
    (fun j k => ((hSup (b,some j)).2.2 k).2) x hx i


private theorem CarrierEntranceSlice.sharp_vector_value_decay
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ (x : Space3), T ≤ ‖x‖ → ∀ (b : Bool) (i : Axis),
      ‖auxiliarySlot (a t) (b,some i) x‖ ≤ C / ‖x‖ := by
  let H := baseDensityValues c (E.amplitude t) (a t)
  let D := baseDensityRates c (E.amplitude t) (a t)
  let V (b : Bool) (j : Axis) : Function3 := fun y => valueSource c (H y) (D y) (D y) (b,some j)
  let F (b : Bool) (j k : Axis) : Function3 := fun y => fluxSource c (H y) (D y) ((b,some j),k)
  obtain ⟨R,A,hR,hA,hFirst⟩ := E.first_spatial_decay hu t ha
  obtain ⟨T,C,hT,hC,hSup⟩ := E.newtonSources_of_decay hu t hR hA hFirst hL2
  choose M hM hEnv using fun (b : Bool) (j k : Axis) => ((hSup (b,some j)).2.2 k).2
  let C₀ : ℝ := 8 / (32 * Real.pi)
  let C₁ : ℝ := 12 / (32 * Real.pi)
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  let L₀ (b : Bool) (j : Axis) := C₀ * (2 * (∫ y, ‖V b j y‖) + 2 * newtonBallConstant * C)
  let L₁ (b : Bool) (j k : Axis) := 6 * radialConstant * C₁ * M b j k
  let L (b : Bool) := (∑ j, L₀ b j) + ∑ j, ∑ k, L₁ b j k
  have hL₀ (b : Bool) (j : Axis) : 0 ≤ L₀ b j := by
    dsimp only [L₀, newtonBallConstant]
    positivity
  have hL₁ (b : Bool) (j k : Axis) : 0 ≤ L₁ b j k := by
    dsimp only [L₁, radialConstant]
    exact mul_nonneg (by positivity) (hM b j k)
  have hL (b : Bool) : 0 ≤ L b :=
    add_nonneg (Finset.sum_nonneg fun j _ => hL₀ b j)
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hL₁ b j k)
  have hP (x : Space3) (hx : 2 * T ≤ ‖x‖) (b : Bool) (i : Axis) :
      ‖vectorVacuumPotential c (a t) b i x‖ ≤ L b / ‖x‖ := by
    have hxp : 0 < ‖x‖ := by linarith
    have hV (j : Axis) : ‖∫ y, longitudinalGreen j i (x-y) * V b j y‖ ≤ L₀ b j / ‖x‖ :=
      (newton_tail hC₀ hC (hSup (b,some j)).1
      (longitudinalGreen_measurable j i) (norm_longitudinalGreen_le j i)
      (Eventually.of_forall (hSup (b,some j)).2.1) x hxp (by linarith)).2
    have hF (j k : Axis) : ‖∫ y, longitudinalGreenGradient j i k (x-y) * F b j k y‖ ≤ L₁ b j k / ‖x‖ :=
      (derivative_newton_tail hC₁ (hM b j k)
      (longitudinalGreenGradient_measurable j i k) ((hSup (b,some j)).2.2 k).1
      (norm_longitudinalGreenGradient_le j i k) (hEnv b j k) x hxp).2
    have he : vectorVacuumPotential c (a t) b i x = -(∑ j : Axis, ∫ y, longitudinalGreen j i (x-y) * V b j y) +
        ∑ j : Axis, ∑ k : Axis, ∫ y, longitudinalGreenGradient j i k (x-y) * F b j k y :=
      E.vector_green_representation hu t ha hL2 b x hxp i
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hV j))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hF j k)))).trans_eq
      (by simp only [L, Finset.sum_div, add_div])
  let P := L true / 2
  let W := L false / 2 + ‖2 * c.gamma‖ * P
  have hP₀ : 0 ≤ P := div_nonneg (hL true) (by norm_num)
  have hW : 0 ≤ W := add_nonneg (div_nonneg (hL false) (by norm_num)) (mul_nonneg (norm_nonneg _) hP₀)
  refine ⟨2 * T,P + W,by linarith,add_nonneg hP₀ hW,fun x hx b i => ?_⟩
  have hxp : 0 < ‖x‖ := by linarith
  have he₀ : (a t).1.2 i x = (1 / 2 : ℝ) * vectorVacuumPotential c (a t) true i x := by
    simp only [vectorVacuumPotential, vectorBlockCoeff]
    ring
  have he₁ : (a t).2.2 i x = (1 / 2 : ℝ) * vectorVacuumPotential c (a t) false i x -
      (2 * c.gamma) * (a t).1.2 i x := by
    simp only [vectorVacuumPotential, vectorBlockCoeff]
    ring
  have hp : ‖(a t).1.2 i x‖ ≤ P / ‖x‖ := by
    rw [he₀, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (hP x hx true i) (by positivity)).trans_eq (by unfold P; ring)
  cases b
  · exact hp.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hW) hxp.le)
  · change ‖(a t).2.2 i x‖ ≤ _
    rw [he₁]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hP x hx false i) (by positivity : 0 ≤ (1 / 2 : ℝ)))
      (mul_le_mul_of_nonneg_left hp (norm_nonneg (2 * c.gamma)))
    exact (h.trans_eq (by unfold W; ring)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hP₀) hxp.le)

/-- At fixed carrier, frequency and phase, all original auxiliary values
are inverse-distance and all first spatial derivatives are inverse-square,
uniformly outside a common ball. The physical rate price uses Lebesgue L². -/
theorem CarrierEntranceSlice.sharp_first_spatial_decay
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ (x : Space3), T ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ C / ‖x‖ ∧
        ∀ k, ‖partialD (auxiliarySlot (a t) j) k x‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨S,CS,hS,hCS,hs⟩ := E.sharp_scalar_value_decay hu t ha hL2
  obtain ⟨V,CV,hV,hCV,hv⟩ := E.sharp_vector_value_decay hu t ha hL2
  apply E.first_spatial_decay_of_value hu t ha (R₀ := max S V) (C₀ := max CS CV)
    (hCS.trans (le_max_left CS CV))
  intro x hx j
  have hxp : 0 ≤ ‖x‖ := norm_nonneg x
  rcases j with ⟨b, (_ | i)⟩
  · exact (hs x ((le_max_left S V).trans hx) b).trans
      (div_le_div_of_nonneg_right (le_max_left CS CV) hxp)
  · exact (hv x ((le_max_right S V).trans hx) b i).trans
      (div_le_div_of_nonneg_right (le_max_right CS CV) hxp)

/-- At a fixed carrier, frequency and phase the rescaled cutoff Hessian
has inverse-distance cost in spatial Lebesgue L⁴ on the original entrance. -/
theorem CarrierEntranceSlice.sharp_annular_hessian_L4
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → ‖z‖ = 1 →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) (dilatedAux (a t) r)) ≤ C / r := by
  obtain ⟨_,C,_,hC,hEnd⟩ := E.sharp_first_spatial_decay hu t ha hL2
  obtain ⟨R,P,hR,hP,hBound⟩ := E.annular_hessian_L4_of_value hu t ha hC (fun x hx j => (hEnd x hx j).1)
  exact ⟨R,P,hR,hP,fun r z hr hz => hBound r z hr (by rw [hz]; norm_num)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
