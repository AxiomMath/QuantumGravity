import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCommutedEquation
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCoefficientJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeAnnular

/-! The load in the differentiated physical equation on rescaled annuli. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private slotValueMap densityValuePerturbation_split dilatedRates_entry
  slotValueMap_norm_le_of_bounds from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private partialD_add_at from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation

private theorem fderiv_axis_linear_add_pi {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : (ι → ℝ) →L[ℝ] F) {v : Space3 → F} {w : ι → Function3} {x : Space3}
    (hv : DifferentiableAt ℝ v x) (hw : ∀ i, DifferentiableAt ℝ (w i) x) (k : Axis) :
    fderiv ℝ (fun y => v y + T (fun i => w i y)) x (axis k) =
      fderiv ℝ v x (axis k) + T (fun i => partialD (w i) k x) := by
  have hπ : DifferentiableAt ℝ (fun y i => w i y) x := differentiableAt_pi.mpr hw
  have hT : DifferentiableAt ℝ (fun y => T (fun i => w i y)) x :=
    T.differentiableAt.comp x hπ
  have hTf : fderiv ℝ (fun y => T (fun i => w i y)) x =
      (fderiv ℝ T (fun i => w i x)).comp (fderiv ℝ (fun y i => w i y) x) :=
    fderiv_comp x T.differentiableAt hπ
  rw [fderiv_fun_add hv hT, add_apply, hTf, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_pi hw]
  rfl

private theorem partialD_add_rate_sum {v : Function3} {w : AuxiliarySlot × Axis → Function3}
    {x : Space3} (hv : DifferentiableAt ℝ v x) (hw : ∀ l, DifferentiableAt ℝ (w l) x)
    (i : RateIndex) (k : Axis) :
    partialD (fun y => v y + ∑ l, w l y * rateGradientEntry l i) k x =
      partialD v k x + ∑ l, partialD (w l) k x * rateGradientEntry l i := by
  have hmul (l : AuxiliarySlot × Axis) :
      DifferentiableAt ℝ (fun y => w l y * rateGradientEntry l i) x :=
    (hw l).mul_const _
  rw [partialD_add_at hv (DifferentiableAt.fun_sum fun l _ => hmul l),
    partialD_sum _ (fun l _ => hmul l)]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [partialD, fderiv_mul_const (hw l), smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The exact Cartesian commutator has a small coefficient on the third
derivatives of the eight stationary auxiliary fields. -/
theorem CarrierEntranceSlice.annularCommutedLoad_bound (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
      (_E : CarrierEntranceSlice c Q u a) (_hu : CarrierInput S Q B u)
      {η : ℝ}, 0 < η → ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (t r : ℝ) (x : Space3), 0 < r → η ≤ ‖x‖ →
      let b := dilatedAux (a t) r
      let F := A / r ^ m
      ∀ k : Axis, ∀ {V G H J : ℝ}, 0 ≤ V → 0 ≤ G → 0 ≤ H → 0 ≤ J → V + F < δ →
      (∀ j, ‖auxiliarySlot b j x‖ ≤ V) →
      (∀ j k, ‖partialD (auxiliarySlot b j) k x‖ ≤ G) →
      (∀ j k l, ‖partialD (partialD (auxiliarySlot b j) k) l x‖ ≤ H) →
      (∀ j l n, ‖partialD (partialD (auxiliarySlot (spatialDAux b k) j) l) n x‖ ≤ J) →
      ∀ j, ‖divergence (fun i p => physicalVacuumFlux c (spatialDAux b k) p i j) x‖ ≤
        C * ((G + F)^3 + (G + F) * (H + F) + (V + F) * (J + F)) := by
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := exists_commutedNewtonLoad_size_le c
  let M : ℝ := ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let L := 1 + ‖slotValueMap‖ + M
  have hL : 1 ≤ L := by dsimp [L]; linarith [norm_nonneg slotValueMap]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLval : ‖slotValueMap‖ ≤ L := by dsimp [L]; linarith
  have hLrate : M ≤ L := by dsimp [L]; linarith [norm_nonneg slotValueMap]
  have add_bound {p q S F m : ℝ} (hS : 0 ≤ S) (hF : 0 ≤ F) (hm : m ≤ L)
      (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ m * S) : ‖p + q‖ ≤ L * (S + F) := by
    refine (norm_add_le _ _).trans ((add_le_add hp hq).trans ?_)
    rw [mul_add, add_comm (L * S)]
    exact add_le_add (le_mul_of_one_le_left hF hL) (mul_le_mul_of_nonneg_right hm hS)
  have hB (i : RateIndex) : ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ ≤ M :=
    Finset.single_le_sum (f := fun i => ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖)
      (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hSum (i : RateIndex) (f : AuxiliarySlot × Axis → ℝ) {P : ℝ} (hP : 0 ≤ P)
      (hf : ∀ l, ‖f l‖ ≤ P) : ‖∑ l, f l * rateGradientEntry l i‖ ≤ M * P := by
    calc
      _ ≤ ∑ l, ‖f l * rateGradientEntry l i‖ := norm_sum_le _ _
      _ ≤ ∑ l, P * ‖rateGradientEntry l i‖ := by
        exact Finset.sum_le_sum fun l _ => by rw [norm_mul]; gcongr; exact hf l
      _ = (∑ l, ‖rateGradientEntry l i‖) * P := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M * P := mul_le_mul_of_nonneg_right (hB i) hP
  have hL₂ : L ^ 2 ≤ L ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL)]
  refine ⟨δ/L, K * L^3, div_pos hδ hLpos, by positivity, ?_⟩
  intro S Q B u a E hu η hη m
  obtain ⟨A,hA,hFree⟩ := E.rapid_dilatedFree_second hu hη m
  refine ⟨A,hA,?_⟩
  intro t r x hr hx
  dsimp only
  let b := dilatedAux (a t) r
  let F := A / r ^ m
  let Z₀ := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • p))
  let D₀ := fun p => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • p))
  let Z := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • p))
  let D := fun p => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • p))
  intro k V G H J hV hG hH hJ hSmall hValue hGrad hHess hThird j
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have cap (p : ℝ) (hp : r^m * p ≤ A) : p ≤ F :=
    (le_div_iff₀ (pow_pos hr m)).mpr (by simpa only [mul_comm p] using hp)
  obtain ⟨hZ₀,hD₀,hv₀,hv₁,hv₂,hd₀,hd₁,hd₂⟩ := hFree t r x hr hx
  have ha (l : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot (a t) l) :=
    ((E.slice t).regular _ (auxiliarySlot_mem _ l)).1.of_le (by decide)
  have hb (l : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot b l) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha l).comp (contDiff_id.const_smul r)
  let w := fun l => auxiliarySlot b l
  let dw := fun l : AuxiliarySlot × Axis => partialD (w l.1) l.2
  have hw₂ (l : AuxiliarySlot) : ContDiff ℝ 2 (w l) := (hb l).of_le (by decide)
  have hdw₂ (l : AuxiliarySlot × Axis) : ContDiff ℝ 2 (dw l) :=
    partialD_smooth (m := 2) (hb l.1) l.2
  have diff (f : Function3) (hf : ContDiff ℝ 2 f) (p : Space3) : DifferentiableAt ℝ f p :=
    (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero p
  have diffD (f : Function3) (hf : ContDiff ℝ 2 f) (p : Space3) (l : Axis) :
      DifferentiableAt ℝ (partialD f l) p :=
    (partialD_smooth (m := 1) hf l).differentiable one_ne_zero p
  have hZeq : Z = fun p => Z₀ p + slotValueMap (fun l => w l p) :=
    funext fun p => densityValuePerturbation_split c (E.amplitude t) (a t) (r • p)
  have hRates (i : RateIndex) : (fun p => (D p).entry i) = fun p =>
      (D₀ p).entry i + ∑ l, dw l p * rateGradientEntry l i :=
    funext (dilatedRates_entry c (E.slice t).smooth (fun l => (ha l).of_le (by decide)) r i)
  have hZS : ContDiff ℝ 2 Z := by
    rw [hZeq]
    exact hZ₀.add (slotValueMap.contDiff.comp (contDiff_pi.mpr hw₂))
  have hDS (i : RateIndex) : ContDiff ℝ 2 (fun p => (D p).entry i) := by
    rw [hRates i]
    exact (hD₀ i).add (ContDiff.sum fun l _ => (hdw₂ l).mul contDiff_const)
  have hZform (l : Axis) : (fun p => fderiv ℝ Z p (axis l)) =
      fun p => fderiv ℝ Z₀ p (axis l) + slotValueMap (fun j => partialD (w j) l p) := by
    funext p
    rw [hZeq]
    exact fderiv_axis_linear_add_pi slotValueMap
      ((hZ₀.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero p)
      (fun j => diff _ (hw₂ j) p) l
  have hDform (i : RateIndex) (l : Axis) : partialD (fun p => (D p).entry i) l =
      fun p => partialD (fun y => (D₀ y).entry i) l p +
        ∑ j, partialD (dw j) l p * rateGradientEntry j i := by
    funext p
    rw [hRates i]
    exact partialD_add_rate_sum (diff _ (hD₀ i) p) (fun j => diff _ (hdw₂ j) p) i l
  have value_bound {v : ValueCoordinates} {s : AuxiliarySlot → ℝ} {P : ℝ} (hP : 0 ≤ P)
      (hv : ‖v‖ ≤ F) (hs : ∀ l, ‖s l‖ ≤ P) : ‖v + slotValueMap s‖ ≤ L * (P + F) := by
    refine (norm_add_le _ _).trans ((add_le_add hv (slotValueMap_norm_le_of_bounds P hP s hs)).trans ?_)
    rw [mul_add, add_comm (L * P)]
    exact add_le_add (le_mul_of_one_le_left hF hL) (mul_le_mul_of_nonneg_right hLval hP)
  have hZbound : ‖Z x‖ ≤ L * (V + F) := by
    rw [hZeq]
    exact value_bound hV (cap _ hv₀) hValue
  have hZ₁ (l : Axis) : ‖fderiv ℝ Z x (axis l)‖ ≤ L * (G + F) := by
    rw [congrFun (hZform l) x]
    exact value_bound hG (cap _ (hv₁ l)) (fun j => hGrad j l)
  have hZ₂ (l n : Axis) : ‖fderiv ℝ (fun p => fderiv ℝ Z p (axis l)) x (axis n)‖ ≤ L * (H + F) := by
    rw [hZform, fderiv_axis_linear_add_pi slotValueMap
      (((hZ₀.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const).differentiable one_ne_zero x)
      (fun j => diffD _ (hw₂ j) x l)]
    exact value_bound hH (cap _ (hv₂ l n)) (fun j => hHess j l n)
  have hDval (i : RateIndex) : ‖(D x).entry i‖ ≤ L * (G + F) := by
    rw [congrFun (hRates i) x]
    exact add_bound hG hF hLrate (cap _ (hd₀ i)) (hSum i _ hG (fun j => hGrad j.1 j.2))
  have hD₁ (i : RateIndex) (l : Axis) : ‖partialD (fun p => (D p).entry i) l x‖ ≤ L * (H + F) := by
    rw [congrFun (hDform i l) x]
    exact add_bound hH hF hLrate (cap _ (hd₁ i l)) (hSum i _ hH (fun j => hHess j.1 j.2 l))
  have hD₂ (i : RateIndex) (l : Axis) :
      ‖partialD (partialD (fun p => (D p).entry i) l) k x‖ ≤ L * (J + F) := by
    rw [hDform, partialD_add_rate_sum (diffD _ (hD₀ i) x l) (fun j => diffD _ (hdw₂ j) x l)]
    refine add_bound hJ hF hLrate (cap _ (hd₂ i l k)) (hSum i _ hJ (fun j => ?_))
    change ‖partialD (partialD (partialD (w j.1) j.2) l) k x‖ ≤ J
    rw [partialD_comm (hdw₂ j) l k, partialD_comm (hw₂ j.1) j.2 k]
    simpa only [auxiliarySlot_spatialDAux] using hThird j.1 j.2 l
  have hZsmall : ‖Z x‖ < δ :=
    hZbound.trans_lt ((mul_comm L _).trans_lt ((lt_div_iff₀ hLpos).mp hSmall))
  have h := hLoad Z D j k x (G := L * (G + F)) (H := L * (H + F)) (J := L * (J + F))
    (by positivity) (by positivity) (by positivity) hZsmall hZS hDS hDval hD₁ hD₂ hZ₁ hZ₂
  rw [E.dilatedNewtonEquation_spatialD hu t r ha j k]
  refine h.trans ?_
  calc
    _ ≤ K * ((L * (G + F)) ^ 3 + (L * (G + F)) * (L * (H + F)) +
          (L * (V + F)) * (L * (J + F))) := by gcongr
    _ = K * (L^3 * (G + F)^3 + L^2 * ((G + F) * (H + F)) +
          L^2 * ((V + F) * (J + F))) := by ring
    _ ≤ K * (L^3 * (G + F)^3 + L^3 * ((G + F) * (H + F)) +
          L^3 * ((V + F) * (J + F))) := by gcongr
    _ = _ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
