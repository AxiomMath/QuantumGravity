import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDilatedLoad
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCommutedLoad

/-! The first commutator of the developed restart equation on physical annuli. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private slotValueMap slotValueMap_norm_le_of_bounds from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private densityValuePerturbation_shiftJet scaleRates_shiftJet_entry from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDilatedLoad
open private fderiv_axis_linear_add_pi partialD_add_rate_sum from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCommutedLoad
open private valueCoefficientAt fluxCoefficientAt from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound
open private exists_commutedCoefficient_bounds partialD_differentiableAt_of_contDiffAt partialD_sub_at
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCoefficientJets

set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

/-- Two scaled directional jets of a profile at an exterior point. -/
def ReopenedOfferSecondJetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space3 → E) (x : Space3) (F : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ‖f x‖ ≤ F ∧ (∀ l : Axis, ‖fderiv ℝ f x (axis l)‖ ≤ F) ∧
    ∀ l k : Axis, ‖fderiv ℝ (fun y => fderiv ℝ f y (axis l)) x (axis k)‖ ≤ F

/-- The old and free-added developed densities, with the same dilation
of the rates as in the actual restart equation. -/
def ReopenedOfferAnnularSecondBackground (c : Constants) (v : CarrierData)
    (Z : Development) (t r : ℝ) (x : Space3) (F : ℝ) : Prop :=
  let Z₀ := fun p => densityValuePerturbation (offerDensityValues Z (t,r • p))
  let D₀ := fun p => scaleRates r (offerDensityRates c Z (t,r • p))
  let Zb := fun p => densityValuePerturbation
    ((offerDensityValues Z (t,r • p)).shiftBy (restartFreeValueIncrement c v (r • p)) 1)
  let Db := fun p => scaleRates r
    ((offerDensityRates c Z (t,r • p)).shiftBy (restartFreeRateIncrement c v (r • p)) 1)
  (ReopenedOfferSecondJetBound Z₀ x F ∧ ReopenedOfferSecondJetBound Zb x F) ∧
    ∀ i, ReopenedOfferSecondJetBound (fun p => (D₀ p).entry i) x F ∧
      ReopenedOfferSecondJetBound (fun p => (Db p).entry i) x F

private def reopenedNewtonLoad (c : Constants) (Z : Space3 → ValueCoordinates)
    (D : Space3 → DensityRates) (j : AuxiliarySlot) : Function3 :=
  fun x => valueSource c (perturbValues (Z x)) (D x) (D x) j -
    divergence (fun i y => fluxSource c (perturbValues (Z y)) (D y) (j,i)) x

private theorem reopenedNewtonLoad_differentiableAt (c : Constants) {Z : Space3 → ValueCoordinates}
    {D : Space3 → DensityRates} {x : Space3} (hZ : ContDiff ℝ 2 Z)
    (hD : ∀ i, ContDiff ℝ 2 (fun p => (D p).entry i))
    (hV : ∀ i, AnalyticAt ℝ (valueCoefficientAt c i) (Z x))
    (hF : ∀ i, AnalyticAt ℝ (fluxCoefficientAt c i) (Z x)) (j : AuxiliarySlot) :
    DifferentiableAt ℝ (reopenedNewtonLoad c Z D j) x := by
  have hs (i l : RateIndex) : ContDiffAt ℝ 2
      (fun y => valueCoefficientAt c (j,i,l) (Z y) * (D y).entry i * (D y).entry l) x :=
    (((hV (j,i,l)).contDiffAt.comp x hZ.contDiffAt).mul (hD i).contDiffAt).mul (hD l).contDiffAt
  have ht (a : Axis) (i l : RateIndex) : ContDiffAt ℝ 2
      (fun y => fluxCoefficientAt c (i,l) (Z y) *
        (rateGradientEntry (j,a) i * (D y).entry l + (D y).entry i * rateGradientEntry (j,a) l)) x :=
    ((hF (i,l)).contDiffAt.comp x hZ.contDiffAt).mul
      ((contDiffAt_const.mul (hD l).contDiffAt).add ((hD i).contDiffAt.mul contDiffAt_const))
  have hf (a : Axis) : ContDiffAt ℝ 2 (fun y => fluxSource c (perturbValues (Z y)) (D y) (j,a)) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ => ht a i l
  have hv : ContDiffAt ℝ 2 (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ => hs i l
  exact (hv.differentiableAt (by decide)).sub (DifferentiableAt.fun_sum
    fun i _ => partialD_differentiableAt_of_contDiffAt (hf i) i)

/-- Commute one Cartesian derivative through the literal difference of the
new and old Newton loads. The coefficient on the third auxiliary derivatives
is small on the annulus, as it is for the uncommuted equation. -/
theorem exists_reopenedOffer_commutedLoad_bound (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
      (_hv : RestartInput S ξ v) (_hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
      (_hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
      (_hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
        (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
      (r : ℝ) (x : Space3),
      let b := dilatedAux (A θ) r
      ∀ (k : Axis) {V G H J F : ℝ}, 0 ≤ V → 0 ≤ G → 0 ≤ H → 0 ≤ J → 0 ≤ F → V + F < δ →
      ReopenedOfferAnnularSecondBackground c v (Z θ) t r x F →
      (∀ j, ‖auxiliarySlot b j x‖ ≤ V) →
      (∀ j k, ‖partialD (auxiliarySlot b j) k x‖ ≤ G) →
      (∀ j k l, ‖partialD (partialD (auxiliarySlot b j) k) l x‖ ≤ H) →
      (∀ j l n, ‖partialD (partialD (auxiliarySlot (spatialDAux b k) j) l) n x‖ ≤ J) →
      ∀ j, ‖divergence (fun i p => physicalVacuumFlux c (spatialDAux b k) p i j) x‖ ≤
        C * ((G + F)^3 + (G + F) * (H + F) + (V + F) * (J + F)) := by
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := exists_commutedNewtonLoad_size_le c
  obtain ⟨ε,_,hε,_,hAnaly⟩ := exists_commutedCoefficient_bounds c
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
  refine ⟨min δ ε / L, 2 * K * L^3, div_pos (lt_min hδ hε) hLpos, by positivity, ?_⟩
  intro S ξ t v Z A hv hAux hWeak θ hOld r x b k V G H J F
    hV hG hH hJ hF hSmall hBack hValue hGrad hHess hThird j
  let Z₀ := fun p => densityValuePerturbation (offerDensityValues (Z θ) (t,r • p))
  let D₀ := fun p => scaleRates r (offerDensityRates c (Z θ) (t,r • p))
  let Zb := fun p => densityValuePerturbation
    ((offerDensityValues (Z θ) (t,r • p)).shiftBy (restartFreeValueIncrement c v (r • p)) 1)
  let Db := fun p => scaleRates r
    ((offerDensityRates c (Z θ) (t,r • p)).shiftBy (restartFreeRateIncrement c v (r • p)) 1)
  let Z₁ := fun p => densityValuePerturbation (reopenedOfferValues c v (Z θ) t (A θ) (r • p))
  let D₁ := fun p => scaleRates r (reopenedOfferRates c v (Z θ) t (A θ) (r • p))
  have hOldZ : ReopenedOfferSecondJetBound Z₀ x F := hBack.1.1
  have hOldD (i : RateIndex) : ReopenedOfferSecondJetBound (fun p => (D₀ p).entry i) x F :=
    (hBack.2 i).1
  have hBaseZ : ReopenedOfferSecondJetBound Zb x F := hBack.1.2
  have hBaseD (i : RateIndex) : ReopenedOfferSecondJetBound (fun p => (Db p).entry i) x F :=
    (hBack.2 i).2
  obtain ⟨hZb,hv₀,hv₁,hv₂⟩ := hBaseZ
  have hDb (i : RateIndex) := (hBaseD i).1
  have ha (l : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot (A θ) l) :=
    (hAux θ l).of_le (by decide)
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
  have hZeq : Z₁ = fun p => Zb p + slotValueMap (fun l => w l p) :=
    funext fun p => densityValuePerturbation_shiftJet _ (A θ) (r • p)
  have hRates (i : RateIndex) : (fun p => (D₁ p).entry i) = fun p =>
      (Db p).entry i + ∑ l, dw l p * rateGradientEntry l i :=
    funext fun p => scaleRates_shiftJet_entry (fun l => (ha l).of_le (by decide)) _ r i p
  have hZS : ContDiff ℝ 2 Z₁ := by
    rw [hZeq]
    exact hZb.add (slotValueMap.contDiff.comp (contDiff_pi.mpr hw₂))
  have hDS (i : RateIndex) : ContDiff ℝ 2 (fun p => (D₁ p).entry i) := by
    rw [hRates i]
    exact (hDb i).add (ContDiff.sum fun l _ => (hdw₂ l).mul contDiff_const)
  have hZform (l : Axis) : (fun p => fderiv ℝ Z₁ p (axis l)) =
      fun p => fderiv ℝ Zb p (axis l) + slotValueMap (fun j => partialD (w j) l p) := by
    funext p
    rw [hZeq]
    exact fderiv_axis_linear_add_pi slotValueMap
      ((hZb.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero p)
      (fun j => diff _ (hw₂ j) p) l
  have hDform (i : RateIndex) (l : Axis) : partialD (fun p => (D₁ p).entry i) l =
      fun p => partialD (fun y => (Db y).entry i) l p +
        ∑ j, partialD (dw j) l p * rateGradientEntry j i := by
    funext p
    rw [hRates i]
    exact partialD_add_rate_sum (diff _ (hDb i) p) (fun j => diff _ (hdw₂ j) p) i l
  have value_bound {v : ValueCoordinates} {s : AuxiliarySlot → ℝ} {P : ℝ} (hP : 0 ≤ P)
      (hv : ‖v‖ ≤ F) (hs : ∀ l, ‖s l‖ ≤ P) : ‖v + slotValueMap s‖ ≤ L * (P + F) := by
    refine (norm_add_le _ _).trans ((add_le_add hv (slotValueMap_norm_le_of_bounds P hP s hs)).trans ?_)
    rw [mul_add, add_comm (L * P)]
    exact add_le_add (le_mul_of_one_le_left hF hL) (mul_le_mul_of_nonneg_right hLval hP)
  have hZbound : ‖Z₁ x‖ ≤ L * (V + F) := by
    rw [hZeq]
    exact value_bound hV (hv₀) hValue
  have hValue₁ (l : Axis) : ‖fderiv ℝ Z₁ x (axis l)‖ ≤ L * (G + F) := by
    rw [congrFun (hZform l) x]
    exact value_bound hG (hv₁ l) (fun j => hGrad j l)
  have hValue₂ (l n : Axis) : ‖fderiv ℝ (fun p => fderiv ℝ Z₁ p (axis l)) x (axis n)‖ ≤ L * (H + F) := by
    rw [hZform, fderiv_axis_linear_add_pi slotValueMap
      (((hZb.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const).differentiable one_ne_zero x)
      (fun j => diffD _ (hw₂ j) x l)]
    exact value_bound hH (hv₂ l n) (fun j => hHess j l n)
  have hDval (i : RateIndex) : ‖(D₁ x).entry i‖ ≤ L * (G + F) := by
    rw [congrFun (hRates i) x]
    exact add_bound hG hF hLrate ((hBaseD i).2.1) (hSum i _ hG (fun j => hGrad j.1 j.2))
  have hRate₁ (i : RateIndex) (l : Axis) : ‖partialD (fun p => (D₁ p).entry i) l x‖ ≤ L * (H + F) := by
    rw [congrFun (hDform i l) x]
    exact add_bound hH hF hLrate ((hBaseD i).2.2.1 l) (hSum i _ hH (fun j => hHess j.1 j.2 l))
  have hRate₂ (i : RateIndex) (l : Axis) :
      ‖partialD (partialD (fun p => (D₁ p).entry i) l) k x‖ ≤ L * (J + F) := by
    rw [hDform, partialD_add_rate_sum (diffD _ (hDb i) x l) (fun j => diffD _ (hdw₂ j) x l)]
    refine add_bound hJ hF hLrate ((hBaseD i).2.2.2 l k) (hSum i _ hJ (fun j => ?_))
    change ‖partialD (partialD (partialD (w j.1) j.2) l) k x‖ ≤ J
    rw [partialD_comm (hdw₂ j) l k, partialD_comm (hw₂ j.1) j.2 k]
    simpa only [auxiliarySlot_spatialDAux] using hThird j.1 j.2 l
  have hs : L * (V + F) < min δ ε :=
    (mul_comm L _).trans_lt ((lt_div_iff₀ hLpos).mp hSmall)
  have hZsmall : ‖Z₁ x‖ < min δ ε := hZbound.trans_lt hs
  have hFsmall : F < min δ ε :=
    ((le_add_of_nonneg_left hV).trans (le_mul_of_one_le_left (add_nonneg hV hF) hL)).trans_lt hs
  have hZ₀small := hOldZ.2.1.trans_lt hFsmall
  have hNear₁ := hAnaly (Z₁ x) (hZsmall.trans_le (min_le_right _ _))
  have hNear₀ := hAnaly (Z₀ x) (hZ₀small.trans_le (min_le_right _ _))
  have hDiff₁ := reopenedNewtonLoad_differentiableAt c hZS hDS
    (fun i => (hNear₁.1 i).1) (fun i => (hNear₁.2 i).1) j
  have hDiff₀ := reopenedNewtonLoad_differentiableAt c hOldZ.1 (fun i => (hOldD i).1)
    (fun i => (hNear₀.1 i).1) (fun i => (hNear₀.2 i).1) j
  have hEq : divergence (fun i p => physicalVacuumFlux c b p i j) =
      fun p => reopenedNewtonLoad c Z₁ D₁ j p - reopenedNewtonLoad c Z₀ D₀ j p := by
    funext p
    simpa only [reopenedNewtonLoad, Z₁, Z₀, perturbValues_densityValuePerturbation]
      using reopenedOffer_dilatedNewtonEquation hv hAux hWeak θ hOld r j p
  rw [physicalVacuumDivergence_spatialDAux c hb, hEq, partialD_sub_at hDiff₁ hDiff₀]
  have hLoad₁ := hLoad Z₁ D₁ j k x (G := L * (G + F)) (H := L * (H + F)) (J := L * (J + F))
    (by positivity) (by positivity) (by positivity) (hZsmall.trans_le (min_le_left _ _))
    hZS hDS hDval hRate₁ hRate₂ hValue₁ hValue₂
  have hLoad₀ := hLoad Z₀ D₀ j k x hF hF hF (hZ₀small.trans_le (min_le_left _ _)) hOldZ.1
    (fun i => (hOldD i).1) (fun i => (hOldD i).2.1) (fun i l => (hOldD i).2.2.1 l)
    (fun i l => (hOldD i).2.2.2 l k) hOldZ.2.2.1 hOldZ.2.2.2
  refine (norm_sub_le _ _).trans ((add_le_add hLoad₁ hLoad₀).trans ?_)
  let P := (G + F)^3 + (G + F) * (H + F) + (V + F) * (J + F)
  have h₁ : K * ((L * (G + F))^3 + (L * (G + F)) * (L * (H + F)) +
      ‖Z₁ x‖ * (L * (J + F))) ≤ K * L^3 * P := by
    calc
      _ ≤ K * ((L * (G + F))^3 + (L * (G + F)) * (L * (H + F)) +
          (L * (V + F)) * (L * (J + F))) := by gcongr
      _ = K * (L^3 * (G + F)^3 + L^2 * ((G + F) * (H + F)) +
          L^2 * ((V + F) * (J + F))) := by ring
      _ ≤ K * (L^3 * (G + F)^3 + L^3 * ((G + F) * (H + F)) +
          L^3 * ((V + F) * (J + F))) := by gcongr
      _ = _ := by dsimp [P]; ring
  have h₂ : K * (F^3 + F * F + ‖Z₀ x‖ * F) ≤ K * P := by
    dsimp [P]
    gcongr
    all_goals first | exact hOldZ.2.1.trans (by linarith) | linarith
  have hKL : K ≤ K * L^3 :=
    le_mul_of_one_le_right hK (one_le_pow₀ hL)
  exact (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right hKL (by dsimp [P]; positivity))))
    |>.trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
