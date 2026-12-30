import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferNewtonEquation
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad

/-! Pointwise load control for the actual reopened elliptic equation on the physical annuli. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private slotValueMap slotValueMap_norm_le_of_bounds
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private partialD_spatialDilate
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private entry_scaleRates partialD_add_at
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
open private jetRateEntry_expand from QG.Scalar.Geometry.Dirichlet.RateContraction

private theorem densityValuePerturbation_shiftJet (H : DensityValues) (a : Aux) (x : Space3) :
    densityValuePerturbation (H.shiftBy (valuesOfJet (auxiliaryJetAt a x)) 1) =
      densityValuePerturbation H + slotValueMap (fun j => auxiliarySlot a j x) := by
  ext i j
  · simp only [densityValuePerturbation, DensityValues.shiftBy, Matrix.add_apply, one_smul, Matrix.of_apply,
      one_mul, Prod.fst_add, Pi.add_apply, slotValueMap, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, auxiliarySlot, valuesOfJet, auxiliaryJetAt, auxiliaryJet]
    ring
  · simp only [densityValuePerturbation, DensityValues.shiftBy, slotValueMap,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Prod.snd_add,
      Prod.fst_add, valuesOfJet, auxiliaryJetAt, auxiliaryJet, auxiliarySlot, one_mul]
  · simp only [densityValuePerturbation, DensityValues.shiftBy, slotValueMap,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Prod.snd_add, Pi.add_apply, valuesOfJet, auxiliaryJetAt, auxiliaryJet, auxiliarySlot, one_mul]

private theorem scaleRates_shiftJet_entry {a : Aux}
    (ha : ∀ l, ContDiff ℝ 1 (auxiliarySlot a l))
    (D : DensityRates) (r : ℝ) (i : RateIndex) (x : Space3) :
    (scaleRates r (D.shiftBy (ratesOfJet (auxiliaryJetAt a (r • x))) 1)).entry i =
      (scaleRates r D).entry i + ∑ l : AuxiliarySlot × Axis,
        partialD (auxiliarySlot (dilatedAux a r) l.1) l.2 x * rateGradientEntry l i := by
  have hD (j : AuxiliarySlot) (k : Axis) :
      partialD (auxiliarySlot (dilatedAux a r) j) k x =
        r * partialD (auxiliarySlot a j) k (r • x) := by
    rw [show auxiliarySlot (dilatedAux a r) j = fun p => auxiliarySlot a j (r • p) from
      funext (auxiliarySlot_dilatedAux a r j)]
    exact congrFun (partialD_spatialDilate (r := r) (ha j) k) x
  simp only [entry_scaleRates, DensityRates.entry_shiftBy, one_mul, jetRateEntry_expand, hD,
    mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  change r * (partialD (auxiliarySlot a l.1) l.2 (r • x) * rateGradientEntry l i) =
    r * partialD (auxiliarySlot a l.1) l.2 (r • x) * rateGradientEntry l i
  ring

/-- The dilated restart load has the same quadratic gradient and small
highest-order terms as the original entrance. The background envelope
controls both old data and the same data plus the freely prescribed addition. -/
theorem exists_reopenedOffer_dilatedLoad_bound (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
      (_hv : RestartInput S ξ v) (_hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
      (_hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
      (_hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
        (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
      (r : ℝ) (x : Space3),
      let b := dilatedAux (A θ) r
      let Z₀ := fun p => densityValuePerturbation (offerDensityValues (Z θ) (t,r • p))
      let D₀ := fun p => scaleRates r (offerDensityRates c (Z θ) (t,r • p))
      let Zb := fun p => densityValuePerturbation
        ((offerDensityValues (Z θ) (t,r • p)).shiftBy (restartFreeValueIncrement c v (r • p)) 1)
      let Db := fun p => scaleRates r
        ((offerDensityRates c (Z θ) (t,r • p)).shiftBy (restartFreeRateIncrement c v (r • p)) 1)
      ∀ {V G H F : ℝ}, 0 ≤ V → 0 ≤ G → 0 ≤ H → 0 ≤ F → V + F < δ →
      (∀ j, ‖auxiliarySlot b j x‖ ≤ V) →
      (∀ j k, ‖partialD (auxiliarySlot b j) k x‖ ≤ G) →
      (∀ j k l, ‖partialD (partialD (auxiliarySlot b j) l) k x‖ ≤ H) →
      (∀ z ∈ ({Z₀,Zb} : Set (Space3 → ValueCoordinates)),
        DifferentiableAt ℝ z x ∧ ‖z x‖ ≤ F ∧ ∀ k : Axis, ‖fderiv ℝ z x (axis k)‖ ≤ F) →
      (∀ d ∈ ({D₀,Db} : Set (Space3 → DensityRates)), ∀ i,
        DifferentiableAt ℝ (fun p => (d p).entry i) x ∧ ‖(d x).entry i‖ ≤ F ∧
          ∀ k, ‖partialD (fun p => (d p).entry i) k x‖ ≤ F) →
      ∀ j, ‖divergence (fun i p => physicalVacuumFlux c b p i j) x‖ ≤
        C * ((G + F) ^ 2 + (V + F) * (H + F)) := by
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := exists_newtonLoad_size_le c
  let M : ℝ := ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let L := 1 + ‖slotValueMap‖ + M
  have hL : 1 ≤ L := by dsimp [L]; linarith [norm_nonneg slotValueMap]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hCost (A F m : ℝ) (hA : 0 ≤ A) (hF : 0 ≤ F) (hm : m ≤ L) :
      F + m * A ≤ L * (A + F) := by
    rw [mul_add, add_comm (L * A)]
    exact add_le_add (le_mul_of_one_le_left hF hL) (mul_le_mul_of_nonneg_right hm hA)
  have hLval : ‖slotValueMap‖ ≤ L := by dsimp [L]; linarith
  have hLrate : M ≤ L := by dsimp [L]; linarith [norm_nonneg slotValueMap]
  refine ⟨δ/L, 1 + (4 * K) * L ^ 2, div_pos hδ hLpos, by positivity, ?_⟩
  intro S ξ t v Z A hv hAux hWeak θ hOld r x b Z₀ D₀ Zb Db V G H F
    hV hG hH hF hδsmall hValue hGrad hHess hZbackground hDbackground j
  obtain ⟨hZ₀,hZF₀,hZdF₀⟩ := hZbackground Z₀ (by simp)
  obtain ⟨hZb,hZF,hZdF⟩ := hZbackground Zb (by simp)
  have hD₀ (i : RateIndex) := hDbackground D₀ (by simp) i
  have hDb (i : RateIndex) := hDbackground Db (by simp) i
  let a := A θ
  let Z₁ := fun p => densityValuePerturbation (reopenedOfferValues c v (Z θ) t a (r • p))
  let D₁ := fun p => scaleRates r (reopenedOfferRates c v (Z θ) t a (r • p))
  have ha (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot a l) :=
    (hAux θ l).of_le (by decide)
  have hb (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b l) := by
    rw [show auxiliarySlot b l = fun z => auxiliarySlot a l (r • z) from
      funext (auxiliarySlot_dilatedAux (a) r l)]
    exact (ha l).comp (show ContDiff ℝ 2 (fun z : Space3 => r • z) from contDiff_id.const_smul r)
  let w : Space3 → AuxiliarySlot → ℝ := fun p l => auxiliarySlot b l p
  have hw : DifferentiableAt ℝ w x :=
    differentiableAt_pi.mpr (fun l => (hb l).differentiable (by decide) x)
  have hwD (k : Axis) :
      fderiv ℝ w x (axis k) = fun l => partialD (auxiliarySlot b l) k x := by
    funext l
    rw [fderiv_pi (fun l => (hb l).differentiable (by decide) x),
      ContinuousLinearMap.pi_apply]
    rfl
  have hZeq : Z₁ = fun p => Zb p + slotValueMap (w p) :=
    funext fun p => densityValuePerturbation_shiftJet _ a (r • p)
  have hZdiff : DifferentiableAt ℝ Z₁ x := by
    rw [hZeq]
    exact hZb.add (slotValueMap.differentiableAt.comp x hw)
  have hVZ : ‖Z₁ x‖ ≤ L * (V + F) := by
    rw [hZeq]
    refine (norm_add_le _ _).trans ((add_le_add hZF
      (slotValueMap_norm_le_of_bounds V hV _ hValue)).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLval
  change DifferentiableAt ℝ Zb x at hZb
  have hZW : DifferentiableAt ℝ (fun p => slotValueMap (w p)) x :=
    slotValueMap.differentiableAt.comp x hw
  have hGZ (k : Axis) : ‖fderiv ℝ Z₁ x (axis k)‖ ≤ L * (G + F) := by
    rw [hZeq, fderiv_fun_add hZb hZW, add_apply,
      show fderiv ℝ (fun p => slotValueMap (w p)) x = _ from
        fderiv_comp x slotValueMap.differentiableAt hw,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hwD]
    refine (norm_add_le _ _).trans ((add_le_add (hZdF k)
      (slotValueMap_norm_le_of_bounds G hG _ (fun l => hGrad l k))).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLval
  have hRates (i : RateIndex) : (fun p => (D₁ p).entry i) = fun p =>
      (Db p).entry i +
        ∑ l : AuxiliarySlot × Axis, partialD (auxiliarySlot b l.1) l.2 p * rateGradientEntry l i :=
    funext fun p => scaleRates_shiftJet_entry (fun l => (ha l).of_le (by decide)) _ r i p
  have hTerm (i : RateIndex) (l : AuxiliarySlot × Axis) :
      DifferentiableAt ℝ (fun p => partialD (auxiliarySlot b l.1) l.2 p * rateGradientEntry l i) x :=
    ((partialD_smooth (m := 1) (hb l.1) l.2).differentiable one_ne_zero x).mul_const _
  have hDdiff (i : RateIndex) : DifferentiableAt ℝ (fun p => (D₁ p).entry i) x := by
    rw [hRates i]
    exact ((hDb i).1).add (DifferentiableAt.fun_sum fun l _ => hTerm i l)
  have hB (i : RateIndex) : ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ ≤ M :=
    Finset.single_le_sum (f := fun i => ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖)
      (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hSum (i : RateIndex) (f : AuxiliarySlot × Axis → ℝ) (A : ℝ) (hA : 0 ≤ A)
      (hf : ∀ l, ‖f l‖ ≤ A) :
      ‖∑ l, f l * rateGradientEntry l i‖ ≤ M * A := by
    calc
      _ ≤ ∑ l, ‖f l * rateGradientEntry l i‖ := norm_sum_le _ _
      _ ≤ ∑ l, A * ‖rateGradientEntry l i‖ :=
        Finset.sum_le_sum fun l _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf l) (norm_nonneg _)
      _ = (∑ l, ‖rateGradientEntry l i‖) * A := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M * A := mul_le_mul_of_nonneg_right (hB i) hA
  have hDR (i : RateIndex) : ‖(D₁ x).entry i‖ ≤ L * (G + F) := by
    rw [congrFun (hRates i) x]
    refine (norm_add_le _ _).trans ((add_le_add ((hDb i).2.1)
      (hSum i _ G hG (fun l => hGrad l.1 l.2))).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLrate
  have hDRd (k : Axis) (i : RateIndex) :
      ‖partialD (fun p => (D₁ p).entry i) k x‖ ≤ L * (H + F) := by
    rw [hRates i, partialD_add_at ((hDb i).1) (DifferentiableAt.fun_sum fun l _ => hTerm i l),
      partialD_sum _ (fun l _ => hTerm i l)]
    have he (l : AuxiliarySlot × Axis) : partialD
        (fun p => partialD (auxiliarySlot b l.1) l.2 p * rateGradientEntry l i) k x =
        partialD (partialD (auxiliarySlot b l.1) l.2) k x * rateGradientEntry l i := by
      have h := (partialD_smooth (m := 1) (hb l.1) l.2).differentiable one_ne_zero x
      rw [partialD, fderiv_mul_const h, smul_apply, smul_eq_mul, mul_comm]
      rfl
    simp_rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ((hDb i).2.2 k)
      (hSum i _ H hH (fun l => hHess l.1 k l.2))).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLrate
  have hZsmall : ‖Z₁ x‖ < δ := hVZ.trans_lt ((mul_comm L _).trans_lt ((lt_div_iff₀ hLpos).mp hδsmall))
  have hFsmall : F < δ :=
    calc
      F ≤ L * (V + F) := (le_add_of_nonneg_left hV).trans
        (le_mul_of_one_le_left (add_nonneg hV hF) hL)
      _ < δ := (mul_comm L _).trans_lt ((lt_div_iff₀ hLpos).mp hδsmall)
  have hNewLoad := hLoad Z₁ D₁ j x (U := L * (G + F)) (G := L * (G + F))
    (W := L * (H + F)) (by positivity) (by positivity) (by positivity)
    hZsmall hZdiff hDdiff hDR hDRd hGZ
  have hOldLoad := hLoad Z₀ D₀ j x hF hF hF (hZF₀.trans_lt hFsmall) hZ₀
    (fun i => (hD₀ i).1) (fun i => (hD₀ i).2.1) (fun k i => (hD₀ i).2.2 k) hZdF₀
  simp only [Z₁, Z₀, perturbValues_densityValuePerturbation] at hNewLoad hOldLoad
  rw [reopenedOffer_dilatedNewtonEquation hv hAux hWeak θ hOld r j x]
  refine (norm_sub_le _ _).trans ((add_le_add hNewLoad hOldLoad).trans ?_)
  have hQuad : 0 ≤ (G + F) ^ 2 + (V + F) * (H + F) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hVZ (show 0 ≤ L * (H + F) by positivity)) hK
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZF₀ hF) hK
  have h₄ : K * (F * F) ≤ K * ((V + F) * (H + F)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hF
      (by positivity)) hK
  have h₅ : K * (F * F) ≤ K * ((G + F) ^ 2) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hF
      (by positivity)) hK
  have h₆ : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hh := mul_le_mul_of_nonneg_right h₆ (mul_nonneg hK hQuad)
  nlinarith only [h₁, h₂, h₄, h₅, hh, hQuad,
    mul_nonneg hK (mul_nonneg (sub_nonneg.mpr h₆) (sq_nonneg (G + F))),
    mul_nonneg hK (mul_nonneg (sq_nonneg L) (mul_nonneg (add_nonneg hV hF) (add_nonneg hH hF)))]

end QG.Scalar.Geometry.AuxiliaryPrice
