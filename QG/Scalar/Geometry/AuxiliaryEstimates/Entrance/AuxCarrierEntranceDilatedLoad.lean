import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation

/-! Splitting the dilated physical load into differentiated auxiliary values
and the rapidly decaying free profiles. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_spatialDilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private entry_scaleRates from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
open private partialD_add_at from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
open private jetRateEntry_expand from QG.Scalar.Geometry.Dirichlet.RateContraction

private def slotValueMap : (AuxiliarySlot → ℝ) →L[ℝ] ValueCoordinates :=
  let s (j : AuxiliarySlot) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : AuxiliarySlot => ℝ) j
  let metric := ContinuousLinearMap.pi fun i : Axis =>
    ContinuousLinearMap.pi fun j : Axis => kr i j • s (false,none)
  metric.prod ((s (true,none)).prod (ContinuousLinearMap.pi fun i : Axis => s (true,some i)))

private theorem densityValuePerturbation_split (c : Constants) (y : Amp) (a : Aux) (x : Space3) :
    densityValuePerturbation (baseDensityValues c y a x) =
      densityValuePerturbation (baseDensityValues c y 0 x) +
        slotValueMap (fun j => auxiliarySlot a j x) := by
  unfold densityValuePerturbation
  have h (b : Aux) :
      (baseDensityValues c y b x).metric =
        Matrix.of (fun i j => (1 + b.1.1 x) * kr i j + c.kappa * position y (tt i j) x) := by
    change (Energy.data y).metric c (Energy.potentials b) x = _
    rw [Energy.metric_data]
    rfl
  ext i j
  · simp only [h, Matrix.of_apply, Prod.fst_add, Pi.add_apply, slotValueMap,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, auxiliarySlot]
    have hzero : (0 : Aux).1.1 x = 0 := rfl
    rw [hzero]
    ring
  · exact (zero_add _).symm
  · exact (zero_add _).symm

private theorem dilatedRates_entry (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    {a : Aux} (ha : ∀ j, ContDiff ℝ 1 (auxiliarySlot a j))
    (r : ℝ) (i : RateIndex) (x : Space3) :
    (scaleRates r (baseDensityRates c y a (r • x))).entry i =
      (scaleRates r (baseDensityRates c y 0 (r • x))).entry i +
      ∑ l : AuxiliarySlot × Axis,
        partialD (auxiliarySlot (dilatedAux a r) l.1) l.2 x * rateGradientEntry l i := by
  have hD (j : AuxiliarySlot) (k : Axis) :
      partialD (auxiliarySlot (dilatedAux a r) j) k x =
        r * partialD (auxiliarySlot a j) k (r • x) := by
    rw [show auxiliarySlot (dilatedAux a r) j = fun p => auxiliarySlot a j (r • p) from
      funext (auxiliarySlot_dilatedAux a r j)]
    exact congrFun (partialD_spatialDilate (r := r) (ha j) k) x
  rw [baseDensityRates_add_aux hy
    (fun f hf => by obtain ⟨j,rfl⟩ := mem_auxFields_iff.mp hf; exact ha j)]
  simp only [entry_scaleRates, DensityRates.entry_shiftBy, one_mul, jetRateEntry_expand, hD,
    mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  change r * (partialD (auxiliarySlot a l.1) l.2 (r • x) * rateGradientEntry l i) =
    r * partialD (auxiliarySlot a l.1) l.2 (r • x) * rateGradientEntry l i
  ring

private theorem slotValueMap_norm_le_of_bounds (K : ℝ) (hK : 0 ≤ K)
    (b : AuxiliarySlot → ℝ) (hb : ∀ j, ‖b j‖ ≤ K) : ‖slotValueMap b‖ ≤ ‖slotValueMap‖ * K :=
  (slotValueMap.le_opNorm b).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hK).mpr hb) (norm_nonneg _))

/-- For each fixed set of coefficients, the same near-flat equation admits
a pointwise bound by the auxiliary value, gradient and Hessian envelopes
and the corresponding free envelopes. The scales and phase enter only
through the pointwise sizes of those envelopes. -/
theorem CarrierEntranceSlice.dilatedLoad_bound
    (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
      (E : CarrierEntranceSlice c Q u a) (_hu : CarrierInput S Q B u) (t r : ℝ) (x : Space3),
      let b := dilatedAux (a t) r
      let Z₀ := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • p))
      let D₀ := fun p => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • p))
      ∀ {V G H F : ℝ}, 0 ≤ V → 0 ≤ G → 0 ≤ H → 0 ≤ F →
      V + F < δ → DifferentiableAt ℝ Z₀ x →
      (∀ i, DifferentiableAt ℝ (fun p => (D₀ p).entry i) x) →
      (∀ j, ‖auxiliarySlot b j x‖ ≤ V) →
      (∀ j k, ‖partialD (auxiliarySlot b j) k x‖ ≤ G) →
      (∀ j k l, ‖partialD (partialD (auxiliarySlot b j) l) k x‖ ≤ H) →
      ‖Z₀ x‖ ≤ F → (∀ k : Axis, ‖fderiv ℝ Z₀ x (axis k)‖ ≤ F) →
      (∀ i, ‖(D₀ x).entry i‖ ≤ F) →
      (∀ i k, ‖partialD (fun p => (D₀ p).entry i) k x‖ ≤ F) →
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
  refine ⟨δ/L, 1 + (2 * K) * L ^ 2, div_pos hδ hLpos, by positivity, ?_⟩
  intro S Q B u a E hu t r x
  dsimp only
  let b := dilatedAux (a t) r
  let Z₀ := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • p))
  let D₀ := fun p => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • p))
  let Z := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • p))
  let D := fun p => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • p))
  intro V G H F hV hG hH hF hδsmall hZ₀ hD₀ hValue hGrad hHess hZF hZdF hDF hDdF j
  have ha (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (a t) l) :=
    ((E.slice t).regular _ (auxiliarySlot_mem _ l)).1.of_le (by decide)
  have hb (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b l) := by
    rw [show auxiliarySlot b l = fun z => auxiliarySlot (a t) l (r • z) from
      funext (auxiliarySlot_dilatedAux (a t) r l)]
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
  have hZeq : Z = fun p => Z₀ p + slotValueMap (w p) :=
    funext fun p => (densityValuePerturbation_split c (E.amplitude t) (a t) (r • p))
  have hZdiff : DifferentiableAt ℝ Z x := by
    rw [hZeq]
    exact hZ₀.add (slotValueMap.differentiableAt.comp x hw)
  have hVZ : ‖Z x‖ ≤ L * (V + F) := by
    rw [hZeq]
    refine (norm_add_le _ _).trans ((add_le_add hZF
      (slotValueMap_norm_le_of_bounds V hV _ hValue)).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLval
  change DifferentiableAt ℝ Z₀ x at hZ₀
  have hZW : DifferentiableAt ℝ (fun p => slotValueMap (w p)) x :=
    slotValueMap.differentiableAt.comp x hw
  have hGZ (k : Axis) : ‖fderiv ℝ Z x (axis k)‖ ≤ L * (G + F) := by
    rw [hZeq, fderiv_fun_add hZ₀ hZW, add_apply,
      show fderiv ℝ (fun p => slotValueMap (w p)) x = _ from
        fderiv_comp x slotValueMap.differentiableAt hw,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hwD]
    refine (norm_add_le _ _).trans ((add_le_add (hZdF k)
      (slotValueMap_norm_le_of_bounds G hG _ (fun l => hGrad l k))).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLval
  have hRates (i : RateIndex) : (fun p => (D p).entry i) = fun p =>
      (D₀ p).entry i +
        ∑ l : AuxiliarySlot × Axis, partialD (auxiliarySlot b l.1) l.2 p * rateGradientEntry l i :=
    funext (dilatedRates_entry c (E.slice t).smooth (fun l => (ha l).of_le (by decide)) r i)
  have hTerm (i : RateIndex) (l : AuxiliarySlot × Axis) :
      DifferentiableAt ℝ (fun p => partialD (auxiliarySlot b l.1) l.2 p * rateGradientEntry l i) x :=
    ((partialD_smooth (m := 1) (hb l.1) l.2).differentiable one_ne_zero x).mul_const _
  have hDdiff (i : RateIndex) : DifferentiableAt ℝ (fun p => (D p).entry i) x := by
    rw [hRates i]
    exact (hD₀ i).add (DifferentiableAt.fun_sum fun l _ => hTerm i l)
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
  have hDR (i : RateIndex) : ‖(D x).entry i‖ ≤ L * (G + F) := by
    rw [congrFun (hRates i) x]
    refine (norm_add_le _ _).trans ((add_le_add (hDF i)
      (hSum i _ G hG (fun l => hGrad l.1 l.2))).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLrate
  have hDRd (k : Axis) (i : RateIndex) :
      ‖partialD (fun p => (D p).entry i) k x‖ ≤ L * (H + F) := by
    rw [hRates i, partialD_add_at (hD₀ i) (DifferentiableAt.fun_sum fun l _ => hTerm i l),
      partialD_sum _ (fun l _ => hTerm i l)]
    have he (l : AuxiliarySlot × Axis) : partialD
        (fun p => partialD (auxiliarySlot b l.1) l.2 p * rateGradientEntry l i) k x =
        partialD (partialD (auxiliarySlot b l.1) l.2) k x * rateGradientEntry l i := by
      have h := (partialD_smooth (m := 1) (hb l.1) l.2).differentiable one_ne_zero x
      rw [partialD, fderiv_mul_const h, smul_apply, smul_eq_mul, mul_comm]
      rfl
    simp_rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (hDdF i k)
      (hSum i _ H hH (fun l => hHess l.1 k l.2))).trans ?_)
    exact hCost _ _ _ (by assumption) hF hLrate
  have hZsmall : ‖Z x‖ < δ := hVZ.trans_lt ((mul_comm L _).trans_lt ((lt_div_iff₀ hLpos).mp hδsmall))
  have hload := hLoad Z D j x (U := L * (G + F)) (G := L * (G + F)) (W := L * (H + F))
    (by positivity) (by positivity) (by positivity) hZsmall hZdiff hDdiff hDR hDRd hGZ
  change _ ≤ _ at hload
  rw [E.dilatedNewtonEquation hu t r j x]
  refine hload.trans ?_
  calc
    _ ≤ K * ((L * (G + F)) ^ 2 + (L * (G + F)) * (L * (G + F)) +
        (L * (V + F)) * (L * (H + F))) := by gcongr
    _ ≤ (1 + (2 * K) * L ^ 2) * ((G + F) ^ 2 + (V + F) * (H + F)) := by
      nlinarith [sq_nonneg (G + F), mul_nonneg (add_nonneg hV hF) (add_nonneg hH hF),
        mul_nonneg (mul_nonneg hK (sq_nonneg L)) (mul_nonneg (add_nonneg hV hF) (add_nonneg hH hF))]

end QG.Scalar.Geometry.AuxiliaryPrice
