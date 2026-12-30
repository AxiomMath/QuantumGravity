import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordLoad
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondDecay

/-! Interior elliptic estimate on the commuted original Newton graph. -/

noncomputable section

open Set Metric MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Uniform local Lebesgue L⁴ Hessian bound for any ordered word on the
original entrance. The only source prices are the free rate word, the
commuted value source and products with a proper rate subword. -/
theorem CarrierEntranceSlice.exists_dilatedNewtonWord_hessian_L4 (c : Constants) :
    ∃ δ K C : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 < C ∧
      ∀ {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
      (E : CarrierEntranceSlice c Q u a) (_hu : CarrierInput S Q B u)
      (t r : ℝ) (_ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
      (w : List Axis) (z : Space3),
      let b := entranceSpatialAuxWord w (dilatedAux (a t) r)
      let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
      let D₀ := fun y => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • y))
      let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
      let V := fun j y => valueSource c (perturbValues (Z y)) (D y) (D y) j
      let U := closedBall z (1 / 4)
      ContDiff ℝ ∞ Z →
      (∀ i, ContDiff ℝ ∞ (fun y => (D₀ y).entry i)) →
      ∀ {F P W : Function3},
        (∀ x, 0 ≤ W x) → MemLp W 4 (volume.restrict U) →
        (∀ x ∈ U, ‖Z x‖ ≤ δ) →
        (∀ j x, x ∈ U → ‖auxiliarySlot b j x‖ ≤ δ) →
        (∀ x ∈ U, 0 ≤ F x ∧ 0 ≤ P x) →
        (∀ x ∈ U, ∀ k i, ‖spatialDifferentialWord (fun y => (D₀ y).entry i) (w ++ [k]) x‖ ≤ F x) →
        (∀ j x, x ∈ U → ∀ k i p, p ∈ productLists (w ++ [k]) → p.1 ≠ [] →
          ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) p.1 x *
            spatialDifferentialWord (fun y => (D y).entry i) p.2 x‖ ≤ P x) →
        (∀ j x, x ∈ U → ‖spatialDifferentialWord (V j) w x‖ +
          K * (F x + (2 : ℝ) ^ (w.length + 1) * P x) ≤ W x) →
        auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) b) ≤
          C * (auxiliaryBallValueL4 b z + lpNorm W 4 (volume.restrict U)) := by
  obtain ⟨δ₀,K₀,hδ₀,hK₀,hLoad⟩ := CarrierEntranceSlice.exists_dilatedNewtonWord_load_bound c
  obtain ⟨μ,C,hμ,hC,hEll⟩ := exists_entranceBall_hessian_L4_with_remainder c (zero_le_one : (0 : ℝ) ≤ 1)
  let N : ℝ := (Fintype.card Axis : ℝ) * (Fintype.card RateIndex : ℝ)
  let M : ℝ := ∑ p : (AuxiliarySlot × Axis) × RateIndex, ‖rateGradientEntry p.1 p.2‖
  let K := N * (K₀ + 1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ := min (δ₀ / 2) (min 1 (μ / (1 + N * K₀ * M)))
  have hden : 0 < 1 + N * K₀ * M := by positivity
  have hδ : 0 < δ :=
    lt_min (half_pos hδ₀) (lt_min zero_lt_one (div_pos hμ hden))
  have hδlt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδμ : δ * (1 + N * K₀ * M) ≤ μ :=
    (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hδle : δ ≤ μ := by
    nlinarith only [hδμ, mul_nonneg hδ.le (mul_nonneg (mul_nonneg hN hK₀) hM)]
  have hsmall : N * K₀ * δ * M ≤ μ := by nlinarith only [hδμ, hδ.le]
  refine ⟨δ,K,C,hδ,hK,hC,?_⟩
  intro S Q B u a E hu t r ha w z
  dsimp only
  intro hZ hD₀ F P W hW hWLp hZbound hbval hnonneg hFree hProper hResidual
  let b := entranceSpatialAuxWord w (dilatedAux (a t) r)
  let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
  let V := fun j y => valueSource c (perturbValues (Z y))
    (scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y)))
    (scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))) j
  let T (x : Space3) := ∑ l : (AuxiliarySlot × Axis) × Axis,
    ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖
  have hbs (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot b j) :=
    entranceSpatialAuxWord_smooth (fun l => by
      rw [funext (auxiliarySlot_dilatedAux _ _ _)]
      exact (ha l).comp (contDiff_id.const_smul r)) w j
  refine hEll hbs z hμ.le (le_refl _) hW hWLp (fun j x hx => (hbval j x hx).trans hδle)
    fun j x hx => ?_
  obtain ⟨hF,hP⟩ := hnonneg x hx
  have hT : 0 ≤ T x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hTop (k : Axis) (i : RateIndex) :
      ‖spatialDifferentialWord
        (fun y => (scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))).entry i)
        (w ++ [k]) x‖ ≤ F x + M * T x := by
    rw [E.dilatedRate_word_hessian t r ha w k i x (hD₀ i)]
    refine (norm_add_le _ _).trans (add_le_add (hFree x hx k i) ((norm_sum_le _ _).trans ?_))
    calc
      _ ≤ ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ * T x := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun p _ => norm_nonneg
            (partialD (partialD (auxiliarySlot b p.1.1) p.1.2) p.2 x))
            (Finset.mem_univ ((l.1,k),l.2))) (norm_nonneg _)
      _ ≤ M * T x := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ hT
        calc
          _ ≤ ∑ l : AuxiliarySlot × Axis, ∑ i : RateIndex, ‖rateGradientEntry l i‖ :=
            Finset.sum_le_sum fun l _ =>
              Finset.single_le_sum (fun i _ => norm_nonneg (rateGradientEntry l i)) (Finset.mem_univ i)
          _ = M := by simp only [M, Fintype.sum_prod_type]
  have hBound := hLoad E hu t r ha w j x hZ
    (fun i => (E.dilatedRate_word t r ha [] i x (hD₀ i)).1)
    ((hZbound x hx).trans_lt hδlt) hP hTop (hProper j x hx)
  refine hBound.trans ?_
  have hpval : 0 ≤ ‖Z x‖ := norm_nonneg _
  have hzle : ‖Z x‖ ≤ δ := hZbound x hx
  have hPow : 0 ≤ (2 : ℝ) ^ (w.length + 1) * P x := by positivity
  change ‖spatialDifferentialWord (V j) w x‖ +
    N * (K₀ * ‖Z x‖ * (F x + M * T x) + 2 ^ (w.length + 1) * P x) ≤ _
  calc
    _ ≤ ‖spatialDifferentialWord (V j) w x‖ +
        N * (K₀ * δ * (F x + M * T x) + 2 ^ (w.length + 1) * P x) := by gcongr
    _ = (‖spatialDifferentialWord (V j) w x‖ +
        N * (K₀ * δ * F x + 2 ^ (w.length + 1) * P x)) + (N * K₀ * δ * M) * T x := by ring
    _ ≤ W x + μ * T x := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right hsmall hT)
      refine le_trans ?_ (hResidual j x hx)
      change _ ≤ ‖spatialDifferentialWord (V j) w x‖ + K * (F x + 2 ^ (w.length + 1) * P x)
      have hKF : N * K₀ * δ ≤ K := by
        dsimp [K]
        nlinarith only [mul_nonneg hN (mul_nonneg hK₀ (sub_nonneg.mpr hδ₁)), hN]
      have hKP : N ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hN hK₀]
      calc
        _ = ‖spatialDifferentialWord (V j) w x‖ +
          (N * K₀ * δ * F x + N * (2 ^ (w.length + 1) * P x)) := by ring
        _ ≤ _ := by rw [mul_add]; gcongr
    _ ≤ _ := by
      have hs := sq_nonneg (∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot b l.1) l.2 x‖)
      change W x + μ * T x ≤ 1 * (_ + μ * T x + W x)
      linarith only [hs]

/-- The first commuted cutoff estimate controls third derivatives on the
whole rescaled outer ball. The cover uses cutoff centers at norm at
least one. -/
theorem CarrierEntranceSlice.sharp_local_third_L4_of_end
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) {T A : ℝ} (hA : 0 ≤ A)
    (hEnd : ∀ (x : Space3), T ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ A / ‖x‖ ∧
        ∀ k, ‖partialD (auxiliarySlot (a t) j) k x‖ ≤ A / ‖x‖ ^ 2) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → 5 / 4 ≤ ‖z‖ →
      ∀ k : Axis, auxiliaryLocalHessianL4 (spatialDAux (dilatedAux (a t) r) k) z ≤ C / r := by
  obtain ⟨R,A',hR,hA',hCut⟩ := E.sharp_commuted_annular_L4_of_value hu t ha hA hEnd
  obtain ⟨K,hK,hCover⟩ := exists_auxiliaryLocalHessianL4_le
  refine ⟨R,K*A',hR,by positivity,fun r z hr hz k => ?_⟩
  have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot (dilatedAux (a t) r) j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hb' (j : AuxiliarySlot) :
      ContDiff ℝ 2 (auxiliarySlot (spatialDAux (dilatedAux (a t) r) k) j) :=
    ((spatialDAux_smooth hb k) j).of_le (by simp)
  have hC (w : Space3) (hw : 1 ≤ ‖w‖) :
      auxiliaryHessianL4 (cutAux (entranceBallCutoff w 0) (spatialDAux (dilatedAux (a t) r) k)) ≤
        A' / r := by
    have hn : 0 ≤ auxiliaryValueL4
        (cutAux (entranceBallCutoff w 0) (spatialDAux (dilatedAux (a t) r) k)) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    exact (le_add_of_nonneg_left hn).trans (hCut r w hr hw k)
  exact (hCover hb' (η := 1) z (by linarith) hC).trans_eq (by ring)

open private partialD_spatialDilate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular

open private exists_cutoff_pointwise_of_L4 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay

private theorem entranceSpatialWord_dilate {f : Function3} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (w : List Axis) :
    spatialDifferentialWord (fun y => f (r • y)) w =
      r ^ w.length • (fun y => spatialDifferentialWord f w (r • y)) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    have hs : ContDiff ℝ 1 (spatialDifferentialWord f w) := by
      apply spatialDifferentialWord_contDiff w 1
      exact hf.of_le (by simp)
    change partialD (spatialDifferentialWord (fun y => f (r • y)) w) k =
      r ^ (w.length + 1) • (fun y => partialD (spatialDifferentialWord f w) k (r • y))
    rw [ih]
    have hscale (s : ℝ) (g : Function3) : partialD (s • g) k = s • partialD g k := by
      funext y
      simp only [partialD, fderiv_const_smul_field, smul_apply, Pi.smul_apply]
    rw [hscale, partialD_spatialDilate hs, smul_smul, pow_succ]

/-- From the inverse-distance cutoff value and Hessian L⁴ price of a
fixed rescaled word, recover the next pointwise derivative on the
original slice. The cutoff centers can lie on any fixed positive sphere. -/
theorem entranceSpatial_next_decay_of_annular {a : Aux}
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j)) (w : List Axis)
    {η R P : ℝ} (hη : 0 < η) (hR : 1 ≤ R) (hP : 0 ≤ P)
    (hCut : ∀ (r : ℝ) (z : Space3), R ≤ r → ‖z‖ = η →
      let b := cutAux (entranceBallCutoff z 0) (entranceSpatialAuxWord w (dilatedAux a r))
      auxiliaryValueL4 b + auxiliaryHessianL4 b ≤ P / r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space3, η * R ≤ ‖x‖ → ∀ j i,
      ‖spatialDifferentialWord (auxiliarySlot a j) (i :: w) x‖ ≤ C / ‖x‖ ^ (w.length + 2) := by
  obtain ⟨K,hK,hMorrey⟩ := exists_cutoff_pointwise_of_L4
  refine ⟨K * P * η ^ (w.length + 2), by positivity,?_⟩
  intro x hx j i
  let r := ‖x‖ / η
  let z := r⁻¹ • x
  have hrR : R ≤ r := (le_div_iff₀ hη).mpr (by rwa [mul_comm])
  have hr : 0 < r := zero_lt_one.trans_le (hR.trans hrR)
  have hnorm : ‖x‖ = η * r := by dsimp [r]; field_simp
  have hz : ‖z‖ = η := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      hnorm]
    field_simp
  have hxz : r • z = x := by dsimp [z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let b := entranceSpatialAuxWord w (dilatedAux a r)
  have hb (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b l) := by
    apply (entranceSpatialAuxWord_smooth (fun j => ?_) w l).of_le (by simp)
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have h := (hMorrey b z hb j).2 i
  have hprice := h.trans (mul_le_mul_of_nonneg_left (hCut r z hrR hz) hK.le)
  change ‖partialD (auxiliarySlot (entranceSpatialAuxWord w (dilatedAux a r)) j) i z‖ ≤ _ at hprice
  rw [auxiliarySlot_entranceSpatialAuxWord] at hprice
  change ‖spatialDifferentialWord (auxiliarySlot (dilatedAux a r) j) (i :: w) z‖ ≤ _ at hprice
  rw [funext (auxiliarySlot_dilatedAux a r j), entranceSpatialWord_dilate (ha j) r (i :: w)] at hprice
  simp only [Pi.smul_apply, smul_eq_mul, hxz, List.length_cons, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at hprice
  calc
    _ ≤ K * P / r ^ (w.length + 2) := by
      rw [le_div_iff₀ (pow_pos hr _)]
      calc
        _ = (r ^ (w.length + 1) * ‖spatialDifferentialWord (auxiliarySlot a j) (i :: w) x‖) * r := by
          rw [show w.length + 2 = w.length + 1 + 1 by omega, pow_succ]
          ring
        _ ≤ (K * (P / r)) * r := mul_le_mul_of_nonneg_right hprice hr.le
        _ = K * P := by field_simp
    _ = _ := by rw [hnorm, mul_pow]; field_simp

end QG.Scalar.Geometry.AuxiliaryPrice
