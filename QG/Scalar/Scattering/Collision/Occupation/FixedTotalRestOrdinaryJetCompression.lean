import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWeightedLogJet
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCompression

/-! Riesz realization of the exact finite ordinary rest jets. -/

noncomputable section
open Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private fixedTotalRestOrdinaryLiftLogJet_eq_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetAllOrders
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

private theorem fixedTotalRestOrdinaryLiftLogJet_zero_eq_cut
    (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n : ℕ) (u v : RestSum) (x : ℝ)
    (hR : A.R (2+a+(2+b)) ≤ Real.exp (-2)) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalRestOrdinaryLiftLogJet A c S a b n 0 u v x =
      fixedTotalLifted (higherOrdinaryBlock A c S) P a b n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  let d := 2+a+(2+b)
  by_cases hd : 5 ≤ d ∧ d ∈ S
  · apply fixedTotalRestOrdinaryLiftLogJet_zero_eq A c S a b n u v x le_rfl
    obtain ⟨C,hC,hPoint⟩ := exists_ordinaryDerivative_compensated_bound A a b 0 hd.1
    let D := Real.exp (logMassOfLogCollision c x)
    have hD : 0 ≤ D := Real.exp_nonneg _
    let B := C * c.vertex^((d : ℝ)/2) * (c.vertex*D)^((d : ℝ)/2-9/4)
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (vertex_pos c).le _))
      (Real.rpow_nonneg (mul_nonneg (vertex_pos c).le hD) _)
    refine fun i j => ⟨B,hB,fun p q hp hE => ?_⟩
    have hEq : energyNormalizedOrdinaryDerivative A c d 0 0 p q i j =
        energyNormalizedOrdinary A c p q i j := by
      simp [energyNormalizedOrdinaryDerivative,energyNormalizedOrdinary,ordinaryScaleDerivative,
        ordinaryScale,d]
    exact hEq ▸ hPoint A rfl hR c hD p q i j hp hE 0 (by norm_num)
  · have hd' : ¬ (5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S) := hd
    rw [fixedTotalRestOrdinaryLiftLogJet_eq_zero A c S a b n 0 u v x hd']
    simp [fixedTotalLifted,fixedTotalEntry,higherOrdinaryBlock,hd']

/-- The finite ordinary jet of order zero is exactly the physical Wick
compression evaluated on the vectors transported to the mass fibre. -/
theorem fixedTotalRestOrdinaryFiniteLogJet_zero_eq
    (A : CollisionData) (c : Constants) (S : Set ℕ) (N : ℕ)
    (u v : RestSum) (x : ℝ) (hR : ∀ d, A.R d ≤ Real.exp (-2)) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalRestOrdinaryFiniteLogJet A c S N 0 u v x =
      fixedTotalLiftElement (higherOrdinaryBlock A c S) P N
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  unfold fixedTotalRestOrdinaryFiniteLogJet fixedTotalLiftElement
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => fixedTotalRestOrdinaryLiftLogJet_zero_eq_cut A c S a b n u v x (hR _)

private theorem exists_ordinaryFiniteLogJet_inner_operator_aux
    (A : CollisionData) (c : Constants) (S : Set ℕ) (N : ℕ) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (h₀ : ∀ x : ℝ, ∃ T : RestSum →L[ℂ] RestSum,
      ∀ u v : RestSum, ⟪v,T u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A c S N 0 u v x)
    (order : ℕ) (x : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ u v : RestSum, ‖fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x‖ ≤
      B * ‖u‖ * ‖v‖) :
    ∃ T : RestSum →L[ℂ] RestSum, ‖T‖ ≤ B ∧
      ∀ u v : RestSum, ⟪v,T u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x := by
  let F (j : ℕ) (u v : RestSum) := fixedTotalRestOrdinaryFiniteLogJet A c S N j u v
  have hD (j : ℕ) (u v : RestSum) (y : ℝ) :
      HasDerivAt (F j u v) (F (j+1) u v y) y :=
    hasDerivAt_fixedTotalRestOrdinaryFiniteLogJet A c S N j u v y hR
  have hLinear (j : ℕ) :
      (∀ u v w : RestSum, ∀ y : ℝ, F j (u+v) w y = F j u w y + F j v w y) ∧
      (∀ u v w : RestSum, ∀ y : ℝ, F j u (v+w) y = F j u v y + F j u w y) ∧
      (∀ (z : ℂ) (u v : RestSum) (y : ℝ), F j (z • u) v y = z * F j u v y) ∧
      (∀ (z : ℂ) (u v : RestSum) (y : ℝ), F j u (z • v) y = conj z * F j u v y) := by
    induction j with
    | zero =>
      classical
      choose T hT using h₀
      refine ⟨?_,?_,?_,?_⟩
      · intro u v w y
        simp only [F,← hT, map_add,inner_add_right]
      · intro u v w y
        simp only [F,← hT,inner_add_left]
      · intro z u v y
        simp only [F,← hT,map_smul,inner_smul_right]
      · intro z u v y
        simp only [F,← hT,inner_smul_left]
    | succ j ih =>
      refine ⟨?_,?_,?_,?_⟩
      · intro u v w y
        exact (hD j (u+v) w y).unique (by
          rw [show F j (u+v) w = fun x => F j u w x + F j v w x from funext (ih.1 u v w)]
          exact (hD j u w y).add (hD j v w y))
      · intro u v w y
        exact (hD j u (v+w) y).unique (by
          rw [show F j u (v+w) = fun x => F j u v x + F j u w x from funext (ih.2.1 u v w)]
          exact (hD j u v y).add (hD j u w y))
      · intro z u v y
        exact (hD j (z • u) v y).unique (by
          rw [show F j (z • u) v = fun x => z * F j u v x from funext (ih.2.2.1 z u v)]
          exact (hD j u v y).const_mul z)
      · intro z u v y
        exact (hD j u (z • v) y).unique (by
          rw [show F j u (z • v) = fun x => conj z * F j u v x from funext (ih.2.2.2 z u v)]
          exact (hD j u v y).const_mul (conj z))
  let L : RestSum →ₛₗ[starRingEnd ℂ] RestSum →ₗ[ℂ] ℂ :=
    { toFun := fun u =>
        { toFun := fun v => conj (F order u v x)
          map_add' := fun v w => by rw [(hLinear order).2.1 u v w x,map_add]
          map_smul' := fun z v => by
            rw [(hLinear order).2.2.2 z u v x,map_mul,Complex.conj_conj]
            rfl }
      map_add' := fun u v => LinearMap.ext fun w => by
        change conj (F order (u+v) w x) = conj (F order u w x) + conj (F order v w x)
        rw [(hLinear order).1 u v w x,map_add]
      map_smul' := fun z u => LinearMap.ext fun v => by
        change conj (F order (z • u) v x) = conj z * conj (F order u v x)
        rw [(hLinear order).2.2.1 z u v x,map_mul] }
  let G := L.mkContinuous₂ B fun u v => by
    change ‖conj (F order u v x)‖ ≤ _
    rw [Complex.norm_conj]
    exact hBound u v
  let T := InnerProductSpace.continuousLinearMapOfBilin G
  have hInner (u v : RestSum) : ⟪v,T u⟫_ℂ = F order u v x := by
    rw [← inner_conj_symm,InnerProductSpace.continuousLinearMapOfBilin_apply]
    exact Complex.conj_conj _
  refine ⟨T,ContinuousLinearMap.opNorm_le_bound _ hB (fun u => ?_),hInner⟩
  have h := hBound u (T u)
  change ‖F order u (T u) x‖ ≤ _ at h
  rw [← hInner,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h
  by_cases hu : ‖T u‖ = 0
  · rw [hu]
    exact mul_nonneg hB (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))

/-- Every bounded finite ordinary log-jet form has its exact Riesz
operator. The degree and energy estimate can be supplied at the
pairing, with no additional operator premise for positive orders. -/
theorem exists_fixedTotalRestOrdinaryFiniteLogJet_operator
    (A : CollisionData) (c : Constants) (S : Set ℕ) (N : ℕ) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (hI : ∀ x : ℝ,
      let P : Four := (Real.exp (logMassOfLogCollision c x),0)
      let hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
      FixedTotalCompressionIntegrable (higherOrdinaryBlock A c S) P hP N)
    (hPhysicalBound : ∀ x : ℝ,
      let P : Four := (Real.exp (logMassOfLogCollision c x),0)
      let hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
      ∃ D : ℝ, 0 ≤ D ∧ FixedTotalCompressionBound (higherOrdinaryBlock A c S) P hP N D)
    (order : ℕ) (x : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ u v : RestSum, ‖fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x‖ ≤
      B * ‖u‖ * ‖v‖) :
    ∃ T : RestSum →L[ℂ] RestSum, ‖T‖ ≤ B ∧
      ∀ u v : RestSum, ⟪v,T u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x := by
  apply exists_ordinaryFiniteLogJet_inner_operator_aux A c S N hR _ order x hB hBound
  intro y
  let P : Four := (Real.exp (logMassOfLogCollision c y),0)
  have hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c y)
  let e := fixedTotalOccupationSumUnitary P hP
  let M := higherOrdinaryBlock A c S
  obtain ⟨D,hD,hBound₀⟩ := hPhysicalBound y
  let T₀ := fixedTotalOccupationCompression M (symmetric_higherOrdinaryBlock A c S) N (hI y) hD hBound₀
  refine ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T₀.comp e.toContinuousLinearEquiv.toContinuousLinearMap),fun u v => ?_⟩
  change ⟪v,e.symm (T₀ (e u))⟫_ℂ = _
  rw [← e.inner_map_map v _,e.apply_symm_apply]
  exact (fixedTotalOccupationCompression_inner M (symmetric_higherOrdinaryBlock A c S)
    N (hI y) hD hBound₀ (e u) (e v)).trans (fixedTotalRestOrdinaryFiniteLogJet_zero_eq A c S N u v y hR).symm

private theorem fixedTotalRestOrdinaryFiniteLogJet_at_weightZero
    (A : CollisionData) (c : Constants) (S : Set ℕ) (N order : ℕ) (u v : RestSum) (x : ℝ) :
    fixedTotalRestOrdinaryFiniteLogJet A c S N order
      (fixedTotalWeightDecode 0 le_rfl u) (fixedTotalWeightCut 0 le_rfl N v) x =
    fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x := by
  unfold fixedTotalRestOrdinaryFiniteLogJet
  refine Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b hb => ?_)))
  have hbn : b+n ≤ N := by
    have hn' := Finset.mem_range.mp hn
    have hb' := Finset.mem_range.mp hb
    omega
  simp only [fixedTotalRestOrdinaryLiftLogJet,fixedTotalWeightDecode_apply,fixedTotalWeightCut_apply,
    neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_smul,ite_eq_left hbn]

/-- One ceiling sequence realizes every finite ordinary rest jet as a
bounded operator and bounds every same-weight conjugated cutoff. The
operator graph is fixed by the physical Wick pairings. -/
theorem exists_fixedTotalRestOrdinary_weightedJet_operators (A : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ order : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
      ∀ (c : Constants) (S : Set ℕ) (x : ℝ) (N : ℕ), ∃ T : RestSum →L[ℂ] RestSum,
        (∀ u v : RestSum, ⟪v,T u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A' c S N order u v x) ∧
        ∀ (β : ℝ) (hβ : 0 ≤ β) (M : ℕ),
          ‖(fixedTotalWeightCut β hβ M).comp (T.comp (fixedTotalWeightDecode β hβ))‖ ≤
            ∑' d, (if order ≤ d then 1 else C) *
              ordinaryDegreeBudget (c.vertex * Real.exp (logMassOfLogCollision c x)) β S d := by
  obtain ⟨Q,hQa,hQp,hQc,hOrd⟩ := exists_fixedTotalHigherOrdinary_bounded cap hcap
  obtain ⟨R,hRa,hRp,hRc,hJet⟩ :=
    exists_fixedTotalRestOrdinary_weightedFiniteLogJet_allOrders A Q hQp
  refine ⟨R,hRa,hRp,fun d => (hRc d).1.trans (hQc d),?_⟩
  intro order
  obtain ⟨C,hC,hBound⟩ := hJet order
  refine ⟨C,hC,?_⟩
  intro A' hχ hA' c S x N
  let U := c.vertex * Real.exp (logMassOfLogCollision c x)
  let price (β : ℝ) := ∑' d, (if order ≤ d then 1 else C) * ordinaryDegreeBudget U β S d
  have hprice (β : ℝ) : 0 ≤ price β := by
    refine tsum_nonneg fun d => mul_nonneg ?_ (ordinaryDegreeBudget_nonneg
      (mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)) β S d)
    split <;> linarith
  have hPhysical (y : ℝ) :
      let P : Four := (Real.exp (logMassOfLogCollision c y),0)
      let hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c y)
      FixedTotalCompressionIntegrable (higherOrdinaryBlock A' c S) P hP N ∧
        ∃ D : ℝ, 0 ≤ D ∧ FixedTotalCompressionBound (higherOrdinaryBlock A' c S) P hP N D := by
    intro P hP
    have hE : 0 ≤ P.1 := Real.exp_nonneg _
    obtain ⟨hI,hSum,_,_,_,_⟩ := hOrd A' (fun d => (hA' d).trans (hRc d).1) c hE hP le_rfl S
    refine ⟨hI N, (∑' d, ordinaryDegreeBudget (c.vertex*P.1) 0 S d),
      tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hE) 0 S),?_⟩
    intro u v
    unfold fixedTotalLiftElement
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _))).trans (hSum N u v)
  obtain ⟨T,_,hT⟩ :=
    exists_fixedTotalRestOrdinaryFiniteLogJet_operator A' c S N
      (fun d => (hA' d).trans (hRc d).2) (fun y => (hPhysical y).1) (fun y => (hPhysical y).2)
      order x (hprice 0) (fun u v => by
        simpa only [fixedTotalRestOrdinaryFiniteLogJet_at_weightZero] using
          hBound A' hχ hA' c S x 0 le_rfl N N u v)
  refine ⟨T,hT,fun β hβ M => ?_⟩
  let V := (fixedTotalWeightCut β hβ M).comp (T.comp (fixedTotalWeightDecode β hβ))
  apply ContinuousLinearMap.opNorm_le_bound _ (hprice β)
  intro u
  have h := hBound A' hχ hA' c S x β hβ N M u (V u)
  rw [← hT] at h
  have he : ⟪fixedTotalWeightCut β hβ M (V u),T (fixedTotalWeightDecode β hβ u)⟫_ℂ =
      ⟪V u,V u⟫_ℂ := (inner_fixedTotalWeightCut_swap β hβ M _ _).symm
  rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h
  change ‖V u‖^2 ≤ price β * ‖u‖ * ‖V u‖ at h
  by_cases hu : ‖V u‖ = 0
  · change ‖V u‖ ≤ price β * ‖u‖
    rw [hu]
    exact mul_nonneg (hprice β) (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))

end QG.Scalar.Scattering
