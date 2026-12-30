import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAlternatives

/-! The bounded level-price reading on the canonical balance atoms. -/

noncomputable section

open Set
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Evaporation

namespace BalanceRanges

open QG.ScalarModel.BH.IdleLaw (projectBetween)

variable {H : Hilbert} {ι : Type} (A : BalanceRanges H ι)

private theorem atomFamily :
    OrthogonalFamily ℂ (fun q => A.atomSpace q) (fun q => (A.atomSpace q).subtypeₗᵢ) :=
  OrthogonalFamily.of_pairwise A.atomApart

private def atomRow (v : H.E) (q : ι × ℕ) : A.atomSpace q :=
  ⟨A.atom q.1 q.2 v, (A.atomSpace q).starProjection_apply_mem v⟩

private def atomCoefficients (v : H.E) : lp (fun q => A.atomSpace q) 2 :=
  ⟨A.atomRow v, memℓp_gen (by
    simpa using (A.atomFamily.summable_iff_norm_sq_summable (A.atomRow v)).mp (A.after_sum v).summable)⟩

private theorem atomCoefficients_norm (v : H.E) :
    ‖A.atomCoefficients v‖ = ‖A.after v‖ := by
  have hs : HasSum (fun q : ι × ℕ => A.atom q.1 q.2 v)
      (A.atomFamily.linearIsometry (A.atomCoefficients v)) :=
    A.atomFamily.hasSum_linearIsometry (A.atomCoefficients v)
  rw [← A.atomFamily.linearIsometry.norm_map, hs.unique (A.after_sum v)]

variable (price : ι × ℕ → ℝ) {cap : ℝ} (hcap : 0 ≤ cap)
  (hprice : ∀ q, price q ∈ Icc 0 cap)

private def pricedCoefficients (v : H.E) : lp (fun q => A.atomSpace q) 2 :=
  ⟨fun q => (price q : ℂ) • A.atomRow v q, by
    apply (show Memℓp (fun q => cap * ‖A.atomCoefficients v q‖) 2 from
      (lp.memℓp (A.atomCoefficients v)).norm.const_smul cap).mono
    intro q
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hprice q).1]
    exact mul_le_mul_of_nonneg_right (hprice q).2 (norm_nonneg _)⟩

include hcap in
private theorem pricedCoefficients_norm (v : H.E) :
    ‖A.pricedCoefficients price hprice v‖ ≤ cap * ‖v‖ := by
  calc
    _ ≤ ‖(cap : ℂ) • A.atomCoefficients v‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro q
      rw [lp.coeFn_smul, Pi.smul_apply]
      change ‖(price q : ℂ) • A.atomRow v q‖ ≤ ‖(cap : ℂ) • A.atomRow v q‖
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcap,
        Real.norm_of_nonneg (hprice q).1]
      exact mul_le_mul_of_nonneg_right (hprice q).2 (norm_nonneg _)
    _ = cap * ‖A.after v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcap, A.atomCoefficients_norm]
    _ ≤ cap * ‖v‖ := by
      have hp : IsStarProjection A.after := ⟨A.after_project.2, A.after_project.1⟩
      exact mul_le_mul_of_nonneg_left (A.after.le_of_opNorm_le hp.norm_le v |>.trans_eq (one_mul _)) hcap

private theorem pricedSum (v : H.E) :
    HasSum (fun q : ι × ℕ => (price q : ℂ) • A.atom q.1 q.2 v)
      (A.atomFamily.linearIsometry (A.pricedCoefficients price hprice v)) :=
  A.atomFamily.hasSum_linearIsometry (A.pricedCoefficients price hprice v)

private def priceLinear : H.E →ₗ[ℂ] H.E where
  toFun v := ∑' q : ι × ℕ, (price q : ℂ) • A.atom q.1 q.2 v
  map_add' v w := by
    simp only [map_add, smul_add]
    exact ((A.pricedSum price hprice v).summable.tsum_add (A.pricedSum price hprice w).summable)
  map_smul' a v := by
    simp only [map_smul, RingHom.id_apply, smul_comm (↑(price _) : ℂ) a]
    exact (A.pricedSum price hprice v).summable.tsum_const_smul a

include hcap in
private theorem priceLinear_bound (v : H.E) :
    ‖A.priceLinear price hprice v‖ ≤ cap * ‖v‖ := by
  change ‖∑' q : ι × ℕ, (price q : ℂ) • A.atom q.1 q.2 v‖ ≤ cap * ‖v‖
  rw [(A.pricedSum price hprice v).tsum_eq, LinearIsometry.norm_map]
  exact A.pricedCoefficients_norm price hcap hprice v

/-- The bounded strong sum of the supplied atom projections with prices in `[0, cap]`. -/
def priceOperator : Op H :=
  (A.priceLinear price hprice).mkContinuous cap (A.priceLinear_bound price hcap hprice)

theorem priceOperator_sum (v : H.E) :
    HasSum (fun q : ι × ℕ => (price q : ℂ) • A.atom q.1 q.2 v)
      (A.priceOperator price hcap hprice v) := (A.pricedSum price hprice v).summable.hasSum

private theorem atom_square_apply (q : ι × ℕ) (v : H.E) :
    A.atom q.1 q.2 (A.atom q.1 q.2 v) = A.atom q.1 q.2 v :=
  DFunLike.congr_fun (A.atom_project q.1 q.2).2 v

private theorem atom_off_apply {j q : ι × ℕ} (h : j ≠ q) (v : H.E) :
    A.atom j.1 j.2 (A.atom q.1 q.2 v) = 0 :=
  DFunLike.congr_fun (A.distinct h) v

private theorem atom_after (q : ι × ℕ) (v : H.E) :
    A.atom q.1 q.2 (A.after v) = A.atom q.1 q.2 v := by
  apply HasSum.unique ((A.after_sum v).mapL (A.atom q.1 q.2))
  rw [← A.atom_square_apply q v]
  apply hasSum_single q
  intro j hj
  exact A.atom_off_apply (Ne.symm hj) v

private theorem priceOperator_positive :
    (A.priceOperator price hcap hprice).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro v
  have hinner (q : ι × ℕ) :
      ⟪v, (price q : ℂ) • A.atom q.1 q.2 v⟫_ℂ =
        ((price q * ‖A.atom q.1 q.2 v‖^2 : ℝ) : ℂ) := by
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.atom_project q.1 q.2).1
    have ht : ⟪A.atom q.1 q.2 v, A.atom q.1 q.2 v⟫_ℂ =
        ⟪v, A.atom q.1 q.2 (A.atom q.1 q.2 v)⟫_ℂ := hs v (A.atom q.1 q.2 v)
    rw [A.atom_square_apply q v] at ht
    rw [inner_smul_right, ← ht, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  have hs := ((A.priceOperator_sum price hcap hprice v).mapL (innerSL ℂ v)).congr_fun
    (fun q => (hinner q).symm)
  have hr : HasSum (fun q : ι × ℕ => price q * ‖A.atom q.1 q.2 v‖^2)
      (⟪v, A.priceOperator price hcap hprice v⟫_ℂ).re := by
    simpa only [innerSL_apply_apply, Complex.ofReal_re] using Complex.hasSum_re hs
  have hc : ((⟪v, A.priceOperator price hcap hprice v⟫_ℂ).re : ℂ) =
      ⟪v, A.priceOperator price hcap hprice v⟫_ℂ :=
    (Complex.hasSum_ofReal.mpr hr).unique hs
  have hnonneg : 0 ≤ (⟪v, A.priceOperator price hcap hprice v⟫_ℂ).re :=
    hr.tsum_eq ▸ tsum_nonneg (fun q => mul_nonneg (hprice q).1 (sq_nonneg _))
  have hleft : ⟪A.priceOperator price hcap hprice v, v⟫_ℂ =
      ((⟪v, A.priceOperator price hcap hprice v⟫_ℂ).re : ℂ) := by
    calc
      _ = conj ⟪v, A.priceOperator price hcap hprice v⟫_ℂ := (inner_conj_symm _ _).symm
      _ = _ := (congrArg conj hc.symm).trans (Complex.conj_ofReal _)
  rw [hleft]
  change (((((⟪v, A.priceOperator price hcap hprice v⟫_ℂ).re : ℂ).re) : ℂ) =
    ((⟪v, A.priceOperator price hcap hprice v⟫_ℂ).re : ℂ)) ∧
    0 ≤ ((⟪v, A.priceOperator price hcap hprice v⟫_ℂ).re : ℂ).re
  rw [Complex.ofReal_re]
  exact ⟨rfl, hnonneg⟩

/-- The level price is positive, supported on the after projection, and has norm at most the cap. -/
theorem priceOperator_read :
    projectBetween (A.priceOperator price hcap hprice) A.after cap := by
  have hpos := A.priceOperator_positive price hcap hprice
  refine ⟨hpos.isSelfAdjoint, ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos, ?_,
    LinearMap.mkContinuous_norm_le _ hcap _⟩
  apply ContinuousLinearMap.ext
  intro v
  exact ((A.priceOperator_sum price hcap hprice (A.after v)).congr_fun
    (fun q => congrArg ((price q : ℂ) • ·) (A.atom_after q v).symm)).unique
    (A.priceOperator_sum price hcap hprice v)

/-- Exact price on each atom, including the zero-range case. -/
theorem priceOperator_atom (q : ι × ℕ) :
    A.priceOperator price hcap hprice * A.atom q.1 q.2 = price q • A.atom q.1 q.2 := by
  apply ContinuousLinearMap.ext
  intro v
  change A.priceOperator price hcap hprice (A.atom q.1 q.2 v) =
    price q • A.atom q.1 q.2 v
  have hsingle : HasSum (fun j : ι × ℕ => (price j : ℂ) • A.atom j.1 j.2 (A.atom q.1 q.2 v))
      ((price q : ℂ) • A.atom q.1 q.2 (A.atom q.1 q.2 v)) := by
    apply hasSum_single q
    intro j hj
    rw [A.atom_off_apply hj v, smul_zero]
  calc
    _ = (price q : ℂ) • A.atom q.1 q.2 (A.atom q.1 q.2 v) :=
      (A.priceOperator_sum price hcap hprice (A.atom q.1 q.2 v)).unique hsingle
    _ = (price q : ℂ) • A.atom q.1 q.2 v := by rw [A.atom_square_apply q v]
    _ = _ := (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

/-- Every operator commuting with the individual atoms commutes with the full price sum. -/
theorem priceOperator_commutes (U : Op H) (hU : ∀ l m, Commute (A.atom l m) U) :
    Commute (A.priceOperator price hcap hprice) U := by
  apply ContinuousLinearMap.ext
  intro v
  change A.priceOperator price hcap hprice (U v) = U (A.priceOperator price hcap hprice v)
  have hs := (A.priceOperator_sum price hcap hprice v).mapL U
  apply (A.priceOperator_sum price hcap hprice (U v)).unique
  refine hs.congr_fun fun q => ?_
  have he := DFunLike.congr_fun (hU q.1 q.2).eq v
  change A.atom q.1 q.2 (U v) = U (A.atom q.1 q.2 v) at he
  rw [map_smul, he]

end BalanceRanges

section PhysicalPrice

open QG.Canonical.BH.IdleLaw (Table Live bodyPrice priceWindow)
open QG.ScalarModel.BH.IdleLaw (projectBetween)

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {F : Barrier}
  {f : Factors x} {B : QG.Canonical.BH.System w f J F} {H : Hilbert}
  (T : Table B) {R : ℝ} (hR : 0 ≤ R) (A : BalanceRanges H (Live B))

private def windowPrice (R : ℝ) (q : Live B × ℕ) : ℝ :=
  if priceWindow R q.1 (T.atKey q.1) q.2 then bodyPrice (T.atKey q.1) q.2 else 0

include hR in
private theorem windowPrice_bounds (q : Live B × ℕ) :
    windowPrice T R q ∈ Icc 0 (R^5) := by
  by_cases h : priceWindow R q.1 (T.atKey q.1) q.2
  · simpa only [windowPrice, ite_eq_left h] using h.2.2
  · simp only [windowPrice, ite_eq_right h, mem_Icc, le_refl, true_and]
    exact pow_nonneg hR _

/-- The installed level reading at the literal body price on each accepted atom. -/
def balanceLevelPrice : Op H :=
  A.priceOperator (windowPrice T R) (pow_nonneg hR _) (windowPrice_bounds T hR)

theorem balanceLevelPrice_read :
    projectBetween (balanceLevelPrice T hR A) A.after (R^5) :=
  A.priceOperator_read _ _ _

theorem balanceLevelPrice_atom (s : Live B) (m : ℕ) (h : priceWindow R s (T.atKey s) m) :
    balanceLevelPrice T hR A * A.atom s m = bodyPrice (T.atKey s) m • A.atom s m := by
  simpa only [balanceLevelPrice, windowPrice, ite_eq_left h] using
    A.priceOperator_atom (windowPrice T R) (pow_nonneg hR _) (windowPrice_bounds T hR) (s,m)

theorem balanceLevelPrice_commutes (U : Op H) (hU : ∀ s m, Commute (A.atom s m) U) :
    Commute (balanceLevelPrice T hR A) U :=
  A.priceOperator_commutes _ _ _ U hU

/-- Vanishing rejected atoms permits the unmasked sum with the literal prices. -/
theorem balanceLevelPrice_sum
    (rejected : ∀ s m, ¬priceWindow R s (T.atKey s) m → A.atom s m = 0) (v : H.E) :
    HasSum (fun q : Live B × ℕ => (bodyPrice (T.atKey q.1) q.2 : ℂ) • A.atom q.1 q.2 v)
      (balanceLevelPrice T hR A v) := by
  refine (A.priceOperator_sum (windowPrice T R) (pow_nonneg hR _) (windowPrice_bounds T hR) v).congr_fun
    fun q => ?_
  by_cases hq : priceWindow R q.1 (T.atKey q.1) q.2
  · simp only [windowPrice, ite_eq_left hq]
  · simp only [rejected q.1 q.2 hq, zero_apply, smul_zero]

end PhysicalPrice


end QG.Scalar.Evaporation
