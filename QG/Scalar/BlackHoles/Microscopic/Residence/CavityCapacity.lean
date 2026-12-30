import QG.Scalar.BlackHoles.Microscopic.Residence.ResidentAllocation
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGaussian

/-! At every receiving level the geometric normalization and Gaussian
integral bound the full residual count by the dimension of that level. -/

noncomputable section

open MeasureTheory Set Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s}

/-- All legal oscillator words before choosing their residual indices. -/
abbrev CavityWords (I : Finset Bin) (l : ℕ) :=
  {ν : IdleLaw.Word // part ν I ∧ index ν ≤ l}

private def occupationBox {I : Finset Bin} {l : ℕ} (hI : ∀ i ∈ I, 0 < i.2) :
    CavityWords I l ↪ (I → Fin (l + 1)) where
  toFun ν i := ⟨ν.val i, Nat.lt_succ_of_le (calc
    ν.val i ≤ i.val.2 * ν.val i := by
      have hi : 1 ≤ i.val.2 := hI i i.property
      simpa only [one_mul] using Nat.mul_le_mul_right (ν.val i) hi
    _ ≤ index ν.val := index_coordinate_le _ _
    _ ≤ l := ν.property.2)⟩
  inj' := by
    intro ν α he
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ I
    · exact congrArg (fun a => (a ⟨i, hi⟩).val) he
    · have hν : i ∉ ν.val.support := fun h => hi (ν.property.1 h)
      have hα : i ∉ α.val.support := fun h => hi (α.property.1 h)
      rw [Finsupp.notMem_support_iff.mp hν, Finsupp.notMem_support_iff.mp hα]

private theorem cavityWords_finite {I : Finset Bin} {l : ℕ} (hI : ∀ i ∈ I, 0 < i.2) :
    Finite (CavityWords I l) := Finite.of_injective _ (occupationBox hI).injective

private def residentEquiv (I : Finset Bin) (l : ℕ) :
    ResidentAddress d I l ≃ ((ν : CavityWords I l) × Fin (residual d I (l - index ν.val))) where
  toFun p := ⟨⟨p.val.1, p.property.1, p.property.2.1⟩, ⟨p.val.2, p.property.2.2⟩⟩
  invFun p := ⟨(p.1.val, p.2.val), p.1.property.1, p.1.property.2, p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem geom_weight_sum_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    (∑ n : Fin K, (1 - q) * q ^ n.val) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => (1 - q) * q ^ n)]
  have hs := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
  have hb := hs.summable.sum_le_tsum (Finset.range K) (fun n _ =>
    mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 _))
  simpa only [hs.tsum_eq, mul_inv_cancel₀ (sub_ne_zero.mpr hq1.ne')] using hb

private theorem box_weight_sum_le_one {I : Finset Bin} {l : ℕ} (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1) :
    (∑ a : I → Fin (l + 1), ∏ i : I, (1 - q i) * (q i) ^ (a i).val) ≤ 1 := by
  rw [← Fintype.prod_sum (fun i (n : Fin (l + 1)) => (1 - q i) * (q i) ^ n.val)]
  exact Finset.prod_le_one₀
    (fun i _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (sub_nonneg.mpr (hq1 i).le) (pow_nonneg (hq0 i) _))
    (fun i _ => geom_weight_sum_le_one (hq0 i) (hq1 i) _)

private theorem cavityGaussian_debit (rate : ℝ) {I : Finset Bin} {l : ℕ}
    (ν : CavityWords I l) (u : ℝ) :
    cavityGaussian rate (IdleLaw.mass s (l - index ν.val)) u * cavityFactor s I u =
      cavityGaussian rate (IdleLaw.mass s l) u *
        ∏ i ∈ I, (1 - Real.exp (-u * IdleLaw.mass s i.2)) * (Real.exp (-u * IdleLaw.mass s i.2)) ^ (ν.val i) := by
  have hmass : IdleLaw.mass s (l - index ν.val) = IdleLaw.mass s l - IdleLaw.mass s (index ν.val) := by
    simp only [IdleLaw.mass, Nat.cast_sub ν.property.2, sub_mul]
  have hindex : index ν.val = ∑ i ∈ I, i.2 * ν.val i := by
    unfold index Finsupp.sum
    exact Finset.sum_subset ν.property.1 (fun i _ hi => by
      simp only [Finsupp.notMem_support_iff.mp hi, mul_zero])
  have hexp : Real.exp (-u * IdleLaw.mass s (index ν.val)) =
      ∏ i ∈ I, (Real.exp (-u * IdleLaw.mass s i.2)) ^ (ν.val i) := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum, hindex]
    congr 1
    simp only [IdleLaw.mass, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.prod_mul_distrib, ← hexp, ← cavityFactor, hmass]
  unfold cavityGaussian
  rw [show u * (IdleLaw.mass s l - IdleLaw.mass s (index ν.val)) - u ^ 2 / (4 * rate) =
    (u * IdleLaw.mass s l - u ^ 2 / (4 * rate)) + (-u * IdleLaw.mass s (index ν.val)) by ring, Real.exp_add]
  ring

private theorem cavity_sum_integrand {I : Finset Bin} {l : ℕ}
    [Fintype (CavityWords I l)] (hI : ∀ i ∈ I, 0 < i.2) (hs : 0 < spacing s)
    {u : ℝ} (hu : 0 < u) :
    (∑ ν : CavityWords I l,
      cavityGaussian d.rate (IdleLaw.mass s (l - index ν.val)) u * cavityFactor s I u) ≤
        cavityGaussian d.rate (IdleLaw.mass s l) u := by
  let q (i : I) := Real.exp (-u * IdleLaw.mass s i.val.2)
  have hq0 (i : I) : 0 ≤ q i := Real.exp_nonneg _
  have hq1 (i : I) : q i < 1 := by
    apply Real.exp_lt_one_iff.mpr
    rw [neg_mul]
    exact neg_lt_zero.mpr (mul_pos hu (mul_pos (Nat.cast_pos.mpr (hI i i.property)) hs))
  have hG : 0 ≤ cavityGaussian d.rate (IdleLaw.mass s l) u := by unfold cavityGaussian; positivity
  simp_rw [cavityGaussian_debit, ← Finset.prod_coe_sort I, ← Finset.mul_sum]
  refine mul_le_of_le_one_right hG ?_
  let V (a : I → Fin (l + 1)) := ∏ i : I, (1 - q i) * q i ^ (a i).val
  change (∑ ν : CavityWords I l, V (occupationBox hI ν)) ≤ 1
  refine le_trans ?_ (box_weight_sum_le_one (l := l) q hq0 hq1)
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun a _ _ => Finset.prod_nonneg (fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hq1 i).le) (pow_nonneg (hq0 i) _)))

/-- The entire resident basis fits at each ordinary level. The same proof
applies to every list of finitely many positive bins, including low bands. -/
theorem residentAddress_card_le_dimension {I : Finset Bin} (l : ℕ)
    (hI : ∀ i ∈ I, 0 < i.2) (hs : 0 < spacing s) :
    Nat.card (ResidentAddress d I l) ≤ dimension d l := by
  let := residentAddress_finite (d := d) I l hI
  let := cavityWords_finite (l := l) hI
  let := Fintype.ofFinite (CavityWords I l)
  have hcard : Nat.card (ResidentAddress d I l) =
      ∑ ν : CavityWords I l, residual d I (l - index ν.val) := by
    rw [Nat.card_congr (residentEquiv I l), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  rw [hcard]
  apply Nat.le_floor
  simp only [Nat.cast_sum]
  let W (ν : CavityWords I l) (u : ℝ) :=
    cavityGaussian d.rate (IdleLaw.mass s (l - index ν.val)) u * cavityFactor s I u
  have hwn (ν : CavityWords I l) : 0 ≤ ∫ u in Ioi 0, W ν u := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (by unfold cavityGaussian; positivity) (cavityFactor_nonneg hs.le I hu.le)
  have hwint (ν : CavityWords I l) : IntegrableOn (W ν) (Ioi 0) :=
    cavityResidual_integrable d hs.le I _
  have hrate := d.allowed.2.2.2.2.1.1
  calc
    (∑ ν : CavityWords I l, (residual d I (l - index ν.val) : ℝ)) ≤
        ∑ ν : CavityWords I l, ∫ u in Ioi 0, W ν u :=
      Finset.sum_le_sum fun ν _ => by rw [residual_eq_floor]; exact Nat.floor_le (hwn ν)
    _ = ∫ u in Ioi 0, ∑ ν : CavityWords I l, W ν u := by
      rw [integral_finsetSum _ (fun ν _ => hwint ν)]
    _ ≤ ∫ u in Ioi 0, cavityGaussian d.rate (IdleLaw.mass s l) u := by
      apply integral_mono_ae (integrable_finsetSum _ (fun ν _ => hwint ν))
        (cavityGaussian_integrable hrate _).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact cavity_sum_integrand (d := d) hI hs hu
    _ ≤ ∫ u, cavityGaussian d.rate (IdleLaw.mass s l) u :=
      setIntegral_le_integral (cavityGaussian_integrable hrate _)
        (Eventually.of_forall fun _ => by unfold cavityGaussian; positivity)
    _ = _ := cavityGaussian_integral hrate _

/-- The complete canonical allocation, prior to any mixer selection. -/
def stationaryAllocation (hM : 0 < s.2.1) (hL : 0 < length₂ s) : Allocation d :=
  allocationOfFit (stationaryList d) (stationaryList_spec d hM hL)
    (fun m l => residentAddress_card_le_dimension l
      (fun i hi => ((stationaryList_spec d hM hL m i).mp hi).1)
      (div_pos (by positivity) (mul_pos hM hL)))

end QG.Scalar.Microscopic
