import QG.Scalar.Fields.Returns.Laws.ChargeGraph

/-! Joint-charge estimates on the half-order energy graph. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {h j : ℝ} (F : Fock H h)

private def normalizedChargeTest (j : ℝ) (f : Four → ℂ) : Four → ℂ :=
  cone.indicator (fun p => f p / powerSymbol j p.1)

private theorem chargeBase_pos {p : Four} (hp : p ∈ cone) : 0 < 1 + p.1 :=
  zero_lt_one.trans_le (le_add_of_nonneg_right ((norm_nonneg p.2).trans hp))

private theorem normalizedChargeTest_le {f : Four → ℂ} (hf : BorelWeight j f) (p : Four) :
    ‖normalizedChargeTest j f p‖ ≤ 1 := by
  by_cases hp : p ∈ cone
  · have hpow := Real.rpow_pos_of_pos (chargeBase_pos hp) j
    rw [normalizedChargeTest, Set.indicator_of_mem hp, norm_div, powerSymbol,
      Complex.norm_real, Real.norm_of_nonneg hpow.le, div_le_one hpow]
    exact hf.2 p hp
  · simp [normalizedChargeTest, hp]

private theorem normalizedChargeTest_bb {f : Four → ℂ} (hf : BorelWeight j f) :
    IsBoundedBorel (normalizedChargeTest j f) :=
  ⟨(hf.1.div ((powerMeas j).comp measurable_fst)).indicator measurableCone,
    1, normalizedChargeTest_le hf⟩

private theorem normalizedChargeTest_smul {f : Four → ℂ} {p : Four} (hp : p ∈ cone) :
    ‖(powerSymbol (j / 2) ∘ Prod.fst) p‖ ^ 2 • normalizedChargeTest j f p = f p := by
  have hb := chargeBase_pos hp
  have hpow := Real.rpow_pos_of_pos hb j
  have hs : ‖(powerSymbol (j / 2) ∘ Prod.fst) p‖ ^ 2 = (1 + p.1) ^ j := by
    rw [Function.comp_apply, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hb.le _), pow_two, ← Real.rpow_add hb]
    rw [show j / 2 + j / 2 = j by ring]
  rw [hs, Complex.real_smul, normalizedChargeTest, Set.indicator_of_mem hp, powerSymbol, mul_comm,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpow.ne')]

private theorem chargeForm_test (hh : 0 < h) {v w : H.E}
    (hw : Graph (F.energy.power (j / 2)) v w) {f : Four → ℂ} (hf : BorelWeight j f) :
    Integrable f (F.charge.law v) ∧
      (∫ p, f p ∂F.charge.law v) = ⟪w, F.charge.bounded (normalizedChargeTest j f) w⟫_ℂ := by
  let A := F.charge
  let g : Four → ℂ := powerSymbol (j / 2) ∘ Prod.fst
  let b := normalizedChargeTest j f
  let := A.finite v
  let := A.finite w
  have hg : Measurable g := (powerMeas (j / 2)).comp measurable_fst
  have hgraph : Graph (A.mult g) v w := (charge_power F (j / 2) v w).mp hw
  have hl := graphLaw hg hgraph
  have hm := (multMem A hg v).mp hgraph.choose
  have hc : ∀ᵐ p ∂A.law v, p ∈ cone := by
    rw [ae_iff]
    exact (lawZero _ measurableCone.compl v).mpr (by rw [charge_future F hh.le, zero_apply])
  have he : (fun p => ‖g p‖ ^ 2 • b p) =ᵐ[A.law v] f :=
    hc.mono fun _ hp => normalizedChargeTest_smul hp
  have hbb : IsBoundedBorel b := normalizedChargeTest_bb hf
  have hi : Integrable b (A.law w) := (bbLp _ hbb).integrable (by norm_num)
  rw [hl, weight] at hi
  refine ⟨(integrable_congr he).mp ?_, ?_⟩
  · have hmeas : AEMeasurable (fun p => ENNReal.ofReal (‖g p‖ ^ 2)) (A.law v) :=
      (hg.norm.pow_const 2).ennreal_ofReal.aemeasurable
    have hfin := ae_of_all (A.law v) (fun p => ENNReal.ofReal_lt_top (r := ‖g p‖ ^ 2))
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      (integrable_withDensity_iff_integrable_smul₀' hmeas hfin).mp hi
  · rw [boundedDiag A hbb, hl, weightIntegral hm]
    exact integral_congr_ae he.symm

/-- The half-order energy graph controls the difference of joint-charge
integrals for any Borel test whose growth has order (j). -/
theorem charge_difference_half (hh : 0 < h) {v q u z : H.E}
    (hq : Graph (F.energy.power (j / 2)) q z)
    (hu : Graph (F.energy.power (j / 2)) (v - q) u)
    {f : Four → ℂ} (hf : BorelWeight j f) :
    Integrable f (F.charge.law v) ∧ Integrable f (F.charge.law q) ∧
    ‖(∫ p, f p ∂F.charge.law v) - ∫ p, f p ∂F.charge.law q‖ ≤
      (‖u‖ + 2 * ‖z‖) * ‖u‖ := by
  have hv := graphMem.mpr ((F.energy.power (j / 2)).graph.add_mem (graphMem.mp hu) (graphMem.mp hq))
  change Graph (F.energy.power (j / 2)) (v - q + q) (u + z) at hv
  rw [sub_add_cancel] at hv
  obtain ⟨hvi, hve⟩ := chargeForm_test F hh hv hf
  obtain ⟨hqi, hqe⟩ := chargeForm_test F hh hq hf
  let T := F.charge.bounded (normalizedChargeTest j f)
  have ht : ‖T‖ ≤ 1 := boundedNorm _ (normalizedChargeTest_bb hf) zero_le_one
    (normalizedChargeTest_le hf)
  have hmap (a : H.E) : ‖T a‖ ≤ ‖a‖ := calc
    ‖T a‖ ≤ ‖T‖ * ‖a‖ := T.le_opNorm a
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ = ‖a‖ := one_mul _
  have hinner (a b : H.E) : ‖⟪a, T b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hmap b) (norm_nonneg _))
  refine ⟨hvi, hqi, ?_⟩
  rw [hve, hqe]
  change ‖⟪u + z, T (u + z)⟫_ℂ - ⟪z, T z⟫_ℂ‖ ≤ _
  rw [show ⟪u + z, T (u + z)⟫_ℂ - ⟪z, T z⟫_ℂ =
      ⟪u + z, T u⟫_ℂ + ⟪u, T z⟫_ℂ by
        simp only [map_add, inner_add_right, inner_add_left]
        abel]
  calc
    _ ≤ ‖⟪u + z, T u⟫_ℂ‖ + ‖⟪u, T z⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (‖u‖ + ‖z‖) * ‖u‖ + ‖u‖ * ‖z‖ := add_le_add
      ((hinner _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))) (hinner _ _)
    _ = _ := by ring

end QG.Scalar.Fields
