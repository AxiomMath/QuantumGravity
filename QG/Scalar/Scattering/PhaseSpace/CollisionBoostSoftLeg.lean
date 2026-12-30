import QG.Scalar.Scattering.PhaseSpace.CollisionBoostScreen
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

/-! Gauge change of one soft tensor, with the energy denominator from the
original prescription. A collinear null leg is a multiple of the marked
leg, so the same linear correction applies at totalized division by zero. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix
namespace QG.Scalar.Scattering
open ScalarModel Boson
open QG.Scalar.Fields (transverse inner_transverse project_rank_one)
open private boosted_basisMode boostWeight from QG.Scalar.Scattering.PhaseSpace.CollisionBoostScreen
open private slotValue slotContract slotValue_gauge slotValue_lorentz slotValue_tt from
  QG.Scalar.Scattering.PhaseSpace.CollisionBoostEvaluation
open private nullRepresentative_inner nullRepresentative_lift from QG.Boson.Boost.Screen

private theorem slotValue_soft {k : Space3} (hk : k ≠ 0) (a b : Axis) (p : Four) :
    ((Tsoft p (unitDirection k) a b / ‖k‖ : ℝ) : ℂ) =
      slotValue (basisMode k (tt a b)).1 p p / (↑(-minkowski (nullVec k) p) : ℂ) := by
  have hn := norm_ne_zero_iff.mpr hk
  have hproj : Project (unitDirection k) = Project k := by
    ext i j
    simp only [Project, Matrix.of_apply, unitDirection, PiLp.smul_apply,
      smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
    field_simp [hn]
  have hTT (T : Mat3) : TTproject (unitDirection k) T = TTproject k T := by
    simp only [TTproject, hproj]
  have hgap : -minkowski (nullVec k) p = (p.1 - ⟪p.2, unitDirection k⟫_ℝ) * ‖k‖ := by
    rw [minkowski, nullVec, unitDirection, real_inner_smul_right, real_inner_comm p.2]
    field_simp [hn]
    ring
  have hi : ⟪transverse k p.2, p.2⟫_ℝ = ‖transverse k p.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_comm p.2 (transverse k p.2)]
    conv_rhs => lhs; rw [transverse]
    rw [inner_sub_left, real_inner_smul_left, inner_transverse _ _ hk, mul_zero, sub_zero]
  rw [Tsoft, Matrix.smul_apply, smul_eq_mul, hTT, project_rank_one k p.2 hk,
    hgap, slotValue_tt, hi, ← Complex.ofReal_div]
  congr 1
  rw [div_mul_eq_div_div]
  ring

private theorem slotContract_smul (g : Index → ℂ) (p : Four) (r : ℝ) :
    slotContract g (r • p) = r * slotContract g p := by
  have he (i : Index) : at4 (r • p) i = r * at4 p i := by
    refine Fin.cases ?_ (fun a => ?_) i <;> rfl
  simp only [slotContract, he, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

private theorem slotContract_add (g : Index → ℂ) (p q : Four) :
    slotContract g (p + q) = slotContract g p + slotContract g q := by
  have he (i : Index) : at4 (p + q) i = at4 p i + at4 q i := by
    refine Fin.cases ?_ (fun a => ?_) i <;> rfl
  simp only [slotContract, he, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

private theorem slotContract_collinear (L : Lorentz) {k : Space3} (hk : k ≠ 0)
    {g : Index → ℂ} (hg : slotContract g (nullVec (momentumMap L k)) = 0)
    {p : Four} (hp : minkowski p p = 0) (he : minkowski (nullVec k) p = 0) :
    slotContract g (L.L p) = 0 := by
  have hy := nullRepresentative_inner hk he he
  rw [real_inner_self_eq_norm_sq, hp, sq_eq_zero_iff, norm_eq_zero] at hy
  have hm := nullRepresentative_lift k p hk
  rw [hy, show ((0, 0) : Four) = 0 from rfl] at hm
  have h := sub_eq_zero.mp hm.symm
  rw [h, map_smul, momentum_null, slotContract_smul, hg, mul_zero]

private theorem slotValue_boost (L : Lorentz) (k : Space3) (a b : Axis) (g : Index → ℂ)
    (h : lorentzMode L (basisMode k (tt a b)) =
      (∑ c, (boostWeight L k (tt a b) c : ℂ) • basisMode (momentumMap L k) c) +
        (gaugeTensor (nullVec (momentumMap L k)) g, 0)) (p : Four) :
    slotValue (basisMode k (tt a b)).1 p p =
      (∑ i, ∑ j, (↑(screenMap L k a i * screenMap L k b j) : ℂ) *
        slotValue (basisMode (momentumMap L k) (tt i j)).1 (L.L p) (L.L p)) +
      2 * (minkowski (nullVec k) p : ℂ) * slotContract g (L.L p) := by
  rw [← slotValue_lorentz L, h, Prod.fst_add, Fintype.sum_sum_type]
  simp only [tt, boostWeight, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type, Prod.fst_sum, Prod.smul_fst]
  have ha (U V : CTensor) (q : Four) : slotValue (U + V) q q = slotValue U q q + slotValue V q q := by
    rw [slotValue, Matrix.vecMul_add, add_dotProduct]
    rfl
  rw [ha, slotValue_gauge, ← momentum_null, L.metric]
  simp only [slotValue, Matrix.vecMul_sum, Matrix.vecMul_smul, sum_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

/-- The change of a single soft leg is linear in that leg, including the
collinear case. Its linear functional depends only on the marked leg. -/
theorem exists_softLeg_boost_correction (L : Lorentz) {k : Space3} (hk : k ≠ 0) (a b : Axis) :
    ∃ D : Four → ℂ, (∀ p q, D (p + q) = D p + D q) ∧
      ∀ p : Four, minkowski p p = 0 →
        ((Tsoft p (unitDirection k) a b / ‖k‖ : ℝ) : ℂ) =
          (∑ i, ∑ j, (↑(screenMap L k a i * screenMap L k b j) : ℂ) *
            ↑(Tsoft (L.L p) (unitDirection (momentumMap L k)) i j / ‖momentumMap L k‖)) + D p := by
  obtain ⟨g,hg,h⟩ := boosted_basisMode L hk (tt a b)
  refine ⟨fun p => -2 * slotContract g (L.L p), fun p q => ?_, fun p hp => ?_⟩
  · simp only [map_add, slotContract_add, mul_add]
  simp_rw [slotValue_soft hk, slotValue_soft (momentum_ne_zero L hk), ← momentum_null L,
    L.metric, ← mul_div_assoc, ← Finset.sum_div]
  rw [slotValue_boost L k a b g h p]
  by_cases he : minkowski (nullVec k) p = 0
  · have hz := slotContract_collinear L hk (g := g) hg hp he
    simp [hz, he]
  have he' : (minkowski (nullVec k) p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  rw [Complex.ofReal_neg]
  field_simp [he']
  ring

end QG.Scalar.Scattering
