import QG.Scalar.Fields.SplitStress.LabSplitMixedWeight
import QG.Boson.Removal.GraphBounds

/-! Restore the single-leg weights and regularize the mixed kernel on the incoming graph.
-/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private J_meas J_pos raw_inverse_ae from QG.Boson.Removal.GraphBounds
open private J_join from QG.Boson.Removal.Ratio

set_option autoImplicit false

/-- Restore both active removal weights and the incoming momentum factor. -/
def labSplitMixedRestore (c : Constants) (b : ℝ)
    (A : Modes 1 × Modes 1 → ℂ) (p : Modes 1 × Modes 1) : ℂ :=
  A p * ((labSplitMixedLegWeight c.hbar b (p.1.1 0) : ℂ) *
    (labSplitMixedLegWeight c.hbar b (p.2.1 0) : ℂ)) * ((1 + ‖p.2.1 0‖ : ℝ) : ℂ)

/-- Apply the inverse squared energy of the full incoming sector, including the spectator. -/
def labSplitMixedRegular (c : Constants) (b : ℝ) (A : Modes 1 × Modes 1 → ℂ) : Removal.Kernel 1 1 :=
  fun _ p => labSplitMixedRestore c b A p.1 *
    ((J (leg c.hbar b) (join p.1.2 p.2) ^ 2 : ℝ) : ℂ)⁻¹

theorem labSplitMixedRestore_sub (c : Constants) (b : ℝ) (A B : Modes 1 × Modes 1 → ℂ) :
    labSplitMixedRestore c b (A - B) = labSplitMixedRestore c b A - labSplitMixedRestore c b B := by
  funext p
  simp only [labSplitMixedRestore, Pi.sub_apply, sub_mul]

theorem labSplitMixedRegular_sub (c : Constants) (b : ℝ) (A B : Modes 1 × Modes 1 → ℂ) :
    labSplitMixedRegular c b (A - B) = labSplitMixedRegular c b A - labSplitMixedRegular c b B := by
  funext n p
  simp only [labSplitMixedRegular, labSplitMixedRestore_sub, Pi.sub_apply, sub_mul]

theorem labSplitMixedRestore_measurable (c : Constants) (b : ℝ) {A : Modes 1 × Modes 1 → ℂ}
    (hA : Measurable A) : Measurable (labSplitMixedRestore c b A) := by
  have hm : Measurable (fun x : Modes 1 => x.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hW : Measurable (fun k : Space3 => (labSplitMixedLegWeight c.hbar b k : ℂ)) := by
    unfold labSplitMixedLegWeight
    fun_prop
  have hL : Measurable (fun k : Space3 => ((1 + ‖k‖ : ℝ) : ℂ)) := by fun_prop
  exact (hA.mul ((hW.comp (hm.comp measurable_fst)).mul (hW.comp (hm.comp measurable_snd)))).mul
    (hL.comp (hm.comp measurable_snd))

theorem labSplitMixedRegular_measurable (c : Constants) (b : ℝ) {A : Modes 1 × Modes 1 → ℂ}
    (hA : Measurable A) (n : ℕ) : Measurable (labSplitMixedRegular c b A n) := by
  have hω : Measurable (leg c.hbar b) := (measurable_const.mul measurable_norm).add measurable_const
  have hp : Measurable (fun p : (Modes 1 × Modes 1) × Modes n => (p.1.2, p.2)) :=
    (triple_snd_quasiMeasurePreserving (μ := dm 1) (ν := dm 1) (ρ := dm n)).measurable
  have hJoin : Measurable (Function.uncurry (@join 1 n)) := (join_preserving 1 n).measurable
  have hJ : Measurable (fun p : (Modes 1 × Modes 1) × Modes n => J (leg c.hbar b) (join p.1.2 p.2)) := by
    change Measurable ((J (leg c.hbar b) : Modes (1 + n) → ℝ) ∘
      Function.uncurry (@join 1 n) ∘ (fun p : (Modes 1 × Modes 1) × Modes n => (p.1.2, p.2)))
    exact (J_meas hω (1 + n)).comp (hJoin.comp hp)
  have hInv : Measurable (fun p : (Modes 1 × Modes 1) × Modes n =>
      ((J (leg c.hbar b) (join p.1.2 p.2) ^ 2 : ℝ) : ℂ)⁻¹) :=
    (hJ.pow_const (2 : ℕ)).complex_ofReal.inv
  change Measurable (fun p : (Modes 1 × Modes 1) × Modes n => labSplitMixedRestore c b A p.1 *
    ((J (leg c.hbar b) (join p.1.2 p.2) ^ 2 : ℝ) : ℂ)⁻¹)
  exact ((labSplitMixedRestore_measurable c b hA).comp measurable_fst).mul hInv

private theorem mixedRegular_ratio (c : Constants) {b : ℝ} (hb : 0 ≤ b) {n : ℕ}
    (a : Modes 1) (x : Modes n) :
    (1 + ‖a.1 0‖) / J (leg c.hbar b) (join a x) ^ 2 ≤ (1 + c.hbar⁻¹) / J (leg c.hbar b) x := by
  let T := J (leg c.hbar b) x
  let E := J (leg c.hbar b) (join a x)
  have hω (k : Space3) : 0 ≤ leg c.hbar b k :=
    add_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hb
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hω (x.1 i))
  have hEeq : E = T + leg c.hbar b (a.1 0) := by simp only [E, T, J_join, Fin.sum_univ_one]
  have hTE : T ≤ E := by rw [hEeq]; exact le_add_of_nonneg_right (hω _)
  have hE : 1 ≤ E := hT.trans hTE
  have hMom : ‖a.1 0‖ ≤ c.hbar⁻¹ * E := by
    apply (le_inv_mul_iff₀ c.quantum).2
    calc
      c.hbar * ‖a.1 0‖ ≤ leg c.hbar b (a.1 0) := le_add_of_nonneg_right hb
      _ ≤ E := by rw [hEeq]; exact le_add_of_nonneg_left (zero_le_one.trans hT)
  have hL : 1 + ‖a.1 0‖ ≤ (1 + c.hbar⁻¹) * E := by
    rw [add_mul, one_mul]
    exact add_le_add hE hMom
  change (1 + ‖a.1 0‖) / E ^ 2 ≤ (1 + c.hbar⁻¹) / T
  apply (div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le hE) _) (zero_lt_one.trans_le hT)).2
  calc
    _ ≤ ((1 + c.hbar⁻¹) * E) * E :=
      mul_le_mul hL hTE (zero_le_one.trans hT)
        (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr c.quantum.le)) (zero_le_one.trans hE))
    _ = _ := by rw [mul_assoc, ← pow_two]

/-- Two capped leg factors supply the removal weights uniformly in the spectator sector. -/
theorem labSplitMixedRegular_norm_le (c : Constants) {b : ℝ} (hb : 0 ≤ b)
    (A : Modes 1 × Modes 1 → ℂ) (n : ℕ) (p : (Modes 1 × Modes 1) × Modes n) :
    let ω := leg c.hbar b
    ‖labSplitMixedRegular c b A n p‖ ≤
      ((1 + c.hbar⁻¹) * ‖A p.1‖) * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
  let ω := leg c.hbar b
  let T := J ω p.2
  let E := J ω (join p.1.2 p.2)
  let L := labSplitMixedLegWeight c.hbar b (p.1.1.1 0)
  let R := labSplitMixedLegWeight c.hbar b (p.1.2.1 0)
  have hω (k : Space3) : 0 ≤ ω k :=
    add_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hb
  have hT : 0 < T := J_pos hω _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hW (a : Modes 1) :
      weight ω a p.2 = labSplitMixedLegWeight c.hbar b (a.1 0) / Real.sqrt T := by
    simp only [weight, pow_one, Fin.prod_univ_one, Real.sqrt_div (le_min zero_le_one (hω _))]
    rfl
  have hProd : weight ω p.1.1 p.2 * weight ω p.1.2 p.2 = L * R / T := by
    rw [hW, hW, div_mul_div_comm, ← pow_two, Real.sq_sqrt hT.le]
  dsimp only
  rw [mul_assoc _ (weight _ _ _), hProd]
  simp only [labSplitMixedRegular, labSplitMixedRestore, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖p.1.2.1 0‖),
    Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg hR]
  change ‖A p.1‖ * (L * R) * (1 + ‖p.1.2.1 0‖) * (E ^ 2)⁻¹ ≤
    ((1 + c.hbar⁻¹) * ‖A p.1‖) * (L * R / T)
  calc
    _ = (‖A p.1‖ * (L * R)) * ((1 + ‖p.1.2.1 0‖) / E ^ 2) := by rw [div_eq_mul_inv, mul_assoc]
    _ ≤ (‖A p.1‖ * (L * R)) * ((1 + c.hbar⁻¹) / T) :=
      mul_le_mul_of_nonneg_left (mixedRegular_ratio c hb p.1.2 p.2)
        (mul_nonneg (norm_nonneg _) (mul_nonneg hL hR))
    _ = _ := by ring

/-- The regularized removal form is the restored normal form on the inverse graph of order two. -/
theorem labSplitMixedRegular_form {H : Hilbert} (S : Sectors H) (c : Constants) (b : ℝ)
    (A : Modes 1 × Modes 1 → ℂ) {G : ℕ → Op H} (hw : InverseWaves S (leg c.hbar b) G)
    (v w : H.E) :
    Removal.form S (labSplitMixedRegular c b A) v w =
      normal S (labSplitMixedRestore c b A) v (G 2 w) := by
  rw [Removal.form, normal]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [(triple_snd_quasiMeasurePreserving (μ := dm 1) (ν := dm 1) (ρ := dm n)).ae
    (raw_inverse_ae hw 2 1 n w)] with p hp
  simp only [entry, labSplitMixedRegular, hp]
  ring

end QG.Scalar.Fields
