import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentBound
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadChargeDifferential

/-! Bounds for the algebra of fixed-scale tangent coefficients. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace BroadTangentBound

variable {R S : ValidAmp → Amp} {M K : ℝ}

private theorem normAmp_nonneg (f : Amp) : 0 ≤ normAmp f := Real.sqrt_nonneg _

theorem mono (h : BroadTangentBound R M) (hle : M ≤ K) : BroadTangentBound R K := by
  refine ⟨h.valid, fun x => (h.radial x).trans
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _)), fun x hx => ?_⟩
  exact (h.smooth x hx).trans (mul_le_mul_of_nonneg_right hle
    (add_nonneg (normAmp_nonneg _) (normAmp_nonneg _)))

theorem add (h : BroadTangentBound R M) (g : BroadTangentBound S K) :
    BroadTangentBound (fun x => R x + S x) (M + K) := by
  refine ⟨fun x => amplitude_add (h.valid x) (g.valid x), ?_, ?_⟩
  · intro x
    rw [pair_add_right (h.valid x) (g.valid x) x.2, Complex.add_re, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.radial x) (g.radial x))
  · intro x hx
    rw [add_mul]
    exact (normAmp_add_bound (h.valid x) (g.valid x)).trans
      (add_le_add (h.smooth x hx) (g.smooth x hx))

theorem smul (h : BroadTangentBound R M) (a : ℝ) :
    BroadTangentBound (fun x => a • R x) (|a| * M) := by
  refine ⟨fun x => line_valid (h.valid x) a, ?_, ?_⟩
  · intro x
    simp only [← Complex.coe_smul, pair_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.radial x) (abs_nonneg _)
  · intro x hx
    rw [normAmp_real_smul a (h.valid x), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.smooth x hx) (abs_nonneg _)

theorem of_norm (hM : 0 ≤ M)
    (h : ∀ x : ValidAmp, Amplitude (R x) ∧ normAmp (R x) ≤ M * normAmp x.1) :
    BroadTangentBound R M := by
  refine ⟨fun x => (h x).1, ?_, ?_⟩
  · intro x
    calc
      _ ≤ ‖pairAmp x.1 (R x)‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp x.1 * normAmp (R x) := pair_bound x.2 (h x).1
      _ ≤ normAmp x.1 * (M * normAmp x.1) :=
        mul_le_mul_of_nonneg_left (h x).2 (normAmp_nonneg _)
      _ = _ := by ring
  · intro x _
    exact (h x).2.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (normAmp_nonneg _)) hM)

theorem sum (I : Finset ℕ) {R : ℕ → ValidAmp → Amp} {M : ℕ → ℝ}
    (h : ∀ i ∈ I, BroadTangentBound (R i) (M i)) :
    BroadTangentBound (fun x => ∑ i ∈ I, R i x) (∑ i ∈ I, M i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (of_norm (R := fun _ => 0) (M := 0) le_rfl (fun _ => ⟨zero_amplitude, by simp⟩))
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem product {p q : Amp} (hp : Amplitude p) (hq : Amplitude q) :
    BroadTangentBound (broadProductDirection p q) (4 * normAmp p * normAmp q) := by
  apply of_norm (mul_nonneg (mul_nonneg (by norm_num) (normAmp_nonneg _)) (normAmp_nonneg _))
  intro x
  have hpq := line_valid hq (2 * (pairAmp x.1 p).im)
  have hqp := line_valid hp (2 * (pairAmp x.1 q).im)
  refine ⟨amplitude_add hpq hqp, ?_⟩
  have hSize {f : Amp} (hf : Amplitude f) :
      |2 * (pairAmp x.1 f).im| ≤ 2 * (normAmp x.1 * normAmp f) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (pair_bound x.2 hf))
      (by norm_num)
  calc
    _ ≤ normAmp ((2 * (pairAmp x.1 p).im) • q) + normAmp ((2 * (pairAmp x.1 q).im) • p) :=
      normAmp_add_bound hpq hqp
    _ ≤ (2 * (normAmp x.1 * normAmp p)) * normAmp q +
        (2 * (normAmp x.1 * normAmp q)) * normAmp p := by
      rw [normAmp_real_smul _ hq, normAmp_real_smul _ hp]
      exact add_le_add (mul_le_mul_of_nonneg_right (hSize hp) (normAmp_nonneg _))
        (mul_le_mul_of_nonneg_right (hSize hq) (normAmp_nonneg _))
    _ = _ := by ring

private theorem charge_norm (c : Constants) (l B t : ℝ) (x : ValidAmp)
    (hw : Amplitude (weightAmp (newtonChargeWeight c l B t) x.1)) :
    normAmp (broadChargeDirection c l B t x) = normAmp (weightAmp (newtonChargeWeight c l B t) x.1) := by
  rw [broadChargeDirection, ← ampLp_norm (amplitude_smul Complex.I hw),
    ampLp_smul _ hw, norm_smul, Complex.norm_I, one_mul, ampLp_norm hw]

theorem cap (c : Constants) (l B t : ℝ) :
    BroadTangentBound (broadChargeDirection c l B t) ((l * t) ^ 2) := by
  apply of_norm (sq_nonneg _)
  intro x
  have hOne : weightAmp (fun _ => 1) x.1 = x.1 := by
    funext k i
    simp [weightAmp]
  obtain ⟨hw, hBound⟩ := weightAmp_budget x.2 (newtonChargeWeight_measurable c l B t)
    (hOne.symm ▸ x.2) (sq_nonneg _) (W := fun _ => 1) (fun k => by
      simpa only [abs_one, mul_one] using newtonChargeWeight_abs_le_cap c l B t k)
  refine ⟨amplitude_smul Complex.I hw, ?_⟩
  rw [charge_norm c l B t x hw]
  simpa only [hOne] using hBound

theorem charge (c : Constants) (l B t : ℝ) :
    BroadTangentBound (broadChargeDirection c l B t) (c.length ^ 2) := by
  refine ⟨(cap c l B t).valid, ?_, ?_⟩
  · intro x
    rw [broad_charge_radial, abs_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro x hx
    have hDom (k : Space3) : |newtonChargeWeight c l B t k| ≤ c.length ^ 2 * |labelWeight 2 k| := by
      have hWeight : 0 ≤ newtonChargeWeight c l B t k := by
        unfold newtonChargeWeight
        split
        · exact le_min (sq_nonneg _) (sq_nonneg _)
        · exact le_rfl
      rw [abs_of_nonneg hWeight, abs_of_nonneg (labelWeight_nonneg 2 k)]
      calc
        _ ≤ frequency c k ^ 2 := newtonChargeWeight_le_square c l B t k
        _ = c.length ^ 2 * ‖k‖ ^ 2 := by rw [frequency, mul_pow]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          unfold labelWeight
          exact (pow_le_pow_left₀ (norm_nonneg k)
            (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) 2).trans
            (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (Real.rpow_nonneg
              (norm_nonneg k) _)))
    obtain ⟨hw, hBound⟩ := weightAmp_budget x.2 (newtonChargeWeight_measurable c l B t)
      hx (sq_nonneg c.length) hDom
    rw [charge_norm c l B t x hw]
    exact hBound.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (normAmp_nonneg _)) (sq_nonneg _))

end BroadTangentBound

end QG.Scalar.Dynamics.Radiation
