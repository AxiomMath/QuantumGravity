import QG.Approximation.Symbols.Radial

/-! Smooth dependence of all angular derivatives on bounded shape boxes.
Split the dyadic weight between a continuous code and a continuous
functional on a Banach algebra, exponentiating before evaluation. -/

noncomputable section
open NormedSpace BoundedContinuousFunction Set
open scoped ContDiff InnerProductSpace
namespace QG.Approximation
open ScalarModel

abbrev SequenceSpace := ℕ →ᵇ ℝ
abbrev Code := ℝ × SequenceSpace

def indicatorSeq (j : ℕ) : SequenceSpace :=
  mkOfBound ⟨fun n => if n = j then 1 else 0, continuous_of_discreteTopology⟩ 1
    fun n m => by
      change dist (if n = j then (1:ℝ) else 0) (if m = j then 1 else 0) ≤ 1
      split_ifs <;> simp

theorem indicatorSeq_norm (j : ℕ) : ‖indicatorSeq j‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro n
  change ‖if n = j then (1:ℝ) else 0‖ ≤ 1
  split <;> simp

def codeTerm (θ : ShapeData) (j : ℕ) : SequenceSpace :=
  ((2/3:ℝ)^j * θ (j+1)) • indicatorSeq j

def encode (θ : ShapeData) : Code := (θ 0, ∑' j, codeTerm θ j)

theorem code_bound {b : ℕ} (t : Shape b) (j : ℕ) :
    ‖codeTerm (parameter t).val j‖ ≤ (2/3:ℝ)^j * b := by
  rw [codeTerm, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (indicatorSeq_norm j)).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr (t (j+1)).property) (by positivity))

theorem code_summable (t : Parameter) : Summable (codeTerm t.val) := by
  obtain ⟨b, θ, rfl⟩ := as_box t
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2/3:ℝ)) (by norm_num)).mul_right (b : ℝ))
    (code_bound θ)

theorem encode_apply (t : Parameter) (j : ℕ) :
    (encode t.val).2 j = (2/3:ℝ)^j * t.val (j+1) := by
  change evalCLM ℝ j (∑' n, codeTerm t.val n) = _
  rw [ContinuousLinearMap.map_tsum _ (code_summable t), tsum_eq_single j]
  · change (2/3:ℝ)^j * t.val (j+1) * (if j = j then 1 else 0) = _
    simp
  · intro n hn
    change (2/3:ℝ)^n * t.val (n+1) * (if j = n then 1 else 0) = 0
    simp [Ne.symm hn]

theorem continuous_encode (b : ℕ) :
    Continuous (fun t : Shape b => encode (parameter t).val) := by
  refine Continuous.prodMk (by simp only [parameter]; fun_prop) ?_
  refine continuous_tsum (f := fun j (t : Shape b) => codeTerm (parameter t).val j)
    (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2/3:ℝ)) (by norm_num)).mul_right (b : ℝ))
    (fun j t => code_bound t j)
  simp only [codeTerm, parameter]
  fun_prop

theorem average_summable (u : SequenceSpace) :
    Summable (fun j => (3/4:ℝ)^j / 2 * u j) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)).mul_right ‖u‖)
    fun j => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith [show (0:ℝ) ≤ (3/4)^j by positivity]) (u.norm_coe_le_norm j)
    (norm_nonneg _) (by positivity)

def angularAverage : SequenceSpace →L[ℝ] ℝ :=
  let L : SequenceSpace →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑' j, (3/4:ℝ)^j / 2 * u j
      map_add' := fun u v => by
        simp only [BoundedContinuousFunction.add_apply, mul_add]
        exact (average_summable u).tsum_add (average_summable v)
      map_smul' := fun r u => by
        simp only [RingHom.id_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul,
          ← tsum_mul_left]
        exact tsum_congr fun j => mul_left_comm _ _ _ }
  L.mkContinuous 2 fun u => by
    change ‖∑' j, (3/4:ℝ)^j / 2 * u j‖ ≤ _
    have hs := ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ))
      (by norm_num)).div_const 2).mul_right ‖u‖
    have hi := (average_summable u).norm
    refine (norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum (fun j => ?_) hs).trans ?_)
    · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (by positivity)
    · rw [tsum_mul_right, tsum_div_const, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

theorem average_apply (u : SequenceSpace) : angularAverage u =
    ∑' j, (3/4:ℝ)^j / 2 * u j := rfl

theorem exponential_apply (u : SequenceSpace) (j : ℕ) :
    exp u j = Real.exp (u j) := by
  let ev : SequenceSpace →+* ℝ :=
    { toFun := fun f => f j
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp ev (evalCLM ℝ j).continuous u

structure Direction where
  pole : Space3
  unit : ‖pole‖ = 1
  freq : SequenceSpace
  independent : LinearIndependent ℚ (⇑freq)
  range : ∀ j, freq j ∈ Ioo (0 : ℝ) 1

theorem direction_exists : Nonempty Direction := by
  obtain ⟨δ, hd, hr⟩ := independent_frequencies
  let d : SequenceSpace := mkOfBound ⟨δ, continuous_of_discreteTopology⟩ 1 fun i j => by
    change dist (δ i) (δ j) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hr i).1, (hr i).2, (hr j).1, (hr j).2]
  exact ⟨axis 0, by simp [axis], d, hd, hr⟩

namespace Direction

variable (D : Direction)

def angular (t : Code) (n : Space3) : ℝ :=
  angularAverage (t.2 * exp (⟪n, D.pole⟫_ℝ ^ 2 • D.freq))

theorem angular_eq (t : Parameter) (n : Space3) :
    D.angular (encode t.val) n =
      ∑' j : ℕ, (2 : ℝ) ^ (-(j : ℤ)-1) * t.val (j+1) *
        Real.exp (D.freq j * ⟪n,D.pole⟫_ℝ ^ 2) := by
  rw [angular, average_apply]
  refine tsum_congr fun j => ?_
  rw [mul_apply, exponential_apply, encode_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    mul_comm _ (D.freq j), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
    zpow_neg, zpow_natCast, ← inv_pow,
    show (2:ℝ)⁻¹ = (3/4) * (2/3) by norm_num, mul_pow]
  ring

theorem angular_neg (t : Code) (n : Space3) :
    D.angular t (-n) = D.angular t n := by simp [angular]

theorem angular_smooth : ContDiff ℝ ∞ (fun p : Code × Space3 => D.angular p.1 p.2) := by
  have h : ContDiff ℝ ∞ (exp : SequenceSpace → SequenceSpace) :=
    AnalyticOnNhd.contDiff fun z _ => exp_analytic z
  have hi : ContDiff ℝ ∞ (fun p : Code × Space3 => ⟪p.2,D.pole⟫_ℝ) :=
    contDiff_snd.inner ℝ contDiff_const
  exact angularAverage.contDiff.comp (contDiff_snd.comp contDiff_fst |>.mul
    (h.comp ((hi.pow 2).smul contDiff_const)))

end Direction
end QG.Approximation
