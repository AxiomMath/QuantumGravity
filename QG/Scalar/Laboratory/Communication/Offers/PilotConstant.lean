import QG.Scalar.Laboratory.Dials.LabCircleInitial
import QG.Scalar.Laboratory.Dials.DialPreparedPair
import QG.Scalar.Laboratory.Communication.Offers.BankProfiles

/-! The constant pulse lift and the corresponding uncompressed clock sum. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Means Ordinary Step Frequency ω)
open private clockCoefficient_square_sum from QG.Scalar.Laboratory.Dials.DialPreparedPair
open private occupiedClock_injective from QG.Scalar.Laboratory.Dials.DialOrdinaryColumns

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {slots : List (ℝ × ℝ)} {r : ℕ}
  (C : Circle D S ε y g slots)

/-- Translation from the initial date multiplies each normalized
clock coefficient by its Fourier phase. -/
def datedClockCoefficient (a : ℝ) (k : Frequency r) : ℂ :=
  cis (-ω k * (a / S + 1)) * (C.initial k / (C.weight r : ℂ))

private theorem initial_pulse_integral (k : Frequency r) :
    (∫ θ in (-C.Δ)..C.Δ, cis (-ω k * (-1 + θ)) * C.ψ (-1 + θ)) =
      ∫ t in (-8 : ℝ)..8, cis (-ω k * t) * C.ψ t := by
  let f (u : ℝ) := cis (-ω k * u) * C.ψ u
  have hZero (u : ℝ) (hu : u ∉ Ioc (-1 - C.Δ) (-1 + C.Δ)) : f u = 0 := by
    have hψ : C.ψ u = 0 := by
      by_contra hn
      exact hu (Ioo_subset_Ioc_self (C.pulse.2.1 (subset_closure hn)))
    simp [f, hψ]
  change (∫ θ in (-C.Δ)..C.Δ, f (-1 + θ)) = ∫ u in (-8 : ℝ)..8, f u
  rw [intervalIntegral.integral_comp_add_left,
    show -1 + -C.Δ = -1 - C.Δ by ring,
    intervalIntegral.integral_of_le (by linarith [C.narrow.1] : -1 - C.Δ ≤ -1 + C.Δ),
    intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8),
    setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  exact hZero u (fun hm => hu ⟨by linarith [C.narrow.2.1, hm.1], by linarith [C.narrow.2.1, hm.2]⟩)

/-- A constant fibre column lifts to the normalized clock sum with the
ordinary Fourier phase at the chosen physical date. -/
theorem liftPacket_const (B : DialBank x r) (s : Preset) (a : ℝ) (v : x.H.E) :
    liftPacket B C s a (fun _ => v) = ∑ k, datedClockCoefficient C a k • B.V s k v := by
  unfold liftPacket
  apply Finset.sum_congr rfl
  intro k _
  let p := cis (-ω k * (a / S + 1))
  let f (θ : ℝ) := cis (-ω k * (-1 + θ)) * C.ψ (-1 + θ)
  have hPhase (θ : ℝ) : cis (-ω k * (a / S + θ)) * C.ψ (-1 + θ) = p * f θ := by
    rw [show -ω k * (a / S + θ) = -ω k * (a / S + 1) + -ω k * (-1 + θ) by ring]
    simp only [p, f, cis, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  simp_rw [hPhase, mul_smul]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul_const]
  change B.V s k ((4 * C.weight r : ℝ)⁻¹ • (p • ((∫ θ in (-C.Δ)..C.Δ, f θ) • v))) =
    datedClockCoefficient C a k • B.V s k v
  rw [show (∫ θ in (-C.Δ)..C.Δ, f θ) = ∫ t in (-8 : ℝ)..8, cis (-ω k * t) * C.ψ t from
    initial_pulse_integral C k, ← map_smul]
  congr 1
  unfold datedClockCoefficient Circle.initial
  simp only [p, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, div_eq_mul_inv]
  congr 1
  rw [mul_inv_rev]
  ring

/-- The dated clock sum using the original occupied columns and the
adjoint of the original zero column. -/
def uncompressedClockSum (T : Columns x.H (Clock r → ℕ)) (s : Preset) (a : ℝ) : Op x.H :=
  ∑ k : Frequency r, datedClockCoefficient C a k •
    QG.Scalar.Laboratory.labUncompressedColumn (T.V 0) (fun l => T.V (QG.Scalar.Laboratory.occupiedClock (s, l) false)) k

theorem uncompressedClockSum_norm (T : Columns x.H (Clock r → ℕ))
    (hw : 0 < C.weight r) (s : Preset) (a : ℝ) (v : x.H.E) :
    ‖uncompressedClockSum C T s a v‖ = ‖QG.Scalar.Laboratory.zeroClockCoordinate T v‖ := by
  let V (k : Frequency r) := T.V (QG.Scalar.Laboratory.occupiedClock (s, k) false)
  have hInj : Function.Injective (fun k : Frequency r => QG.Scalar.Laboratory.occupiedClock (s, k) false) :=
    fun _ _ h => congrArg Prod.snd (occupiedClock_injective false h)
  have hOrth : OrthogonalFamily ℂ (fun _ : Frequency r => T.rem.E) V :=
    fun i j hij u z => T.orthogonal _ _ (hInj.ne hij) u z
  have hCoeff : ∑ k : Frequency r, ‖datedClockCoefficient C a k‖ ^ 2 = 1 := by
    simp only [datedClockCoefficient, norm_mul, show ∀ t : ℝ, ‖cis t‖ = 1 from
      Complex.norm_exp_I_mul_ofReal, one_mul]
    exact clockCoefficient_square_sum C hw
  have hSum := hOrth.norm_sum (fun k => datedClockCoefficient C a k • QG.Scalar.Laboratory.zeroClockCoordinate T v)
    Finset.univ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa only [uncompressedClockSum, sum_apply, smul_apply, QG.Scalar.Laboratory.labUncompressedColumn,
    comp_apply, LinearIsometry.coe_toContinuousLinearMap, QG.Scalar.Laboratory.zeroClockCoordinate,
    V, map_smul, norm_smul, mul_pow, ← Finset.sum_mul, hCoeff, one_mul] using hSum

theorem uncompressedClockSum_opNorm_le (T : Columns x.H (Clock r → ℕ))
    (hw : 0 < C.weight r) (s : Preset) (a : ℝ) :
    ‖uncompressedClockSum C T s a‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [uncompressedClockSum_norm C T hw]
  let J := (T.V 0).toContinuousLinearMap.adjoint
  have hJ : ‖J‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact (T.V 0).norm_toContinuousLinearMap_le
  exact (J.le_opNorm v).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))

theorem uncompressedClockSum_norm_on_zeroClock (T : Columns x.H (Clock r → ℕ))
    (hw : 0 < C.weight r) (s : Preset) (a : ℝ) {v : x.H.E} (hv : v ∈ range (T.V 0)) :
    ‖uncompressedClockSum C T s a v‖ = ‖v‖ := by
  rw [uncompressedClockSum_norm C T hw, ← (T.V 0).norm_map (QG.Scalar.Laboratory.zeroClockCoordinate T v),
    QG.Scalar.Laboratory.zeroClockCoordinate_reconstruct T hv]

section SharpStock

variable {w₀ : Field x} {ι₀ : Type} {A₀ : OscFrame w₀ ι₀}
  {O : Ordinary A₀} {m : ℕ} {F : Canonical.Spares.Frame O m}
  {M : QG.Scalar.Laboratory.InstalledDialModes F r} {T : Columns x.H (Clock r → ℕ)} {d R : ℝ} {B : DialBank x r}

/-- Sharp stock compression acts on the input to the uncompressed sum,
with the same dated phase on each occupied column. -/
theorem liftPacket_const_eq_uncompressed
    (hSharp : SignedBank.SharpStock M T d R B) (s : Preset) (a : ℝ) (v : x.H.E) :
    liftPacket B C s a (fun _ => v) = uncompressedClockSum C T s a (B.Q v) := by
  rw [liftPacket_const C B s a v]
  simp only [uncompressedClockSum, sum_apply, smul_apply, hSharp.ordinaryColumn]

theorem liftPacket_const_error
    (hSharp : SignedBank.SharpStock M T d R B) (hw : 0 < C.weight r) (s : Preset) (a : ℝ) (v : x.H.E) :
    ‖uncompressedClockSum C T s a v - liftPacket B C s a (fun _ => v)‖ ≤ ‖v - B.Q v‖ := by
  rw [liftPacket_const_eq_uncompressed C hSharp, ← map_sub]
  exact ((uncompressedClockSum C T s a).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (uncompressedClockSum_opNorm_le C T hw s a))

/-- The exact initial trajectory lift uses the same uncompressed sum
applied to the stock-projected input. -/
theorem liftPacket_initial_eq_uncompressed (P : Trajectory C) (hS : 0 < S)
    (hSharp : SignedBank.SharpStock M T d R B) (s : Preset) (v : x.H.E) :
    liftPacket B C s (-S) (fun θ => P.U θ (-S) v) = uncompressedClockSum C T s (-S) (B.Q v) := by
  rw [QG.Scalar.Laboratory.labCircle_liftPacket_initial P hS, startClock]
  simp only [uncompressedClockSum, sum_apply, smul_apply, hSharp.ordinaryColumn, datedClockCoefficient,
    neg_div, div_self hS.ne', neg_add_cancel, mul_zero, cis, Complex.ofReal_zero,
    Complex.exp_zero, one_mul]

end SharpStock
end QG.Scalar.Measurements.Laboratory
