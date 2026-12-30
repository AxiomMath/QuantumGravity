import QG.Scalar.Laboratory.Communication.Controllers.FrameHighExit
import QG.Scalar.Laboratory.Communication.Controllers.FrameError
import QG.Scalar.Laboratory.Dials.LabLowWaitComparison
import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnSelfAdjoint

/-! Carrier-stripped right differences on the literal laboratory columns. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private frameTranslate_preserving from QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation

set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {c : Constants} {x : Realized c}
  {w : Field x} {ι : Type} {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

def frameRightShift (i : Fin 40) (k : Axis) (r : ℝ) : Forty := Function.update 0 i (r • axis k)

def frameRightPhase (j : ℕ) (i : Fin 40) (k : Axis) (r : ℝ) : ℂ :=
  cis (physicalS j * side i * bandSlot j i * (r • axis k) 2)

def frameRightDifference (j : ℕ) (i : Fin 40) (k : Axis) (r : ℝ) (v : Forty → x.H.E) :
    Forty → x.H.E := fun X => v (X + frameRightShift i k r) - frameRightPhase j i k r • v X

structure FrameDifference (j : ℕ) (u : ℕ → Forty → x.H.E) (B : ℝ≥0∞) : Prop where
  finite : ∀ l, MemLp (u l) 2 volume
  bound : ∀ i k, ∀ᶠ r : ℝ in 𝓝[>] 0,
    (∑' l, sectionMass (frameRightDifference j i k r (u l))) ≤ ENNReal.ofReal (r ^ 2) * B

private theorem frameRightShift_norm_le (i : Fin 40) (k : Axis) (r : ℝ) :
    ‖frameRightShift i k r‖ ≤ |r| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg r)).2
  intro a
  by_cases ha : a = i
  · subst a
    simp [frameRightShift, norm_smul, Real.norm_eq_abs, axis]
  · simp [frameRightShift, Function.update_of_ne ha, abs_nonneg]

private theorem frameRightDifference_memLp {v : Forty → x.H.E} (hv : MemLp v 2 volume)
    (i : Fin 40) (k : Axis) (r : ℝ) : MemLp (frameRightDifference j i k r v) 2 volume :=
  (hv.comp_measurePreserving (frameTranslate_preserving (frameRightShift i k r))).sub
    (hv.const_smul (frameRightPhase j i k r))

private theorem frameRightDifference_rep {v : Forty → x.H.E} (hv : MemLp v 2 volume)
    (i : Fin 40) (k : Axis) (r : ℝ) :
    ⇑(frameTranslate x (frameRightShift i k r) (hv.toLp v) -
      frameRightPhase j i k r • hv.toLp v) =ᵐ[volume] frameRightDifference j i k r v := by
  let Y := frameRightShift i k r
  let z := frameRightPhase j i k r
  let V := hv.toLp v
  filter_upwards [Lp.coeFn_sub (frameTranslate x Y V) (z • V),
    frameTranslate_ae Y V, Lp.coeFn_smul z V, hv.coeFn_toLp,
    (frameTranslate_preserving Y).quasiMeasurePreserving.ae hv.coeFn_toLp] with X h₁ h₂ h₃ h₄ h₅
  change (frameTranslate x Y V - z • V) X = _
  change V (X + Y) = v (X + Y) at h₅
  rw [h₁, Pi.sub_apply, h₂, h₃, Pi.smul_apply, h₄, h₅]
  rfl

private theorem frameRightDifference_norm {v : Forty → x.H.E} (hv : MemLp v 2 volume)
    (i : Fin 40) (k : Axis) (r : ℝ) :
    sectionMass (frameRightDifference j i k r v) = ENNReal.ofReal
      (‖frameTranslate x (frameRightShift i k r) (hv.toLp v) -
        frameRightPhase j i k r • hv.toLp v‖ ^ 2) := by
  let d := frameTranslate x (frameRightShift i k r) (hv.toLp v) - frameRightPhase j i k r • hv.toLp v
  calc
    _ = sectionMass d := lintegral_congr_ae ((frameRightDifference_rep (j := j) hv i k r).symm.mono
      fun X hX => by rw [hX])
    _ = _ := by rw [sectionMass_eq (Lp.memLp d), Lp.toLp_coeFn]

theorem FrameDifference.high_exit {u : ℕ → Forty → x.H.E} {B : ℝ≥0∞}
    (h : FrameDifference j u B) (hj : 5 ≤ j) :
    (∑' l, ∫⁻ p in {p : Forty | highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2}ᶜ,
      ENNReal.ofReal (‖frameFourier x j ((h.finite l).toLp (u l)) p‖ ^ 2)) ≤
      ENNReal.ofReal (120 * (j : ℝ) ^ 6 / (physicalS j) ^ 2) * B := by
  apply frameFourier_high_exit _ hj
  intro i k
  simpa only [frameRightDifference_norm (j := j) (h.finite _), frameRightShift, frameRightPhase]
    using h.bound i k

/-- Any position-independent contraction preserves the right difference budget.
The row may vary with the column index. -/
theorem FrameDifference.contract {u : ℕ → Forty → x.H.E} {B : ℝ≥0∞}
    (h : FrameDifference j u B) (C : ℕ → Op x.H) (hC : ∀ l, ‖C l‖ ≤ 1) :
    FrameDifference j (fun l X => C l (u l X)) B := by
  refine ⟨fun l => (C l).comp_memLp' (h.finite l), ?_⟩
  intro i k
  filter_upwards [h.bound i k] with r hr
  refine le_trans (ENNReal.tsum_le_tsum fun l => lintegral_mono fun X => ?_) hr
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [frameRightDifference, ← map_smul, ← map_sub]
  exact ((C l).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hC l))

theorem sectionMass_contract {v : Forty → x.H.E} (C : Op x.H) (hC : ‖C‖ ≤ 1) :
    sectionMass (fun X => C (v X)) ≤ sectionMass v := by
  apply lintegral_mono
  intro X
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) ((C.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hC)) 2

private theorem flight_memLp (U : Canonical.Timing.StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {u : ℕ → Forty → x.H.E} {l : ℕ} (hu : MemLp (u l) 2 volume) (a : ℝ) :
    MemLp (flight U u a l) 2 volume := by
  let v := dialFlow x j U.d a (hu.toLp (u l))
  refine (Lp.memLp v).ae_eq ((dialFlow_eq_lowWait U hB a _).trans ?_)
  exact hu.coeFn_toLp.mono fun X hX => congrArg (Canonical.Timing.lowWait U X a) hX

private theorem lowWait_dialExp (U : Canonical.Timing.StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    (X : Forty) (a : ℝ) :
    Canonical.Timing.lowWait U X a = exp ((-(a / physicalS j) : ℝ) • (Complex.I • dialAt x j U.d X)) := by
  let T := QG.Scalar.Laboratory.LabTriangle.triangle.ζ (gram X)
  let V := moved x QG.Scalar.Laboratory.LabTriangle.triangle (physicalS j) X
  let D := V * U.d * V.adjoint
  have he : -Complex.I * (a / physicalS j * T : ℝ) =
      ((-(a / physicalS j) : ℝ) : ℂ) * Complex.I * (T : ℂ) := by
    push_cast
    ring
  unfold Canonical.Timing.lowWait dialAt
  rw [hB]
  change exp ((-Complex.I * (a / physicalS j * T : ℝ)) • D) =
    exp ((-(a / physicalS j) : ℝ) • (Complex.I • ((T : ℂ) • D)))
  rw [he, mul_smul, mul_smul, Complex.coe_smul]

private theorem lowWait_shift_le (U : Canonical.Timing.StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {a L₀ : ℝ} (ha : |a| ≤ 5 * physicalS j)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (X Y : Forty) : ‖Canonical.Timing.lowWait U (X + Y) a - Canonical.Timing.lowWait U X a‖ ≤ 5 * |L₀| * ‖Y‖ := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hRate : |-(a / physicalS j)| ≤ 5 := by
    rw [abs_neg, abs_div, abs_of_pos hS, div_le_iff₀ hS]
    exact ha
  rw [lowWait_dialExp U hB (X + Y) a, lowWait_dialExp U hB X a]
  refine (Scattering.norm_exp_imag_selfAdjoint_sub_le _ _
    (dialAt_selfAdjoint x j U.d U.symmetry.1 (X + Y)) (dialAt_selfAdjoint x j U.d U.symmetry.1 X) _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hRate ((hL X Y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
    (norm_nonneg _) (by norm_num)

private theorem flightRightDifference_le (U : Canonical.Timing.StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {u : ℕ → Forty → x.H.E} {a L₀ : ℝ} (ha : |a| ≤ 5 * physicalS j)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (i : Fin 40) (k : Axis) (r : ℝ) (l : ℕ) (X : Forty) :
    ‖frameRightDifference j i k r (flight U u a l) X‖ ^ 2 ≤
      2 * ‖frameRightDifference j i k r (u l) X‖ ^ 2 + (50 * L₀ ^ 2 * r ^ 2) * ‖u l X‖ ^ 2 := by
  let Y := frameRightShift i k r
  let z := frameRightPhase j i k r
  let P := Canonical.Timing.lowWait U (X + Y) a
  let Q := Canonical.Timing.lowWait U X a
  let v := u l X
  let d := frameRightDifference j i k r (u l) X
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have he : frameRightDifference j i k r (flight U u a l) X = P d + z • (P - Q) v := by
    change P (u l (X+Y)) - z • Q v = P (u l (X+Y) - z • v) + z • (P - Q) v
    rw [map_sub, map_smul]
    change _ = P (u l (X+Y)) - z • P v + z • (P v - Q v)
    rw [smul_sub]
    abel
  have hTerm : ‖z • (P - Q) v‖ ≤ 5 * |L₀| * |r| * ‖v‖ := by
    rw [norm_smul, hz, one_mul]
    exact ((P - Q).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((lowWait_shift_le U hB ha hL X Y).trans
        (mul_le_mul_of_nonneg_left (frameRightShift_norm_le i k r) (by positivity))) (norm_nonneg _))
  have hLin : ‖frameRightDifference j i k r (flight U u a l) X‖ ≤ ‖d‖ + 5 * |L₀| * |r| * ‖v‖ := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hN : ‖P d‖ = ‖d‖ := QG.Scalar.Laboratory.labLowWait_norm U (X + Y) a d
    rw [hN]
    exact add_le_add_right hTerm _
  refine (pow_le_pow_left₀ (norm_nonneg _) hLin 2).trans ?_
  have hsq : (‖d‖ + 5 * |L₀| * |r| * ‖v‖) ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * (5 * |L₀| * |r| * ‖v‖) ^ 2 :=
    by nlinarith only [sq_nonneg (‖d‖ - 5 * |L₀| * |r| * ‖v‖)]
  apply hsq.trans_eq
  simp only [mul_pow, sq_abs]
  ring

/-- A signed flight of length at most `5 S` adds only a quadratic cost in
the Lipschitz bound on the actual bounded dial. -/
theorem FrameDifference.flight {u : ℕ → Forty → x.H.E} {B : ℝ≥0∞}
    (h : FrameDifference j u B) (U : Canonical.Timing.StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {a L₀ : ℝ} (ha : |a| ≤ 5 * physicalS j) (hMass : (∑' l, sectionMass (u l)) ≤ 1)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖) :
    FrameDifference j (Laboratory.flight U u a) (2 * B + ENNReal.ofReal (50 * L₀ ^ 2)) := by
  refine ⟨fun l => flight_memLp U hB (h.finite l) a, ?_⟩
  intro i k
  filter_upwards [h.bound i k] with r hr
  have hCol (l : ℕ) : sectionMass (frameRightDifference j i k r (Laboratory.flight U u a l)) ≤
      2 * sectionMass (frameRightDifference j i k r (u l)) +
        ENNReal.ofReal (50 * L₀ ^ 2 * r ^ 2) * sectionMass (u l) := by
    let d := frameRightDifference j i k r (u l)
    let v := u l
    let T := 50 * L₀ ^ 2 * r ^ 2
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    have hm := frameRightDifference_memLp (j := j) (h.finite l) i k r
    have hd := (hm.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hv := ((h.finite l).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal (2 * ‖d X‖ ^ 2 + T * ‖v X‖ ^ 2) :=
        lintegral_mono fun X => ENNReal.ofReal_le_ofReal (flightRightDifference_le U hB ha hL i k r l X)
      _ = _ := by
        have hSplit (X : Forty) : ENNReal.ofReal (2 * ‖d X‖ ^ 2 + T * ‖v X‖ ^ 2) =
            2 * ENNReal.ofReal (‖d X‖ ^ 2) + ENNReal.ofReal T * ENNReal.ofReal (‖v X‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hT (sq_nonneg _)),
            ENNReal.ofReal_mul hT, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        have hd₂ : AEMeasurable (fun X => 2 * ENNReal.ofReal (‖d X‖ ^ 2)) volume :=
          aemeasurable_const.mul hd
        simp_rw [hSplit]
        rw [lintegral_add_left' hd₂, lintegral_const_mul'' _ hd, lintegral_const_mul'' _ hv]
        rfl
  calc
    _ ≤ ∑' l, (2 * sectionMass (frameRightDifference j i k r (u l)) +
        ENNReal.ofReal (50 * L₀ ^ 2 * r ^ 2) * sectionMass (u l)) := ENNReal.tsum_le_tsum hCol
    _ ≤ 2 * (ENNReal.ofReal (r ^ 2) * B) + ENNReal.ofReal (50 * L₀ ^ 2 * r ^ 2) * 1 := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      gcongr
    _ = _ := by
      rw [mul_one, ENNReal.ofReal_mul (by positivity : 0 ≤ 50 * L₀ ^ 2), mul_add]
      congr 1 <;> ac_rfl

end QG.Scalar.Measurements.Laboratory
