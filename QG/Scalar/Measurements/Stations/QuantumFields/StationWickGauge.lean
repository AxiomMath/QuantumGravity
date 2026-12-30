import QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic
import QG.Scalar.Laboratory.Resets.FiniteResetShift
import QG.Scalar.Laboratory.Resets.ResetWhiteSpan

/-! Finite centered cubics compare the Weyls of two native Wick cubics. -/

noncomputable section

open Filter MeasureTheory Set Submodule
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Recognition

open private assemble_continuous from QG.Scalar.Laboratory.Resets.FiniteResetShift
open private expand_diag from QG.Boson.Primitive

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

private def stationWickGauge_centered (A : FaceWickCubic) (b : WhiteBasis) {n : ℕ}
    (x : Fin n → ℝ) : ℝ :=
  let z := assemble b x
  A.A z z z - ∑ i : Fin n, 3 * A.A z (b i.val) (b i.val)

private theorem stationWickGauge_measurable (A : FaceWickCubic) (b : WhiteBasis) (n : ℕ) :
    Measurable (stationWickGauge_centered A b (n := n)) := by
  apply Continuous.measurable
  unfold stationWickGauge_centered
  have hz := assemble_continuous b (n := n)
  refine (((A.A.continuous.comp hz).clm_apply hz).clm_apply hz).sub ?_
  exact continuous_finsetSum _ fun i _ =>
    (((A.A.continuous.comp hz).clm_apply continuous_const).clm_apply continuous_const).const_mul 3

private theorem stationWickGauge_increment (A : FaceWickCubic) (b : WhiteBasis) {n : ℕ}
    (x y : Fin n → ℝ) :
    stationWickGauge_centered A b (x + y) - stationWickGauge_centered A b x =
      (A.form (assemble b y)).poly b n x := by
  let z := assemble b x
  let d := assemble b y
  let trace (u : realFrameSpace) := ∑ i : Fin n, 3 * A.A u (b i.val) (b i.val)
  have hc : assemble b (x + y) = z + d := assemble_add b x y
  have ht : trace (z + d) = trace z + trace d := by
    simp only [trace, map_add, add_apply, mul_add, Finset.sum_add_distrib]
  have hp : (A.form d).poly b n x = 3 * A.A d z z + 3 * A.A d d z + A.A d d d - trace d :=
    (A.form d).poly_eq b x
  have hcalc : A.A (z + d) (z + d) (z + d) - trace (z + d) - (A.A z z z - trace z) =
      3 * A.A d z z + 3 * A.A d d z + A.A d d d - trace d :=
    (congrArg₂ (fun e q : ℝ => e - q - (A.A z z z - trace z))
      (expand_diag A.A A.swap₁ A.swap₂ z d) ht).trans (by ring)
  exact (congrArg (fun a => A.A a a a - trace a - (A.A z z z - trace z)) hc).trans
    (hcalc.trans hp.symm)

private def stationWickGauge_step {H : Hilbert} (A B : FaceWickCubic) (S : Sectors H)
    (b : WhiteBasis) (t : ℝ) (n : ℕ) : Unitary H H :=
  S.cylinder b ((stationWickGauge_measurable A b n).sub (stationWickGauge_measurable B b n)) t

private theorem stationWickGauge_displacement {H : Hilbert} (A B : FaceWickCubic)
    (S : Sectors H) (b : WhiteBasis) {f : Amp} (hf : Amplitude f) {n : ℕ} (t : ℝ)
    (hfix : project b n (shift f) = shift f) (v : H.E) :
    stationWickGauge_step A B S b t n
      (S.displacement f ((stationWickGauge_step A B S b t n).symm v)) =
      S.displacement f ((A.form (shift f)).step S b t n ((B.form (shift f)).step S b (-t) n v)) := by
  let p := stationWickGauge_centered A b (n := n) - stationWickGauge_centered B b (n := n)
  have hp : Measurable p :=
    (stationWickGauge_measurable A b n).sub (stationWickGauge_measurable B b n)
  let y := readout b n (shift f)
  let P := A.form (shift f)
  let Q := B.form (shift f)
  have hy : Measurable (fun x : Fin n → ℝ => x + y) := by fun_prop
  have hDiff (x : Fin n → ℝ) : p (x + y) - p x = P.poly b n x - Q.poly b n x := by
    calc
      _ = (stationWickGauge_centered A b (x + y) - stationWickGauge_centered A b x) -
          (stationWickGauge_centered B b (x + y) - stationWickGauge_centered B b x) := by
        simp only [p, Pi.sub_apply]
        ring
      _ = _ := by
        rw [stationWickGauge_increment, stationWickGauge_increment]
        change (A.form (project b n (shift f))).poly b n x -
          (B.form (project b n (shift f))).poly b n x = _
        rw [hfix]
  change S.cylinder b hp t (S.displacement f ((S.cylinder b hp t).symm v)) = _
  rw [S.cylinder_symm, S.cylinder_apply, S.joint_translate b hf (bb_comp (waveBB t) hp)]
  apply congrArg (S.displacement f)
  simp only [WickForm.step, S.cylinder_apply]
  change (S.joint b n).bounded (wave t ∘ (p ∘ fun x => x + y))
    ((S.joint b n).bounded (wave (-t) ∘ p) v) =
    (S.joint b n).bounded (wave t ∘ P.poly b n) ((S.joint b n).bounded (wave (-t) ∘ Q.poly b n) v)
  rw [boundedMul _ (bb_comp (waveBB t) (hp.comp hy)) (bb_comp (waveBB (-t)) hp),
    boundedMul _ (bb_comp (waveBB t) (P.measurable b n)) (bb_comp (waveBB (-t)) (Q.measurable b n))]
  congr 2
  funext x
  simp only [Pi.mul_apply, Function.comp_apply, wave, ← Complex.exp_add]
  congr 1
  have h := congrArg Complex.ofReal (hDiff x)
  push_cast at h ⊢
  linear_combination (Complex.I * (t : ℂ)) * h

/-- A single sequence of finite phases conjugates the second Weyl to the first
strongly along all shifts in the specified finite span. -/
theorem stationWickGauge_exists {H : Hilbert} (A B : FaceWickCubic) (S : Sectors H)
    (white : WhiteBasis) (hbar : ℝ) {ι : Type*} [Finite ι] (u : ι → realFrameSpace) :
    ∃ U : ℕ → Unitary H H, ∀ f : Amp, Amplitude f → shift f ∈ span ℝ (range u) →
      ∀ v : H.E, Tendsto (fun n => U n (B.weyl hbar S white f ((U n).symm v)))
        atTop (𝓝 (A.weyl hbar S white f v)) := by
  obtain ⟨b, m, hm⟩ := resetWhiteSpan_exists u
  have hspan : span ℝ (range u) ≤ span ℝ (b '' Iio m) := span_le.mpr (range_subset_iff.mpr hm)
  let t := -1 / hbar
  refine ⟨stationWickGauge_step A B S b t, ?_⟩
  intro f hf hs v
  rw [A.weyl_independent hbar S white b, B.weyl_independent hbar S white b]
  let P := A.form (shift f)
  let Q := B.form (shift f)
  let w := Q.action S b t v
  have hSteps := unitary_tendsto_apply (P.tendsto S b t) (Q.tendsto S b (-t) w)
  have hCancel : Q.action S b (-t) w = v := by
    dsimp only [w]
    rw [WickForm.group, neg_add_cancel, WickForm.action_zero]
  rw [hCancel] at hSteps
  have hLimit := ((S.displacement f).continuous.tendsto (P.action S b t v)).comp hSteps
  change Tendsto _ atTop (𝓝 (S.displacement f (P.action S b t v)))
  refine hLimit.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  let G := stationWickGauge_step A B S b t n
  have hfix := (resetWhiteSpan_project b hn (hspan hs)).1
  have hComm (z : H.E) : G (Q.action S b t z) = Q.action S b t (G z) :=
    Q.commutes S b t (unitaryOp G) (fun d x =>
      S.cylinder_M b ((stationWickGauge_measurable A b n).sub (stationWickGauge_measurable B b n))
        t d x) z
  have hInv : Q.action S b t (G.symm v) = G.symm w := by
    apply G.injective
    rw [hComm, G.apply_symm_apply, G.apply_symm_apply]
  change S.displacement f (P.step S b t n (Q.step S b (-t) n w)) =
    G (S.displacement f (Q.action S b t (G.symm v)))
  rw [hInv]
  exact (stationWickGauge_displacement A B S b hf t hfix w).symm

end QG.Scalar.Measurements.Stations
