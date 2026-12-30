import QG.Scalar.Laboratory.Controls.LabReachedComparison

/-! The limiting split-row price on the square presentation at a reached
laboratory state, integrated against the mass-one proper kernel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.AppliedStress
open private QG.Scalar.Laboratory.clockKernel_integrable from QG.Scalar.Laboratory.Controls.ProperStressRows

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {R : Smoothing} {C d : ℝ}
  {I : Set ℝ} {g : Metric4} {p : Four} {σ : State x.H}
  {T : Table x R C d I g} {L : Clock R I d g p} {ρ : Width d}

private theorem splitRowPrice_nonneg {C r : ℝ} (hC : 0 ≤ C) (hr : 2 ≤ r) :
    0 ≤ C * r^(-3:ℤ) * (1 + Real.log r)^C := by
  have hr₁ : 1 ≤ r := (by norm_num : (1 : ℝ) ≤ 2).trans hr
  exact mul_nonneg (mul_nonneg hC (zpow_nonneg (zero_le_one.trans hr₁) _))
    (Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hr₁)) _)

/-- The limiting row price controls the mean square of the exact proper
average on the same reached columns. -/
theorem meanSquare_le_of_splitRow_price
    (A : Average T L ρ) (D : ReachedColumns L σ) (i j : Index)
    {M W : ℝ} (hρ : 2 ≤ ρ.val) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hBound : D.bound ≤ W^2) (hM : 0 ≤ M) (hGraph : GraphBound T ρ M)
    (hMeas : ∀ k n, AEStronglyMeasurable (cutIntegrand T L ρ i j (D.col n) k) volume) :
    meanSquare A D i j ≤ ENNReal.ofReal ((C * ρ.val^(-3:ℤ) * (1 + Real.log ρ.val)^C * W)^2) := by
  obtain ⟨B⟩ := QG.Scalar.Laboratory.squareRows_of_cut_measurable D hGraph i j hMeas
  let P := C * ρ.val^(-3:ℤ) * (1 + Real.log ρ.val)^C
  have hP : 0 ≤ P := splitRowPrice_nonneg hC hρ
  have hRow (s : ℝ) : ‖B.row s‖ ≤ L.kernel s * (P * W) := by
    have hKernel : 0 ≤ L.kernel s := L.unit.2.2.1 s
    have hMajor : 0 ≤ L.kernel s * (P * W) := mul_nonneg hKernel (mul_nonneg hP hW)
    by_cases hs : s ∈ tsupport L.kernel
    · have hColumn (n : ℕ) :
          ‖B.row s n‖ ≤ (L.kernel s * P) * weight x (onColumn L (D.col n) s hs) := by
        rw [B.rowValue, properIntegrand, dite_eq_left hs, norm_smul, LinearIsometryEquiv.norm_map,
          Real.norm_of_nonneg hKernel, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((T ⟨L.date s, L.inside s hs⟩ p.2 ρ).price hρ p.2 i j _) hKernel
      apply lp.norm_le_of_tsum_le (by norm_num) hMajor
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      calc
        (∑' n, ‖B.row s n‖^2) ≤
            ∑' n, (L.kernel s * P)^2 * weight x (onColumn L (D.col n) s hs)^2 :=
          (QG.Recognition.idleSquare (B.row s)).summable.tsum_le_tsum
            (fun n => by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hColumn n) _)
            ((D.graph s hs).1.mul_left _)
        _ = (L.kernel s * P)^2 * (∑' n, weight x (onColumn L (D.col n) s hs)^2) := tsum_mul_left
        _ ≤ (L.kernel s * P)^2 * W^2 :=
          mul_le_mul_of_nonneg_left ((D.graph s hs).2.trans hBound) (sq_nonneg _)
        _ = (L.kernel s * (P * W))^2 := by ring
    · have hZero : B.row s = 0 := by
        apply lp.ext
        funext n
        simp [B.rowValue, properIntegrand, hs]
      simpa only [hZero, norm_zero] using hMajor
  let z : Idle x.H ℕ := ∫ s, B.row s
  have hz : ‖z‖ ≤ P * W := calc
    ‖z‖ ≤ ∫ s, L.kernel s * (P * W) :=
      norm_integral_le_of_norm_le ((QG.Scalar.Laboratory.clockKernel_integrable L).mul_const _)
        (Eventually.of_forall hRow)
    _ = P * W := by rw [integral_mul_const, L.unit.2.2.2, one_mul]
  have hValue (n : ℕ) : z n = A.map i j (D.col n) := B.integralValue hM hGraph A n
  unfold meanSquare
  simp only [← hValue]
  have hSquare := QG.Recognition.idleSquare z
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hSquare.summable, hSquare.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hz _)

/-- The centre-independent stress envelope in the physical length units. -/
def stressEnvelope (c : Constants) (d C W : ℝ) : ℝ :=
  let ρ := d*c.length/1000
  c.length^2 * (C * ρ^(-3:ℤ) * (1 + Real.log ρ)^C * W)

/-- A common square-graph weight at the marked date supplies the reached
stress on the given history and at the original physical state. -/
def labReachedStress_of_uniform_weight {S δ a W : ℝ}
    (H : History x R C (d*c.length) I g) (ha : a*c.length ∈ I)
    (hWidth : 2 ≤ d*c.length/1000) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hPrice : d^2 * stressEnvelope c d C W ≤ S^(-1+δ))
    (D : ∀ r : Space3, ReachedColumns (H.clock (a*c.length,r) ha) σ)
    (hBound : ∀ r, (D r).bound ≤ W^2)
    (hDense : ∀ r, let L := H.clock (a*c.length,r) ha
      Dense (transported x (a*c.length) L.kernel L.date : Set x.H.E))
    (hMeas : ∀ r, let L := H.clock (a*c.length,r) ha
      ∀ ρ i j (v : transported x (a*c.length) L.kernel L.date) k,
        AEStronglyMeasurable (cutIntegrand H.table L ρ i j v k) volume) :
    QG.Scalar.Laboratory.LabReachedStress (S := S) (δ := δ) H σ ha where
  envelope := fun _ => stressEnvelope c d C W
  measurable_envelope := measurable_const
  price := fun _ =>
    ⟨mul_nonneg (sq_nonneg _) (mul_nonneg (splitRowPrice_nonneg hC hWidth) hW), hPrice⟩
  rows r := by
    let ρ := Width.main (d*c.length)
    have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
    have hEnvelope : stressEnvelope c d C W / c.length^2 =
        C * ρ.val^(-3:ℤ) * (1 + Real.log ρ.val)^C * W :=
      mul_div_cancel_left₀ _ (pow_ne_zero _ hLength.ne')
    obtain ⟨M, hM, hGraph⟩ := H.bound ρ
    refine ⟨D r, fun i j => ?_⟩
    change meanSquare (H.mean (a*c.length,r) ha ρ) (D r) i j ≤
      ENNReal.ofReal ((stressEnvelope c d C W / c.length^2)^2)
    rw [hEnvelope]
    exact meanSquare_le_of_splitRow_price _ (D r) i j hWidth hC hW (hBound r) hM hGraph
      (fun k n => hMeas r ρ i j ((D r).col n) k)
  dense := hDense
  measured := hMeas

end QG.Scalar.Measurements.Laboratory
