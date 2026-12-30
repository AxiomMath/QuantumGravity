import QG.Scalar.Laboratory.Communication.Controllers.OutputPrice
import QG.Witness.Global
import QG.Spectral.Calculus

/-! The full physical charge square is controlled by the centered energy
and radial momentum graphs on the actual, possibly flagged, columns. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace ComplexOrder

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition
open private QG.Scalar.Measurements.Laboratory.bareColumn_read
  QG.Scalar.Measurements.Laboratory.positive_register_read_le
  QG.Scalar.Measurements.Laboratory.split_twoFlags_inner from QG.Scalar.Laboratory.Communication.Controllers.OutputPrice
open private QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic
  QG.Scalar.Laboratory.PathPeak.channel_positive from QG.Scalar.Laboratory.Paths.PathPeak

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Center the time coordinate of the true joint charge at the physical energy E. -/
def trueCenteredEnergy (x : Realized c) (E : ℝ) : PartialOp x.H :=
  x.C.charge.mult (fun p => ((p.1 - E : ℝ) : ℂ))

/-- The radial momentum multiplier of the true joint charge. -/
def trueRadialMomentum (x : Realized c) : PartialOp x.H :=
  x.C.charge.mult (fun p => (‖p.2‖ : ℂ))

private def chargeWeight (E : ℝ) (p : Four) : ℝ := ‖p - (E, 0)‖^2

private theorem chargeWeight_measurable (E : ℝ) : Measurable (chargeWeight E) := by
  unfold chargeWeight
  fun_prop

private theorem chargeWeight_nonneg (E : ℝ) (p : Four) : 0 ≤ chargeWeight E p := sq_nonneg _

private def columnChargeSq (x : Realized c) (E : ℝ) (v : x.H.E) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (chargeWeight E p) ∂x.C.charge.law v

private theorem spectralSq_of_graph {v y : x.H.E} {f : Four → ℂ}
    (hf : Measurable f) (h : Graph (x.C.charge.mult f) v y) :
    (∫⁻ p, ENNReal.ofReal (‖f p‖^2) ∂x.C.charge.law v) = ENNReal.ofReal (‖y‖^2) := by
  rw [graphNorm x.C.charge hf h]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((x.C.charge.domain _ hf v).mp h.choose) (ae_of_all _ fun _ => sq_nonneg _)).symm

private theorem columnChargeSq_le {E : ℝ} {v e m : x.H.E}
    (he : Graph (trueCenteredEnergy x E) v e) (hm : Graph (trueRadialMomentum x) v m) :
    columnChargeSq x E v ≤ ENNReal.ofReal (‖e‖^2 + ‖m‖^2) := by
  let f (p : Four) := ((p.1 - E : ℝ) : ℂ)
  let g (p : Four) := (‖p.2‖ : ℂ)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hpoint (p : Four) : chargeWeight E p ≤ ‖f p‖^2 + ‖g p‖^2 := by
    simp only [chargeWeight, f, g, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg p.2)]
    rcases le_total ‖p.1 - E‖ ‖p.2‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (‖f p‖^2 + ‖g p‖^2) ∂x.C.charge.law v :=
      lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hpoint p)
    _ = _ := by
      simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rw [lintegral_add_left (hf.norm.pow_const 2).ennreal_ofReal,
        spectralSq_of_graph hf he, spectralSq_of_graph hg hm]

/-- The square sums of the two true graphs bound the charge error on every
presentation of the given physical state. -/
theorem chargeError_of_centeredGraphs {j : ℕ} {r : ℝ} {ρ σ : State x.H}
    (hSame : SameState ρ σ) {e m : ℕ → x.H.E}
    (he : ∀ i, Graph (trueCenteredEnergy x (c.mass * baseMass j)) (ρ.vec i) (e i))
    (hm : ∀ i, Graph (trueRadialMomentum x) (ρ.vec i) (m i))
    (hSq : (∑' i, ENNReal.ofReal (‖e i‖^2 + ‖m i‖^2)) ≤ ENNReal.ofReal (r^2)) :
    chargeError x σ (c.mass * baseMass j, 0) r := by
  unfold chargeError
  rw [Witness.trueCharges, ← Witness.sameLaw _ hSame, ← Witness.trueCharges]
  exact (ENNReal.tsum_le_tsum fun i => columnChargeSq_le (he i) (hm i)).trans hSq

private def boundedCharge (E : ℝ) (k : ℕ) (p : Four) : ℝ := min (chargeWeight E p) k

private theorem boundedCharge_nonneg (E : ℝ) (k : ℕ) (p : Four) : 0 ≤ boundedCharge E k p :=
  le_min (chargeWeight_nonneg E p) (Nat.cast_nonneg k)

private theorem boundedCharge_measurable (E : ℝ) (k : ℕ) : Measurable (boundedCharge E k) :=
  (chargeWeight_measurable E).min measurable_const

private theorem boundedCharge_borel (E : ℝ) (k : ℕ) :
    IsBoundedBorel (fun p => (boundedCharge E k p : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (boundedCharge_measurable E k), k, fun p => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (boundedCharge_nonneg E k p)]
  exact min_le_right _ _

private theorem boundedCharge_integrable (E : ℝ) (k : ℕ) (μ : Measure Four) [IsFiniteMeasure μ] :
    Integrable (boundedCharge E k) μ := by
  apply Integrable.of_bound (C := (k : ℝ)) (boundedCharge_measurable E k).aestronglyMeasurable
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (boundedCharge_nonneg E k p)]
    exact min_le_right _ _

private def chargeTest (x : Realized c) (E : ℝ) (k : ℕ) : Op x.H :=
  x.C.charge.bounded (fun p => (boundedCharge E k p : ℂ))

private theorem chargeTest_diag (E : ℝ) (k : ℕ) (v : x.H.E) :
    ev v (chargeTest x E k) = ↑(∫ p, boundedCharge E k p ∂x.C.charge.law v) := by
  rw [ev, chargeTest, boundedDiag _ (boundedCharge_borel E k), integral_complex_ofReal]

private theorem columnChargeTest_le (E : ℝ) (k : ℕ) (v : x.H.E) :
    ENNReal.ofReal (∫ p, boundedCharge E k p ∂x.C.charge.law v) ≤ columnChargeSq x E v := by
  let _ := x.C.charge.finite v
  rw [ofReal_integral_eq_lintegral_ofReal (boundedCharge_integrable E k _)
    (ae_of_all _ (boundedCharge_nonneg E k))]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (min_le_left _ _)

private theorem chargeTest_sum_le (E : ℝ) (k : ℕ) (v : ℕ → x.H.E) {D : ℝ} (hD : 0 ≤ D)
    (h : (∑' i, columnChargeSq x E (v i)) ≤ ENNReal.ofReal D) :
    let d (i : ℕ) := ∫ p, boundedCharge E k p ∂x.C.charge.law (v i)
    Summable d ∧ (∑' i, d i) ≤ D := by
  dsimp only
  let d (i : ℕ) := ∫ p, boundedCharge E k p ∂x.C.charge.law (v i)
  have hn (i : ℕ) : 0 ≤ d i := integral_nonneg (boundedCharge_nonneg E k)
  have hb : (∑' i, ENNReal.ofReal (d i)) ≤ ENNReal.ofReal D :=
    (ENNReal.tsum_le_tsum fun i => columnChargeTest_le E k (v i)).trans h
  have hs : Summable d := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs] at hb
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff hD).mp hb⟩

private theorem chargeError_of_tests (E : ℝ) (σ : State x.H) {r : ℝ}
    (h : ∀ k, (σ.read (chargeTest x E k)).re ≤ r^2) :
    chargeError x σ (E, 0) r := by
  let μ := Witness.stateLaw σ x.C.charge
  let f (k : ℕ) (p : Four) := ENNReal.ofReal (boundedCharge E k p)
  have hf (k : ℕ) : Measurable (f k) := (boundedCharge_measurable E k).ennreal_ofReal
  have hm : Monotone f := fun _ _ h p => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h))
  have he (p : Four) : ENNReal.ofReal (chargeWeight E p) = ⨆ k, f k p := by
    refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨k, hk⟩ := exists_nat_ge (chargeWeight E p)
    exact le_iSup_of_le k (by simpa only [f, boundedCharge, min_eq_left hk] using le_rfl)
  unfold chargeError
  rw [Witness.trueCharges]
  change (∫⁻ p, ENNReal.ofReal (chargeWeight E p) ∂μ) ≤ _
  simp_rw [he]
  rw [lintegral_iSup hf hm]
  apply iSup_le
  intro k
  have hr : σ.read (chargeTest x E k) = ↑(∫ p, boundedCharge E k p ∂μ) := by
    rw [chargeTest, Witness.readSpectral _ _ (boundedCharge_borel E k), integral_complex_ofReal]
  rw [show (∫⁻ p, f k p ∂μ) = ENNReal.ofReal ((σ.read (chargeTest x E k)).re) by
        rw [hr, Complex.ofReal_re]
        exact (ofReal_integral_eq_lintegral_ofReal (boundedCharge_integrable E k μ)
          (ae_of_all _ (boundedCharge_nonneg E k))).symm]
  exact ENNReal.ofReal_le_ofReal (h k)

/-- Transfer the two graph budgets on actual signed, flagged columns to
any mixed register input. Separate budgets are allowed for the two flags. -/
theorem flagged_chargeError_of_centeredGraphs {β : Type} [Fintype β] {K : Hilbert}
    {j : ℕ} {t dt r D₀ D₁ : ℝ} {ρ σ : State x.H} {input : State (Register β)}
    (supply : Supply β x.H K) (J : Split x.H (Register (Option β)) K)
    (b : Bool → β → Op x.H)
    (hEnter : ∀ l v, supply.enter l v =
      J.pair (b false l v) (ket none) + J.pair (b true l v) (ket (some l)))
    (hStock : Reduced (waitMap x ((t + physicalS j)*c.length)) ρ supply.stock)
    (hOut : Reduced (supply.output.pull ∘ J.left.pull ∘ waitMap x (c.length*dt)) input σ)
    (h₀ : 0 ≤ D₀) (h₁ : 0 ≤ D₁)
    (hRadius : (Fintype.card β : ℝ) * (D₀ + D₁) ≤ r^2)
    {e m : Bool → β → ℕ → x.H.E}
    (he : ∀ d l i, Graph (trueCenteredEnergy x (c.mass * baseMass j))
      (x.wait (c.length*dt) (b d l (bareColumn ρ j t i))) (e d l i))
    (hm : ∀ d l i, Graph (trueRadialMomentum x)
      (x.wait (c.length*dt) (b d l (bareColumn ρ j t i))) (m d l i))
    (hSq : ∀ d l, (∑' i, ENNReal.ofReal (‖e d l i‖^2 + ‖m d l i‖^2)) ≤
      ENNReal.ofReal (if d then D₁ else D₀)) :
    chargeError x σ (c.mass * baseMass j, 0) r := by
  let E := c.mass * baseMass j
  let W := x.wait (c.length*dt)
  let v (d : Bool) (l : β) (i : ℕ) := W (b d l (bareColumn ρ j t i))
  have hBranch (d : Bool) (l : β) :
      (∑' i, columnChargeSq x E (v d l i)) ≤ ENNReal.ofReal (if d then D₁ else D₀) :=
    (ENNReal.tsum_le_tsum fun i => columnChargeSq_le (he d l i) (hm d l i)).trans (hSq d l)
  apply chargeError_of_tests
  intro k
  let B := chargeTest x E k
  let C := pullOp W B
  let T := supply.output.pull (J.left.pull C)
  have hB (z : x.H.E) : 0 ≤ ev z B := by
    rw [chargeTest_diag]
    exact_mod_cast integral_nonneg (boundedCharge_nonneg E k)
  have hC (z : x.H.E) : ev z C = ev (W z) B := by
    simp only [C, ev, ← Witness.rotationPull, Witness.rotationInner]
  have hT : T.IsPositive :=
    QG.Scalar.Laboratory.PathPeak.channel_positive supply.output
      (QG.Scalar.Laboratory.PathPeak.channel_positive J.left
        ((QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic C).mpr fun z => (hC z).trans_ge (hB _)))
  have hDiag (l : β) : (ev (ket l) T).re ≤ D₀ + D₁ := by
    have hTest₀ := chargeTest_sum_le E k (v false l) h₀ (by simpa using hBranch false l)
    have hTest₁ := chargeTest_sum_le E k (v true l) h₁ (by simpa using hBranch true l)
    let d (flag : Bool) (i : ℕ) := ∫ p, boundedCharge E k p ∂x.C.charge.law (v flag l i)
    change (⟪ket l, supply.output.pull (J.left.pull C) (ket l)⟫_ℂ).re ≤ _
    rw [supply.independent, QG.Scalar.Measurements.Laboratory.bareColumn_read hStock, Density.read]
    have hColumn (i : ℕ) :
        ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
          ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ =
            ((d false i + d true i : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ev (supply.enter l (bareColumn ρ j t i)) (J.left.pull C) = _
      rw [hEnter, QG.Scalar.Measurements.Laboratory.split_twoFlags_inner,
        hC, hC, chargeTest_diag, chargeTest_diag, Complex.ofReal_add]
    change (∑' i, ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
      ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ).re ≤ _
    simp only [hColumn, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hTest₀.1.tsum_add hTest₁.1]
    exact add_le_add hTest₀.2 hTest₁.2
  change (σ.read B).re ≤ _
  rw [hOut]
  exact (QG.Scalar.Measurements.Laboratory.positive_register_read_le input T hT hDiag).trans hRadius

end QG.Scalar.Measurements.Laboratory
