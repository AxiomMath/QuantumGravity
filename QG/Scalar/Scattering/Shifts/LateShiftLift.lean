import QG.Scalar.Scattering.Shifts.FieldShiftError
import QG.Scalar.Scattering.DatedPackets.DatedLowerLinear
import QG.Scalar.Scattering.LateTime.Angles.LateRowApprox

/-! Return chart operators to the physical lower-clock cut and compare their
skew lift with the time-zero gated hard shift. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift Canonical.LogMass

open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private FieldChart.coordLp FieldChart.coordLp_norm_sq from QG.Scalar.Scattering.Shifts.FieldChart
open private lowerClock_cut_count from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private datedLower_shift_finiteCount from QG.Scalar.Scattering.DatedPackets.DatedLowerLinear

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

private local instance : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

private local instance : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

variable {c : Constants} {x : Realized c}

/-- Return a chart operator through its two raw Cartesian columns and cuts. -/
def lateSpatialOp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {m l : ℕ}
    (ϑ : Cutoff) (B : ℝ) (J n : ℕ) (b : Spins n)
    (d : FieldChart μ m) (f : FieldChart ν l) (s : Spins (2+m)) (a : Spins (2+l))
    (T : Lp ℂ 2 ((fieldChartBase n).prod μ) →L[ℂ] Lp ℂ 2 ((fieldChartBase n).prod ν)) :
    Op x.H :=
  (LowerClock.cut x B J).adjoint.comp
    ((lowerClock_rawColumn ϑ l n b a).adjoint.comp
      ((f.coord c n).adjoint.comp
        (T.comp ((d.coord c n).comp
          ((lowerClock_rawColumn ϑ m n b s).comp (LowerClock.cut x B J))))))

theorem lateSpatialOp_adjoint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {m l : ℕ}
    (ϑ : Cutoff) (B : ℝ) (J n : ℕ) (b : Spins n)
    (d : FieldChart μ m) (f : FieldChart ν l) (s : Spins (2+m)) (a : Spins (2+l))
    (T : Lp ℂ 2 ((fieldChartBase n).prod μ) →L[ℂ] Lp ℂ 2 ((fieldChartBase n).prod ν)) :
    (lateSpatialOp (x := x) ϑ B J n b d f s a T).adjoint =
      lateSpatialOp ϑ B J n b f d a s T.adjoint := by
  simp only [lateSpatialOp, adjoint_comp, adjoint_adjoint]
  rfl

private theorem lateSpatialOp_inner {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {m l : ℕ}
    (ϑ : Cutoff) (B : ℝ) (J n : ℕ) (b : Spins n)
    (d : FieldChart μ m) (f : FieldChart ν l) (s : Spins (2+m)) (a : Spins (2+l))
    (T : Lp ℂ 2 ((fieldChartBase n).prod μ) →L[ℂ] Lp ℂ 2 ((fieldChartBase n).prod ν))
    (u v : x.H.E) :
    ⟪v, lateSpatialOp ϑ B J n b d f s a T u⟫_ℂ =
      ⟪f.coord c n (lowerClock_rawColumn ϑ l n b a (LowerClock.cut x B J v)),
        T (d.coord c n (lowerClock_rawColumn ϑ m n b s (LowerClock.cut x B J u)))⟫_ℂ := by
  simp only [lateSpatialOp, comp_apply, adjoint_inner_right]

private abbrev LateShiftChartOp (n : ℕ) :=
    Lp ℂ 2 ((fieldChartBase n).prod sampleMeasure) →L[ℂ]
      Lp ℂ 2 ((fieldChartBase n).prod hardShiftOutgoingFibreMeasure)

private def lateShiftSum (J : ℕ) (z : ℕ → ℂ) (w : ℂ)
    (V : ∀ n, Spins n → Spins 3 → Fin 2 → Spins 2 → Op x.H) : Op x.H :=
  ∑ n ∈ Finset.range (J-2), z n • ∑ b, w • ∑ a, ∑ i, ∑ s, V n b a i s

/-- Lift a family of incoming-to-outgoing chart operators through count J. -/
def lateShiftLift (ϑ : Cutoff) (B : ℝ) (J : ℕ)
    (T : ∀ n, Fin 2 → Spins 3 → Spins 2 → LateShiftChartOp n) : Op x.H :=
  lateShiftSum (x := x) J (fun n => (RadialForms.coefficient 2 3 n : ℂ))
    ((Real.sqrt 3 : ℂ) * (↑(((2 * Real.pi)^4)⁻¹ : ℝ) : ℂ))
    (fun n b a i s => lateSpatialOp ϑ B J n b fieldShiftIn fieldShiftOut s a (T n i a s))

private theorem lateShiftLift_count (ϑ : Cutoff) (B : ℝ) (J : ℕ)
    (T : ∀ n, Fin 2 → Spins 3 → Spins 2 → LateShiftChartOp n) (u : x.H.E) :
    finiteCount x J (lateShiftLift ϑ B J T u) ∧
      finiteCount x J ((lateShiftLift ϑ B J T).adjoint u) := by
  have hcut (v : x.H.E) := lowerClock_cut_count B J v
  constructor
  · simp only [finiteCount, lateShiftLift, lateShiftSum, sum_apply, smul_apply, map_sum, map_smul,
      lateSpatialOp, comp_apply, lowerClock_cut_adjoint]
    simp only [finiteCount] at hcut
    simp only [hcut]
  · simp only [finiteCount, lateShiftLift, lateShiftSum, map_sum, map_smulₛₗ, sum_apply, smul_apply,
      lateSpatialOp_adjoint]
    simp only [lateSpatialOp, comp_apply, lowerClock_cut_adjoint]
    simp only [finiteCount] at hcut
    simp only [hcut, RingHom.id_apply]

private theorem lateShift_chart_norm {X : Type} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {m : ℕ} (d : FieldChart μ m) (ϑ : Cutoff) (n : ℕ) (b : Spins n)
    (a : Spins (2+m)) (u : x.H.E) :
    ‖d.coord c n (lowerClock_rawColumn ϑ m n b a u)‖ ≤ (2 * Real.pi)^2 * ‖u‖ := by
  let v := lowerClock_rawColumn ϑ m n b a u
  have hv : ‖d.coord c n v‖ = (2 * Real.pi)^2 * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖FieldChart.coordLp d c n v‖ ^ 2 = _
    rw [FieldChart.coordLp_norm_sq d c n v]
    ring
  rw [hv]
  exact mul_le_mul_of_nonneg_left (lateRawColumn_le ϑ m n b a u) (by positivity)

private theorem lateShiftSlab_chart_error {B ε δ : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hε : 0 < ε) (hεm : ε ≤ c.mass) (ϑ : Cutoff) (n : ℕ) (b : Spins n)
    (T : Fin 2 → Spins 3 → Spins 2 → LateShiftChartOp n)
    (hT : ∀ i a s, ‖T i a s - (fieldShiftKernel_bound hB hb hε hεm n i a s).operator‖ ≤ δ)
    (hδ : 0 ≤ δ) (u v : x.H.E) :
    ‖((Real.sqrt 3 : ℂ) * (↑(((2 * Real.pi)^4)⁻¹ : ℝ) : ℂ)) *
        (∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2,
          ⟪fieldShiftOut.coord c n (lowerClock_rawColumn ϑ 1 n b a v),
            T i a s (fieldShiftIn.coord c n (lowerClock_rawColumn ϑ 0 n b s u))⟫_ℂ) -
        fieldShiftSlab hB hb hε hεm ϑ n b u v‖ ≤
      (Real.sqrt 3 * Fintype.card (Spins 3) * Fintype.card (Fin 2) * Fintype.card (Spins 2)) *
        δ * ‖u‖ * ‖v‖ := by
  let P (s : Spins 2) := fieldShiftIn.coord c n (lowerClock_rawColumn ϑ 0 n b s u)
  let Q (a : Spins 3) := fieldShiftOut.coord c n (lowerClock_rawColumn ϑ 1 n b a v)
  let S (i : Fin 2) (a : Spins 3) (s : Spins 2) :=
    (fieldShiftKernel_bound hB hb hε hεm n i a s).operator
  let R := (2 * Real.pi)^4
  have hR : 0 < R := by dsimp only [R]; positivity
  have hEntry (a : Spins 3) (i : Fin 2) (s : Spins 2) :
      ‖⟪Q a, (T i a s - S i a s) (P s)⟫_ℂ‖ ≤ R * δ * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖Q a‖ * (‖T i a s - S i a s‖ * ‖P s‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((T i a s - S i a s).le_opNorm _) (norm_nonneg _))
      _ ≤ ((2 * Real.pi)^2 * ‖v‖) * (δ * ((2 * Real.pi)^2 * ‖u‖)) :=
        mul_le_mul (lateShift_chart_norm fieldShiftOut ϑ n b a v)
          (mul_le_mul (hT i a s) (lateShift_chart_norm fieldShiftIn ϑ n b s u)
            (norm_nonneg _) hδ) (by positivity) (by positivity)
      _ = R * δ * ‖u‖ * ‖v‖ := by dsimp only [R]; ring
  let k := (Real.sqrt 3 : ℂ) * (↑(R⁻¹ : ℝ) : ℂ)
  change ‖k * (∑ a, ∑ i, ∑ s, ⟪Q a, T i a s (P s)⟫_ℂ) -
    k * (∑ a, ∑ i, ∑ s, ⟪Q a, S i a s (P s)⟫_ℂ)‖ ≤ _
  rw [← mul_sub, norm_mul]
  simp only [← Finset.sum_sub_distrib, ← inner_sub_right, ← sub_apply]
  have hk : ‖k‖ = Real.sqrt 3 * R⁻¹ := by
    simp only [k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  calc
    _ ≤ ‖k‖ * (∑ _a : Spins 3, ∑ _i : Fin 2, ∑ _s : Spins 2, R * δ * ‖u‖ * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => hEntry a i s)
    _ = _ := by
      simp only [hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hR.ne']

private theorem lateShift_section_sqrt (c : Constants) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (hardShiftSectionPrice c ε).toReal =
      Real.sqrt (16 * (|c.vertex|^2 * (hardShiftSchurConstant c).toReal)) * Real.sqrt ε := by
  rw [hardShiftSectionPrice, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hε]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← mul_assoc (|c.vertex|^2), ← mul_assoc, Real.sqrt_mul (by positivity)]

private theorem lateShiftLift_inner_error (c : Constants) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} {B ε δ : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
      (hε : 0 < ε) (hεm : ε ≤ c.mass) (ϑ : Cutoff)
      (T : ∀ n, Fin 2 → Spins 3 → Spins 2 → LateShiftChartOp n),
      0 ≤ δ →
      (∀ n ∈ Finset.range (J-2), ∀ i a s,
        ‖T n i a s - (fieldShiftKernel_bound hB hb hε hεm n i a s).operator‖ ≤ δ) →
      ∀ (u v : x.H.E), finiteCount x J v →
        ‖⟪v, hardShiftGatedRaising hB hb u⟫_ℂ - ⟪v, lateShiftLift ϑ B J T u⟫_ℂ‖ ≤
          C * (Real.sqrt ε + δ) * ‖u‖ * ‖v‖ := by
  let F := Real.sqrt 3 * Fintype.card (Spins 3) * Fintype.card (Fin 2) * Fintype.card (Spins 2)
  let G := Real.sqrt 3 * Fintype.card (Spins 3) *
    Real.sqrt (16 * (|c.vertex|^2 * (hardShiftSchurConstant c).toReal))
  let W := ∑ n ∈ Finset.range (J-2), RadialForms.coefficient 2 3 n * Fintype.card (Spins n)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hw (n : ℕ) : 0 ≤ RadialForms.coefficient 2 3 n := by
    unfold RadialForms.coefficient
    positivity
  have hW : 0 ≤ W := Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (by positivity)
  refine ⟨W * (F + G), by positivity, ?_⟩
  intro x B ε δ hB hb hε hεm ϑ T hδ hT u v hv
  let P := LowerClock.cut x B J
  let k := (Real.sqrt 3 : ℂ) * (↑(((2 * Real.pi)^4)⁻¹ : ℝ) : ℂ)
  let M (n : ℕ) (b : Spins n) : ℂ :=
    k * ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2,
      ⟪fieldShiftOut.coord c n (lowerClock_rawColumn ϑ 1 n b a (P v)),
        T n i a s (fieldShiftIn.coord c n (lowerClock_rawColumn ϑ 0 n b s (P u)))⟫_ℂ
  let L (n : ℕ) (b : Spins n) : ℂ :=
    ∫ q : Shell n, LowerClock.shiftPair (hardShiftData c hB hb)
      (spectator x (P u) q b) (spectator x (P v) q b)
  have hEntry (n : ℕ) (hn : n ∈ Finset.range (J-2)) (b : Spins n) :
      ‖L n b - M n b‖ ≤ (F + G) * (Real.sqrt ε + δ) * ‖u‖ * ‖v‖ := by
    let A := fieldShiftSlab hB hb hε hεm ϑ n b (P u) (P v)
    have hM : ‖M n b - A‖ ≤ F * δ * ‖P u‖ * ‖P v‖ :=
      lateShiftSlab_chart_error hB hb hε hεm ϑ n b (T n) (hT n hn) hδ (P u) (P v)
    have hL : ‖A - L n b‖ ≤ G * Real.sqrt ε * ‖P u‖ * ‖P v‖ := by
      have h := fieldShiftError hB hb hε hεm ϑ n b (P u) (P v)
      rw [lateShift_section_sqrt c hε.le, ← mul_assoc] at h
      exact h
    rw [norm_sub_rev]
    calc
      _ ≤ ‖M n b - A‖ + ‖A - L n b‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (M n b - A) (A - L n b)
      _ ≤ F * δ * ‖P u‖ * ‖P v‖ + G * Real.sqrt ε * ‖P u‖ * ‖P v‖ := add_le_add hM hL
      _ = (F * δ + G * Real.sqrt ε) * ‖P u‖ * ‖P v‖ := by ring
      _ ≤ (F + G) * (Real.sqrt ε + δ) * ‖u‖ * ‖v‖ := by
        have he : F * δ + G * Real.sqrt ε ≤ (F + G) * (Real.sqrt ε + δ) := by
          nlinarith only [mul_nonneg hF (Real.sqrt_nonneg ε), mul_nonneg hG hδ]
        gcongr
        · exact lowerClock_cut_contract B J u
        · exact lowerClock_cut_contract B J v
  have hLift : ⟪v, lateShiftLift ϑ B J T u⟫_ℂ =
      ∑ n ∈ Finset.range (J-2), (RadialForms.coefficient 2 3 n : ℂ) * ∑ b, M n b := by
    simp only [lateShiftLift, lateShiftSum, sum_apply, smul_apply, inner_sum, inner_smul_right,
      lateSpatialOp_inner, M, P, k]
  rw [hardShiftGatedRaising_entry hB hb u v hv, hLift]
  change ‖(∑ n ∈ Finset.range (J-2), (RadialForms.coefficient 2 3 n : ℂ) * ∑ b, L n b) -
    (∑ n ∈ Finset.range (J-2), (RadialForms.coefficient 2 3 n : ℂ) * ∑ b, M n b)‖ ≤ _
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ n ∈ Finset.range (J-2), RadialForms.coefficient 2 3 n *
        (Fintype.card (Spins n) * ((F + G) * (Real.sqrt ε + δ) * ‖u‖ * ‖v‖)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n)]
      apply mul_le_mul_of_nonneg_left _ (hw n)
      refine (norm_sum_le _ _).trans ?_
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (Spins n))) => hEntry n hn b)
    _ = _ := by simp only [W, Finset.sum_mul, mul_assoc]

/-- Uniform skew-lift error on vectors supported through count N, using the
same count-N+1 cut in the forward and adjoint orientations. -/
theorem late_shift_lift_error (c : Constants) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} {B ε δ : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
      (hε : 0 < ε) (hεm : ε ≤ c.mass) (ϑ : Cutoff)
      (T : ∀ n, Fin 2 → Spins 3 → Spins 2 → LateShiftChartOp n),
      0 ≤ δ →
      (∀ n ∈ Finset.range (N+1-2), ∀ i a s,
        ‖T n i a s - (fieldShiftKernel_bound hB hb hε hεm n i a s).operator‖ ≤ δ) →
      ∀ (u : x.H.E), finiteCount x N u →
        ‖hardShiftGatedSkew hB hb u -
          (lateShiftLift ϑ B (N+1) T - (lateShiftLift ϑ B (N+1) T).adjoint : Op x.H) u‖ ≤
          C * (Real.sqrt ε + δ) * ‖u‖ := by
  obtain ⟨C, hC, hPair⟩ := lateShiftLift_inner_error c (N+1)
  refine ⟨2 * C, by positivity, ?_⟩
  intro x B ε δ hB hb hε hεm ϑ T hδ hT u hu
  let R : Op x.H := hardShiftGatedRaising hB hb
  let S : Op x.H := lateShiftLift ϑ B (N+1) T
  let D := hardShiftGatedSkew hB hb u - (S - S.adjoint : Op x.H) u
  change ‖D‖ ≤ _
  by_cases hD₀ : D = 0
  · rw [hD₀, norm_zero]
    positivity
  have hu' := finiteCount_mono (Nat.le_succ N) hu
  have hRun : finiteCount x (N+1) (hardShiftGatedSkew hB hb u) := by
    simpa only [delayFreeConjugate_apply, neg_zero, lowerClock_free_zero, one_apply_eq_self] using
      datedLower_shift_finiteCount hB hb hu 0
  obtain ⟨hS, hSa⟩ := lateShiftLift_count ϑ B (N+1) T u
  have hD : finiteCount x (N+1) D := by
    unfold finiteCount at hRun hS hSa ⊢
    simp only [D, sub_apply, map_sub, hRun, hS, hSa, S]
  have hForward : ‖⟪D, R u⟫_ℂ - ⟪D, S u⟫_ℂ‖ ≤
      C * (Real.sqrt ε + δ) * ‖u‖ * ‖D‖ :=
    hPair hB hb hε hεm ϑ T hδ hT u D hD
  have hReverse : ‖⟪u, R D⟫_ℂ - ⟪u, S D⟫_ℂ‖ ≤
      C * (Real.sqrt ε + δ) * ‖D‖ * ‖u‖ :=
    hPair hB hb hε hεm ϑ T hδ hT D u hu'
  have hInner : ⟪D, D⟫_ℂ =
      (⟪D, R u⟫_ℂ - ⟪D, S u⟫_ℂ) - conj (⟪u, R D⟫_ℂ - ⟪u, S D⟫_ℂ) := by
    change ⟪D, (R - R.adjoint : Op x.H) u - (S - S.adjoint : Op x.H) u⟫_ℂ = _
    simp only [sub_apply, inner_sub_right, adjoint_inner_right, map_sub]
    rw [inner_conj_symm (R D) u, inner_conj_symm (S D) u]
    abel
  have hNorm : ‖⟪D, D⟫_ℂ‖ = ‖D‖ * ‖D‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two]
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hD₀)).mp
  calc
    ‖D‖ * ‖D‖ = ‖⟪D, D⟫_ℂ‖ := hNorm.symm
    _ ≤ ‖⟪D, R u⟫_ℂ - ⟪D, S u⟫_ℂ‖ + ‖⟪u, R D⟫_ℂ - ⟪u, S D⟫_ℂ‖ := by
      rw [hInner]
      exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_conj])
    _ ≤ C * (Real.sqrt ε + δ) * ‖u‖ * ‖D‖ +
        C * (Real.sqrt ε + δ) * ‖D‖ * ‖u‖ := add_le_add hForward hReverse
    _ = _ := by ring

end QG.Scalar.Scattering
