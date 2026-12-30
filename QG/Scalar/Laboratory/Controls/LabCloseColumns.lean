import QG.Scalar.Laboratory.Dials.LabLowWaitContinuous
import QG.Scalar.Laboratory.Controls.LabPositionPacket
import QG.Canonical.Passage

/-! Physical position integration for the two actual Timing.follows
columns and the signed wait through an opening row. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Forty Envelopes packet centres side bandSlot Means Step
  Program Pilot Dials Opening Compared pilotShift terminal window)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

private theorem labPacket_continuous (E : Envelopes) (j : ℕ) : Continuous (packet E j) := by
  unfold packet
  apply continuous_finsetProd
  intro i _
  have hi : Continuous (fun X : Forty => X i) := continuous_apply i
  have hF := ((E.smooth i).1 0).continuous.comp
    ((hi.sub (continuous_const (y := centres i))).const_smul E.ξ⁻¹ :
      Continuous (fun X : Forty => E.ξ⁻¹ • (X i - centres i)))
  have hEval : Continuous (fun X : Forty => X i 2) := (PiLp.continuous_apply 2 _ 2).comp hi
  have hPhase : Continuous (fun X : Forty => physicalS j * side i * bandSlot j i * X i 2) :=
    continuous_const.mul hEval
  have hc : Continuous (fun t : ℝ => cis t) :=
    Complex.continuous_exp.comp ((continuous_const (y := Complex.I)).mul Complex.continuous_ofReal)
  exact (continuous_const.mul hF).mul (hc.comp hPhase)

private theorem labPacket_memLp (E : Envelopes) (j : ℕ) :
    MemLp (packet E j) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (labPacket_continuous E j).aestronglyMeasurable).mpr
    (LabTriangle.PositionPacket.density_integrable E j)

private theorem labCloseColumns_of_weighted
    (U : StockBand A j ε) (v : ℕ → x.H.E) (f : ℕ → Forty → x.H.E)
    (hf : ∀ i, Continuous (f i)) (hBound : ∀ i, ∃ d : ℝ, 0 ≤ d ∧ ∀ X, ‖f i X‖ ≤ d)
    (hCost : (∑' i, ∫⁻ X, ENNReal.ofReal
      (‖packet U.E j X‖ ^ 2 * ‖f i X - v i‖ ^ 2)) ≤ ENNReal.ofReal (ε^2)) :
    closeColumns U (fun i X => packet U.E j X • f i X) v := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨d, hd, h⟩ := hBound i
    have hdom : MemLp (fun X => ‖packet U.E j X‖ * d) 2 volume :=
      (labPacket_memLp U.E j).norm.mul_const d
    apply hdom.of_le
      (((labPacket_continuous U.E j).smul (hf i)).aestronglyMeasurable)
    exact ae_of_all _ fun X => by
      change ‖packet U.E j X • f i X‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hd)]
      exact mul_le_mul_of_nonneg_left (h X) (norm_nonneg _)
  · simpa only [← smul_sub, norm_smul, mul_pow] using hCost

/-- A signed native wait after a bounded opening propagates the incoming
error, the discrepancy at the opening, and the reached wait error. -/
theorem labLowWait_after_opening (U : StockBand A j ε) (X : Forty) (a : ℝ)
    (R : Op x.H) (init pre reached target : x.H.E) :
    ‖lowWait U X a (R init) - target‖ ≤
      ‖R‖ * ‖init - pre‖ + ‖R pre - reached‖ + ‖lowWait U X a reached - target‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub
    (lowWait U X a (R init)) (lowWait U X a reached) target
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (R init) (R pre) reached
  rw [← map_sub, labLowWait_norm] at h₁
  rw [← map_sub R] at h₂
  exact h₁.trans (add_le_add (h₂.trans (add_le_add (R.le_opNorm _) le_rfl)) le_rfl)

private theorem labWeighted_column_le (E : Envelopes) (j : ℕ) (u : Forty → x.H.E)
    (v : x.H.E) (d e : ℝ) (hd : ∀ X, ‖u X‖ ≤ d) (he : ‖v‖ ≤ e) :
    ∫⁻ X, ENNReal.ofReal (‖packet E j X‖ ^ 2 * ‖u X - v‖ ^ 2) ≤
      ENNReal.ofReal (2 * (d ^ 2 + e ^ 2)) := by
  let mass (X : Forty) := ENNReal.ofReal (‖packet E j X‖ ^ 2)
  have hm : Measurable mass := ((labPacket_continuous E j).norm.pow 2).measurable.ennreal_ofReal
  have hMass : (∫⁻ X, mass X) = 1 := by
    dsimp [mass]
    rw [← ofReal_integral_eq_lintegral_ofReal (LabTriangle.PositionPacket.density_integrable E j)
      (ae_of_all _ fun X => sq_nonneg ‖packet E j X‖), LabTriangle.PositionPacket.normalized,
      ENNReal.ofReal_one]
  have hD (X : Forty) : ‖u X - v‖ ≤ d + e :=
    (norm_sub_le _ _).trans (add_le_add (hd X) he)
  let M := 2 * (d ^ 2 + e ^ 2)
  calc
    _ ≤ ∫⁻ X, mass X * ENNReal.ofReal M := by
      apply lintegral_mono
      intro X
      change ENNReal.ofReal (‖packet E j X‖ ^ 2 * ‖u X - v‖ ^ 2) ≤
        ENNReal.ofReal (‖packet E j X‖ ^ 2) * ENNReal.ofReal M
      rw [← ENNReal.ofReal_mul (sq_nonneg ‖packet E j X‖)]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hD X) 2).trans (by dsimp [M]; nlinarith [sq_nonneg (d-e)])
    _ = _ := by rw [lintegral_mul_const _ hm, hMass, one_mul]

/-- A finite head chosen from two square-summable upper envelopes controls
the full physical position-weighted error on the omitted columns. The
head is uniform over every admissible pair of actual and ideal columns. -/
theorem labWeighted_tail_small (E : Envelopes) (j : ℕ)
    (d e : ℕ → ℝ) (hd : Summable (fun i => d i ^ 2)) (he : Summable (fun i => e i ^ 2))
    {η : ℝ} (hη : 0 < η) :
    ∃ I : Finset ℕ, ∀ (u : ℕ → Forty → x.H.E) (v : ℕ → x.H.E),
      (∀ i X, ‖u i X‖ ≤ d i) → (∀ i, ‖v i‖ ≤ e i) →
      (∑' i : {i // i ∉ I}, ∫⁻ X, ENNReal.ofReal
        (‖packet E j X‖ ^ 2 * ‖u i X - v i‖ ^ 2)) < ENNReal.ofReal η := by
  let g (i : ℕ) := 2 * (d i ^ 2 + e i ^ 2)
  let f (i : ℕ) := ENNReal.ofReal (g i)
  have hg : Summable g := (hd.add he).mul_left _
  have hf : (∑' i, f i) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by dsimp [g]; positivity) hg]
    exact ENNReal.ofReal_ne_top
  have hSmall : ∀ᶠ I : Finset ℕ in atTop,
      (∑' i : {i // i ∉ I}, f i) < ENNReal.ofReal η :=
    (ENNReal.tendsto_tsum_compl_atTop_zero hf).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨I, hI⟩ := hSmall.exists
  refine ⟨I, fun u v hu hv => lt_of_le_of_lt ?_ hI⟩
  exact ENNReal.tsum_le_tsum fun i => labWeighted_column_le E j (u i) (v i) (d i) (e i) (hu i) (hv i)

variable [Fintype ι]
  {y : Means ι} {g : List (Step ι)} {dates : List (ℝ × ℝ)}
  {L : Pilot ι} {W : Dials A L} {o : Opening A} {n : ℕ} {tag : ℤ} {t : ℝ}

/-- The original follows clause uses the normalized physical packet
with the very same preceding and opened low waits at all required
dates. Its MemLp fields follow for the installed triangle. The two
hypotheses are the weighted position errors on the unmodulated columns. -/
theorem labFollows_of_weighted (U : StockBand A j ε) (hB : U.B = LabTriangle.triangle)
    {C : Circle U.D (physicalS j) ε y g dates} (P : Trajectory C)
    (s : Program) (τ σ : State x.H)
    (E : Compared U.D o W n (physicalS j) tag t)
    (hPre : ∀ a ∈ Icc (-(physicalS j)) t,
      let u (i : ℕ) := liftPacket U.modes C (.inl s) a
        (fun θ => P.U θ a (pilotShift A y (σ.vec i)))
      (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 *
        ‖lowWait U X (a+physicalS j) (τ.vec i) - u i‖ ^ 2)) ≤ ENNReal.ofReal (ε^2))
    (hPost : ∀ l f, ∀ a ∈ Icc t (terminal s (physicalS j) n .second + window (physicalS j) n),
      let u (i : ℕ) := liftPacket U.modes C (.inl s) a (fun θ =>
        P.U θ a ((P.U θ t).symm (E.row l f (P.U θ t (pilotShift A y (σ.vec i))))))
      (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 *
        ‖lowWait U X (a-t) (E.row l f (lowWait U X (t+physicalS j) (τ.vec i))) -
          u i‖ ^ 2)) ≤ ENNReal.ofReal (ε^2)) :
    follows U P s τ σ E := by
  constructor
  · intro a ha
    exact labCloseColumns_of_weighted U _
      (fun i X => lowWait U X (a+physicalS j) (τ.vec i))
      (fun i => LabTriangle.labLowWait_continuous_of_triangle U hB _ continuous_const)
      (fun i => ⟨‖τ.vec i‖, norm_nonneg _, fun X => (labLowWait_norm U X _ _).le⟩)
      (hPre a ha)
  · intro l f a ha
    let R := E.row l f
    have hc (i : ℕ) := LabTriangle.labLowWait_continuous_of_triangle U hB
      (t+physicalS j) (v := fun _ => τ.vec i) continuous_const
    have hf (i : ℕ) : Continuous (fun X => lowWait U X (a-t)
        (R (lowWait U X (t+physicalS j) (τ.vec i)))) :=
      LabTriangle.labLowWait_continuous_of_triangle U hB _ (R.continuous.comp (hc i))
    have hb (i : ℕ) : ∃ d : ℝ, 0 ≤ d ∧ ∀ X,
        ‖lowWait U X (a-t) (R (lowWait U X (t+physicalS j) (τ.vec i)))‖ ≤ d := by
      refine ⟨‖R‖ * ‖τ.vec i‖, by positivity, fun X => ?_⟩
      rw [labLowWait_norm]
      exact (R.le_opNorm _).trans_eq (congrArg (‖R‖ * ·) (labLowWait_norm U X _ _))
    have h := labCloseColumns_of_weighted U _ _ hf hb (hPost l f a ha)
    unfold lowColumn
    simp only [map_smul]
    exact h

end QG.Scalar.Laboratory
