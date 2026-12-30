import QG.Witness.Pointer
import QG.Recognition.Blocks

/-! Volume I · The probability law on the full spectrum of a normal stock. This is a
terminal read: on each event prepare the specified final state. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Classical
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X : Type} [MeasurableSpace X]

def stateLaw (ρ : State H) (S : ScalarModel.Spectral H X) : Measure X :=
  Measure.sum (fun n => S.law (ρ.vec n))

variable (ρ : State H) (S : ScalarModel.Spectral H X)

instance probabilityLaw : IsProbabilityMeasure (stateLaw ρ S) where
  measure_univ := by
    have hm (v) : S.law v Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
      let := S.finite v
      rw [← lawMass S, ofReal_measureReal (measure_ne_top _ _)]
    rw [stateLaw, Measure.sum_apply _ .univ]
    simp only [hm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ρ.trace_one.summable,
      ρ.trace_one.tsum_eq, ENNReal.ofReal_one]

theorem readSpectral {f : X → ℂ} (hf : IsBoundedBorel f) :
    ρ.read (S.bounded f) = ∫ x, f x ∂stateLaw ρ S := by
  have hi := bbInt (stateLaw ρ S) hf
  rw [stateLaw, integral_sum_measure hi]
  exact tsum_congr fun n => boundedDiag S hf (ρ.vec n)

theorem readProjection {D : Set X} (hd : MeasurableSet D) :
    ρ.read (S.P D) = ((stateLaw ρ S).real D : ℂ) := by
  rw [← boundedInd S hd, readSpectral _ _ (indBB hd), indIntegral _ hd]

theorem sameLaw {ρ σ : State H} (h : SameState ρ σ) : stateLaw ρ S = stateLaw σ S := by
  apply finiteMeasureExt
  intro D hd
  apply Complex.ofReal_injective
  rw [← readProjection ρ S hd, ← readProjection σ S hd, h]

theorem trueMean (B : Spectrum H) :
    ρ.mean B = ∫⁻ e, ENNReal.ofReal e ∂stateLaw ρ B := by
  let μ := stateLaw ρ B
  let g := fun (b e : ℝ) => ENNReal.ofReal (clip b e)
  have he (b : ℝ) (hb : 0 ≤ b) :
      ENNReal.ofReal (ρ.read (B.bounded (cost b))).re = ∫⁻ e, g b e ∂μ := by
    rw [readSpectral _ _ (costBB hb)]
    simp only [cost, integral_complex_ofReal, Complex.ofReal_re]
    exact ofReal_integral_eq_lintegral_ofReal (clipInt μ hb) (ae_of_all _ (clipNonneg b))
  change (⨆ b : {r : ℝ // 0 < r}, ENNReal.ofReal (ρ.read (B.bounded (cost b.val))).re) = _
  simp_rw [fun b : {r : ℝ // 0 < r} => he b.val b.property.le]
  have hl (b e : ℝ) : g b e ≤ ENNReal.ofReal e := by
    simp only [g, clip, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_right]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  refine le_antisymm (iSup_le fun b => lintegral_mono (hl b.val)) ?_
  let f := fun n : ℕ => g (n+1 : ℝ)
  have hm (n : ℕ) : Measurable (f n) := by unfold f g clip; fun_prop
  have ho : Monotone f := fun _ _ h _ =>
    ENNReal.ofReal_le_ofReal (max_le_max le_rfl (min_le_min le_rfl
      (add_le_add_left (Nat.cast_le.mpr h) _)))
  apply le_trans _ (iSup_mono' (f := fun n => ∫⁻ e, f n e ∂μ)
    fun n => ⟨⟨(n : ℝ)+1, by positivity⟩, le_rfl⟩)
  rw [← lintegral_iSup hm ho]
  apply lintegral_mono
  intro e
  obtain ⟨n,hn⟩ := exists_nat_gt e
  refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
  exact le_max_of_le_right (le_min le_rfl (by linarith))

theorem idleMean {R : Type} [Countable R] {τ : Density (Idle H R)}
    (h : HasMarginal τ ρ) (B : Spectrum H) :
    jointMean τ B = ∫⁻ e, ENNReal.ofReal e ∂stateLaw ρ B := by
  rw [← trueMean, meanRead]
  exact iSup_congr fun b => by rw [marginalIff.mp h]; rfl

variable (σ : State K)

def terminalEvent (D : Set X) : Operation H K :=
  if hd : MeasurableSet D then
    filterInput (prepare H σ) (S.P D)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact (fromSpectral S).contract hd x)
  else filterInput (prepare H σ) 0 (by simp)

theorem terminalPull {D : Set X} (hd : MeasurableSet D) (T : Op K) :
    (terminalEvent S σ D).pull T = σ.read T • S.P D := by
  rw [terminalEvent, dite_eq_left hd]
  apply operatorDiag
  intro v
  change ⟪v,sandwich (S.P D) (σ.read T • (1 : Op H)) v⟫_ℂ = _
  rw [sandwichEntry, smul_apply, smul_apply, one_apply_eq_self, inner_smul_right,
    inner_smul_right]
  exact congrArg (σ.read T * ·) ((fromSpectral S).self hd v)

variable [StandardBorelSpace X]

def terminalRead : Instrument H K Unit X where
  event _ := terminalEvent S σ
  total _ := by rw [terminalPull S σ .univ, readOne, S.unit, one_smul]
  countable _ D hd hp τ T := by
    simp only [terminalPull S σ (hd _), terminalPull S σ (MeasurableSet.iUnion hd),
      readScale, readProjection τ S (hd _), readProjection τ S (MeasurableSet.iUnion hd)]
    apply HasSum.mul_left
    apply Complex.hasSum_ofReal.mpr
    rw [measureReal_def, measure_iUnion hp hd]
    have hf : (∑' i, stateLaw τ S (D i)) ≠ ⊤ := by
      rw [← measure_iUnion hp hd]
      exact measure_ne_top _ _
    have hs := ENNReal.hasSum_toReal hf
    rw [← ENNReal.tsum_toReal_eq (f := fun i => stateLaw τ S (D i)) (fun _ => measure_ne_top _ _)] at hs
    exact hs
  settings _ _ _ _ := measurable_const

theorem terminalPrints : Prints (terminalRead S σ) () ρ (stateLaw ρ S) := by
  refine ⟨inferInstance, fun D hd => ?_⟩
  simp only [terminalRead, Operation.probability, terminalPull S σ hd, readOne, one_smul,
    readProjection _ _ hd, Complex.ofReal_re]

end QG.Witness
