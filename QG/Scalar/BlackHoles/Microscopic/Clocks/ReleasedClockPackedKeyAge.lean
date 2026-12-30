import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveFibres

/-! The original signed coefficient measure and its positive key–age chart. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Coordinates Keys coefficientMeasure label)
open PhysicalClockMateCuts (Coefficients)
open PhysicalClockAngularActions (FibreAction)
open private ageBranch ageBranch_measurable recorded recorded_measurable maskValue_ae
  positiveEvent positiveEvent_measurable from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private branchEmbedding from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibrePlacement
open private packedPositiveMask packed_eq_of_branches from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreActions
open private enorm_Lp_sq enorm_lp_sq norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

/-- The original key sum with the physical coefficient Hilbert space
on each copy of the literal late-age measure. -/
abbrev PackedKeyAgeBundle (B : QG.Canonical.BH.System w f J F) (j : ℕ) :=
  lp (fun _ : Keys B j => Lp x.H.E 2 (lateAgeMeasure B j)) 2

private theorem branch_le (s : Bool) (k : Keys B j) :
    (lateAgeMeasure B j).map (ageBranch B j (s,k)) ≤ coefficientMeasure B j :=
  Measure.le_sum (fun p : Bool × Keys B j => (lateAgeMeasure B j).map (ageBranch B j p)) (s,k)

private theorem pull_branch {b d : Coordinates B j → x.H.E}
    (h : b =ᵐ[coefficientMeasure B j] d) (s : Bool) (k : Keys B j) :
    (fun u => b (ageBranch B j (s,k) u)) =ᵐ[lateAgeMeasure B j]
      fun u => d (ageBranch B j (s,k) u) :=
  (branchEmbedding (s,k)).ae_map_iff.mp (h.filter_mono (ae_mono (branch_le s k)))

private theorem packed_false_ae (b : PackedPositive B j) (k : Keys B j) :
    ∀ᵐ u ∂lateAgeMeasure B j, b.val (ageBranch B j (false,k) u) = 0 := by
  have h := pull_branch
    (maskValue_ae b.val (recorded_measurable B j positiveEvent_measurable)) false k
  filter_upwards [h] with u hu
  change packedPositiveMask B j b.val (ageBranch B j (false,k) u) =
    (recorded B j ⁻¹' positiveEvent).indicator b.val (ageBranch B j (false,k) u) at hu
  rw [(mem_packedPositive _).mp b.property] at hu
  rw [hu, indicator_of_notMem]
  change false ≠ true
  decide

private theorem packedPositive_of_false_ae (b : Coefficients B j)
    (h : ∀ k : Keys B j, ∀ᵐ u ∂lateAgeMeasure B j, b (ageBranch B j (false,k) u) = 0) :
    b ∈ PackedPositive B j := by
  apply (mem_packedPositive b).mpr
  apply packed_eq_of_branches
  intro s k
  have hr := pull_branch
    (maskValue_ae b (recorded_measurable B j positiveEvent_measurable)) s k
  filter_upwards [hr, h k] with u he hz
  change packedPositiveMask B j b (ageBranch B j (s,k) u) =
    (recorded B j ⁻¹' positiveEvent).indicator b (ageBranch B j (s,k) u) at he
  rw [he]
  cases s
  · rw [indicator_of_notMem]
    · exact hz.symm
    · change false ≠ true
      decide
  · exact indicator_of_mem (show ageBranch B j (true,k) u ∈ recorded B j ⁻¹' positiveEvent from rfl) _

private theorem mass_by_branch {g : Coordinates B j → x.H.E}
    (hg : AEStronglyMeasurable g (coefficientMeasure B j)) :
    (∫⁻ p, ‖g p‖ₑ ^ (2 : ℕ) ∂coefficientMeasure B j) =
      (∑' k : Keys B j, ∫⁻ u, ‖g (ageBranch B j (false,k) u)‖ₑ ^ (2 : ℕ) ∂lateAgeMeasure B j) +
      ∑' k : Keys B j, ∫⁻ u, ‖g (ageBranch B j (true,k) u)‖ₑ ^ (2 : ℕ) ∂lateAgeMeasure B j := by
  rw [coefficientMeasure, lintegral_sum_measure]
  calc
    _ = ∑' sk : Bool × Keys B j, ∫⁻ u, ‖g (ageBranch B j sk u)‖ₑ ^ (2 : ℕ) ∂lateAgeMeasure B j := by
      apply tsum_congr
      rintro ⟨s,k⟩
      exact lintegral_map' ((hg.mono_measure (branch_le s k)).enorm.pow_const _)
        (ageBranch_measurable B j (s,k)).aemeasurable
    _ = _ := by rw [ENNReal.tsum_prod', tsum_fintype, Fintype.sum_bool, add_comm]

private theorem memLp_positiveBranch (b : Coefficients B j) (k : Keys B j) :
    MemLp (fun u => b (ageBranch B j (true,k) u)) 2 (lateAgeMeasure B j) :=
  ((Lp.memLp b).mono_measure (branch_le true k)).comp_of_map
    (ageBranch_measurable B j (true,k)).aemeasurable

private def positiveBranch (b : Coefficients B j) (k : Keys B j) :
    Lp x.H.E 2 (lateAgeMeasure B j) :=
  (memLp_positiveBranch b k).toLp _

private theorem positiveBranch_ae (b : Coefficients B j) (k : Keys B j) :
    positiveBranch b k =ᵐ[lateAgeMeasure B j] fun u => b (ageBranch B j (true,k) u) :=
  (memLp_positiveBranch b k).coeFn_toLp

private theorem positiveBranch_mass (b : PackedPositive B j) :
    (∑' k : Keys B j, ‖positiveBranch b.val k‖ₑ ^ (2 : ℕ)) = ‖b.val‖ₑ ^ (2 : ℕ) := by
  rw [enorm_Lp_sq b.val, mass_by_branch (Lp.aestronglyMeasurable b.val)]
  have hz (k : Keys B j) :
      (∫⁻ u, ‖b.val (ageBranch B j (false,k) u)‖ₑ ^ (2 : ℕ) ∂lateAgeMeasure B j) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero ((packed_false_ae b k).mono (fun u hu => by simp [hu]))
  simp only [hz, tsum_zero, zero_add]
  apply tsum_congr
  intro k
  rw [enorm_Lp_sq]
  exact lintegral_congr_ae ((positiveBranch_ae b.val k).mono (fun _ hu => congrArg (fun z : x.H.E => ‖z‖ₑ ^ (2 : ℕ)) hu))

private theorem positiveBranch_hasSum (b : PackedPositive B j) :
    HasSum (fun k : Keys B j => ‖positiveBranch b.val k‖ ^ 2) (‖b.val‖ ^ 2) := by
  have h := positiveBranch_mass b
  have ht : (∑' k : Keys B j, ‖positiveBranch b.val k‖ₑ ^ (2 : ℕ)) ≠ ∞ := by rw [h]; simp
  have hs := ENNReal.hasSum_toReal (f := fun k => ‖positiveBranch b.val k‖ₑ ^ (2 : ℕ)) ht
  rw [← ENNReal.tsum_toReal_eq (fun _ => by simp), h] at hs
  simpa only [ENNReal.toReal_pow, toReal_enorm] using hs

private def packedToKeys : PackedPositive B j →ₗᵢ[ℂ] PackedKeyAgeBundle B j where
  toFun b := ⟨positiveBranch b.val, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
      (positiveBranch_hasSum b).summable)⟩
  map_add' b d := by
    apply lp.ext
    funext k
    apply Lp.ext
    filter_upwards [positiveBranch_ae (b.val + d.val) k, positiveBranch_ae b.val k,
      positiveBranch_ae d.val k, Lp.coeFn_add (positiveBranch b.val k) (positiveBranch d.val k),
      pull_branch (Lp.coeFn_add b.val d.val) true k] with u h₁ h₂ h₃ h₄ h₅
    change positiveBranch (b.val + d.val) k u = (positiveBranch b.val k + positiveBranch d.val k) u
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    exact h₅
  map_smul' z b := by
    apply lp.ext
    funext k
    apply Lp.ext
    filter_upwards [positiveBranch_ae (z • b.val) k, positiveBranch_ae b.val k,
      Lp.coeFn_smul z (positiveBranch b.val k), pull_branch (Lp.coeFn_smul z b.val) true k]
      with u h₁ h₂ h₃ h₄
    change positiveBranch (z • b.val) k u = (z • positiveBranch b.val k) u
    rw [h₁, h₃, Pi.smul_apply, h₂]
    exact h₄
  norm_map' b := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_lp_sq _).trans (positiveBranch_hasSum b).tsum_eq)

private def glueRead (g : PackedKeyAgeBundle B j) (p : Coordinates B j) : x.H.E :=
  if p.1 then g p.2.1 p.2.2 else 0

private theorem glueRead_aestronglyMeasurable (g : PackedKeyAgeBundle B j) :
    AEStronglyMeasurable (glueRead g) (coefficientMeasure B j) := by
  apply AEStronglyMeasurable.sum_measure
  rintro ⟨s,k⟩
  apply (branchEmbedding (s,k)).aestronglyMeasurable_map_iff.mpr
  cases s
  · exact aestronglyMeasurable_const
  · exact Lp.aestronglyMeasurable (g k)

private theorem glueRead_memLp (g : PackedKeyAgeBundle B j) :
    MemLp (glueRead g) 2 (coefficientMeasure B j) := by
  have hm := glueRead_aestronglyMeasurable g
  apply (memLp_two_iff hm).mpr
  rw [mass_by_branch hm]
  simp only [glueRead, ageBranch, Bool.false_eq_true, ite_false, ite_true, enorm_zero, zero_pow
    (by decide : (2 : ℕ) ≠ 0), lintegral_zero, tsum_zero, zero_add]
  simp_rw [← enorm_Lp_sq]
  rw [← enorm_lp_sq]
  simp

private theorem packedToKeys_surjective : Function.Surjective (packedToKeys (B := B) (j := j)) := by
  intro g
  let b := (glueRead_memLp g).toLp _
  have hb (s : Bool) (k : Keys B j) :=
    pull_branch (glueRead_memLp g).coeFn_toLp s k
  have hp : b ∈ PackedPositive B j := by
    apply packedPositive_of_false_ae
    intro k
    exact (hb false k).mono (fun _ hu => hu)
  refine ⟨⟨b,hp⟩, lp.ext (funext fun k => Lp.ext ?_)⟩
  change positiveBranch b k =ᵐ[lateAgeMeasure B j] g k
  exact (positiveBranch_ae b k).trans (hb true k)

/-- Restriction to the original positive sign and each original key
is a surjective complex-linear isometry. -/
def packedPositiveKeyAgeCoordinates : PackedPositive B j ≃ₗᵢ[ℂ] PackedKeyAgeBundle B j :=
  LinearIsometryEquiv.ofSurjective packedToKeys packedToKeys_surjective

theorem packedPositiveKeyAgeCoordinates_ae (b : PackedPositive B j) (k : Keys B j) :
    packedPositiveKeyAgeCoordinates b k =ᵐ[lateAgeMeasure B j]
      fun u => b.val (ageBranch B j (true,k) u) :=
  positiveBranch_ae b.val k

/-- The entered joint indicator reads on the same set of keys and ages. -/
theorem packedPositiveKeyAgeCut_ae {U : Set ClockLabel} (hU : MeasurableSet U)
    (b : PackedPositive B j) (k : Keys B j) :
    packedPositiveKeyAgeCoordinates (positiveKeyAgeCut hU b) k =ᵐ[lateAgeMeasure B j]
      fun u => if label B j k u ∈ U then packedPositiveKeyAgeCoordinates b k u else 0 := by
  have hm := pull_branch (maskValue_ae b.val (recorded_measurable B j (measurable_snd hU))) true k
  filter_upwards [packedPositiveKeyAgeCoordinates_ae (positiveKeyAgeCut hU b) k,
    packedPositiveKeyAgeCoordinates_ae b k, hm] with u hcut hb hu
  change (positiveKeyAgeCut hU b).val (ageBranch B j (true,k) u) =
    (recorded B j ⁻¹' (Prod.snd ⁻¹' U)).indicator b.val (ageBranch B j (true,k) u) at hu
  rw [hcut, hu, hb]
  exact Set.indicator_apply _ _ _

/-- The same chart reads any supplied pointwise action at its original
positive sign, key and age. -/
theorem packedPositiveFibreAction_ae (L : FibreAction B (j := j))
    (b : PackedPositive B j) (k : Keys B j) :
    packedPositiveKeyAgeCoordinates (positiveFibreAction L b) k =ᵐ[lateAgeMeasure B j]
      fun u => L.fibre (ageBranch B j (true,k) u) (packedPositiveKeyAgeCoordinates b k u) := by
  filter_upwards [packedPositiveKeyAgeCoordinates_ae (positiveFibreAction L b) k,
    packedPositiveKeyAgeCoordinates_ae b k, pull_branch (L.read b.val) true k] with u ha hb hL
  change L.apply b.val (ageBranch B j (true,k) u) = _ at hL
  rw [ha, hb]
  exact hL

variable [SFinite (a.released.placement (r j)).labelMeasure]

/-- The full released input reads the entered native section in the
new chart, with the original code on the original key. -/
theorem packedReleased_keyAge_ae (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    (g : LateRange a hj) (k : Keys B j) :
    packedPositiveKeyAgeCoordinates (packedReleased code hKeys g) k =ᵐ[lateAgeMeasure B j]
      fun u => code k (nativeSection k g.val u) := by
  exact (packedPositiveKeyAgeCoordinates_ae (packedReleased code hKeys g) k).trans
    (packedCoefficients_ae_branch code g true k)

end QG.Scalar.Microscopic.ReleasedClockResolution
