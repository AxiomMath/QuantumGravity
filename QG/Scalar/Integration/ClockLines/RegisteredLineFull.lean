import QG.Scalar.BlackHoles.Binding.Occupation.ReachedVacancySplit
import QG.Scalar.Integration.ClockLines.RegisteredLineAdditionalAction
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeTotal
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeView
import QG.Scalar.Integration.ClockLines.RegisteredLineSource

/-! The unplaced physical coefficient covers the whole completed
momentum space, with exactly the unused negative leg removed. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex completedMomentum)
open private left_pull_isStarProjection from QG.Scalar.BlackHoles.Binding.Occupation.ReachedVacancySplit
open private linePartial_residual from QG.Scalar.Integration.ClockLines.RegisteredLineAdditionalAction
open private restrictMomentum from QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreSpace

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {Z : RegisteredClockBlocks} {j : ℕ} {c : Constants}
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    (A : Z.LineSource P μ j) (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)

set_option quotPrecheck false

local notation "T" => (A.data g hg b).coefficient
local notation "N" => (Z.join j).left.pull A.negative

/-- This coefficient loses precisely the norm stored on the negative leg. -/
theorem LineSource.norm (v : (Z.H j).E) : ‖T v‖ = ‖(1 - N) v‖ := by
  have hN := left_pull_isStarProjection (Z.join j) A.gram.negative
  have h : ⟪v, N v⟫_ℂ = ⟪N v, N v⟫_ℂ := by
    rw [← (N).adjoint_inner_right, hN.isSelfAdjoint.adjoint_eq,
      show N (N v) = N v from DFunLike.congr_fun hN.isIdempotentElem.eq v]
  have sq := (A.data g hg b).square v
  rw [(A.unused g hg b).2 v] at sq
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖T v‖ ^ 2 = ‖v - N v‖ ^ 2
  rw [norm_sub_sq (𝕜 := ℂ),
    h, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith

variable (y : completedHilbert.E → ℝ → Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3)))
    (hy : ∀ u, ∀ᵐ t : ℝ ∂volume,
      (fun p : Front.Fine × Space3 => A.fibre u (p.1,t,p.2))
        =ᵐ[μ.prod (volume : Measure Space3)] ⇑(y u t))
    (onto : ∀ t, Set.range (fun u => y u t) =
      (spatialSpace μ j : Set (Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3)))))

include hy onto in
private theorem LineSource.supported (v : (Z.H j).E) :
    ∀ᵐ t : ℝ ∂volume, lineAgeView μ (T v) t ∈ spatialSpace μ j := by
  let C := (lineAgeView μ).toContinuousLinearMap.comp T
  let K := restrictMomentum μ j
  let cut := K.compLpL 2 (volume : Measure ℝ)
  have hz : cut.comp C = 0 := by
    apply ContinuousLinearMap.ext_on (Z.join j).full
    rintro _ ⟨u, a, rfl⟩
    let w := (Z.join j).pair u a
    change cut (C w) = 0
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ 2 (volume : Measure ℝ)).symm
    filter_upwards [K.coeFn_compLpL (C w),
      lineAgeView_pair μ Z j (T w) a (A.fibre u) (y u) (A.pair g hg b u a) (hy u)]
      with t ht hp
    have hyt : y u t ∈ spatialSpace μ j :=
      (Set.ext_iff.mp (onto t) (y u t)).mp ⟨u, rfl⟩
    change K (y u t) = 0 at hyt
    change C w t = _ at hp
    exact ht.trans (show K (C w t) = 0 by rw [hp, map_smul, hyt, smul_zero])
  have hc : cut (C v) = 0 := DFunLike.congr_fun hz v
  have he := K.coeFn_compLpL (C v)
  change cut (C v) =ᵐ[volume] fun t => K (C v t) at he
  rw [hc] at he
  exact he.symm.trans (Lp.coeFn_zero _ 2 (volume : Measure ℝ))

include hy onto in
/-- Orthogonality to joined pairs first tests the full Lebesgue line,
then the original spatial multiplicity at almost every age. -/
theorem LineSource.full (age : ∀ u, Continuous (y u))
    (input : ∀ t, Continuous (fun u => y u t)) (bound : ∀ u t, ‖y u t‖ ≤ ‖y u 0‖) :
    Set.range T = {v | completedMomentum (x := (elementaryInputs c).witness) μ j v} := by
  have support := A.supported g hg b y hy onto
  ext v
  refine Iff.trans ?_ (lineAgeView_momentum μ c j v).symm
  constructor
  · rintro ⟨w, rfl⟩
    exact support w
  intro hv
  let w := v - T ((T).adjoint v)
  have hw : w ∈ (T).rangeᗮ := linePartial_residual T
    (left_pull_isStarProjection (Z.join j) A.gram.negative).one_sub (A.norm g hg b) v
  have hW : ∀ᵐ t : ℝ ∂volume, lineAgeView μ w t ∈ spatialSpace μ j := by
    unfold w
    rw [map_sub]
    filter_upwards [hv, support ((T).adjoint v),
      Lp.coeFn_sub (lineAgeView μ v) (lineAgeView μ (T ((T).adjoint v)))] with t h₁ h₂ h₃
    rw [h₃]
    exact (spatialSpace μ j).sub_mem h₁ h₂
  have hs : 0 < clockSpeed Z.s j := by unfold clockSpeed gain r; positivity
  have hz : lineAgeView μ w = 0 := by
    apply lineAge_total Z.line _ hs _ y age input bound onto _ hW
    intro u a
    let z := (Z.join j).pair u a
    have h := Submodule.inner_right_of_mem_orthogonal (show T z ∈ (T).range from ⟨z, rfl⟩) hw
    rw [← (lineAgeView μ).inner_map_map, L2.inner_def] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [lineAgeView_pair μ Z j (T z) a (A.fibre u) (y u)
      (A.pair g hg b u a) (hy u)] with t ht
    rw [ht]
  have hz' : w = 0 := (lineAgeView μ).injective (hz.trans (map_zero _).symm)
  exact ⟨(T).adjoint v, (sub_eq_zero.mp hz').symm⟩

end QG.Scalar.Integration.RegisteredClockBlocks
