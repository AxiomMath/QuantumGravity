import QG.Scalar.Measurements.Stations.Recovery.StationBandBell
import QG.Scalar.Measurements.Stations.Recovery.StationBandFailure
import QG.Scalar.Measurements.Stations.Recovery.StationCodeTensor
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

/-! The literal checked correction and its syndrome effect after coherent band expansion. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.StationRows
open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅}
  {B R Z : Hilbert}

/-- One bounded error word and one common residual for all message columns. -/
def stationBoundedErrorColumns (E : Code k C₅) (S : Split (Logical k) R Z) :
    Set (Between k.Message Z) :=
  {L | ∃ (e : k.Places → Fin k.s → Fin 4) (y : R.E),
    boundedErrors e ∧ ∀ i : k.Data, L (ket i) = S.pair (corrupted E e i) y}

private theorem checked_outer_split {W : Hilbert} (D : Checked E B)
    (S : Split (Logical k) R Z) (P : Split D.corrected R W) :
    ∃ U : Iso Z W, (∀ x y, U (S.pair x y) = P.pair (D.outer x) y) ∧
      ∀ X : Op D.corrected, isometry U (P.left.pull X) = S.left.pull (isometry D.outer X) := by
  obtain ⟨U, hU⟩ := isometryOfGram_exists
    (fun p : (Logical k).E × R.E => P.pair (D.outer p.1) p.2)
    (pairTotal S) (Matrix.ext fun p q => by
      simp only [Matrix.gram_apply, S.inner, P.inner, D.outer.inner_map_map])
  have hPair (x : (Logical k).E) (y : R.E) :
      U (S.pair x y) = P.pair (D.outer x) y := hU (x, y)
  refine ⟨U, hPair, fun X => ?_⟩
  apply onTotal (pairTotal S)
  rintro ⟨x, y⟩
  apply eqByTotal (pairTotal S)
  rintro ⟨z, w⟩
  change ⟪S.pair z w, sandwich U.toContinuousLinearMap (P.left.pull X) (S.pair x y)⟫_ℂ =
    ⟪S.pair z w, S.left.pull (sandwich D.outer.toContinuousLinearMap X) (S.pair x y)⟫_ℂ
  simp only [sandwichEntry, LinearIsometry.coe_toContinuousLinearMap, hPair,
    P.first, S.first, P.inner, S.inner]
  rw [sandwichEntry]
  rfl

private theorem corrected_pull {H W : Hilbert} (U : Iso Z W) (V : Iso H Z)
    (T : Op W) : isometry (U.comp V) T = isometry V (isometry U T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y, sandwich (U.comp V).toContinuousLinearMap T x⟫_ℂ =
    ⟪y, sandwich V.toContinuousLinearMap (sandwich U.toContinuousLinearMap T) x⟫_ℂ
  simp only [sandwichEntry, LinearIsometry.coe_toContinuousLinearMap]
  rfl

/-- Applying the supplied outer correction gives the uniform Bell bound
from the coherent band expansion on the actual message channel. -/
theorem station_corrected_bell (D : Checked E B) (S : Split (Logical k) R Z)
    (V : Iso k.Message Z) (term : Finset (Fin k.s) → Between k.Message Z)
    (expand : (∑ A, term A) = V.toContinuousLinearMap)
    (small : ∀ A : Finset (Fin k.s), A.card ≤ k.s / 80 →
      term A ∈ Submodule.span ℂ (stationBoundedErrorColumns E S))
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (large : ∀ A : Finset (Fin k.s), k.s / 80 < A.card → ‖term A‖ ≤ ε ^ A.card) :
    BellError (isometry V ∘ S.left.pull ∘ isometry D.outer ∘ D.code.left.pull)
      ((2 ^ k.s * ε ^ (k.s / 80 + 1)) ^ 2) := by
  obtain ⟨W, ⟨P⟩⟩ := hasSplit D.corrected R
  obtain ⟨U, hU, hPull⟩ := checked_outer_split D S P
  obtain ⟨M, ⟨Q⟩⟩ := hasSplit D.syndrome R
  obtain ⟨J, hJ, hLeft, _, _⟩ := reassociateSplit_exists D.code P Q
  let F : Between k.Message Z →ₗ[ℂ] Between k.Message W :=
    (ContinuousLinearMap.compL ℂ k.Message.E Z.E W.E U.toContinuousLinearMap).toLinearMap
  have hspan : Submodule.span ℂ (stationBoundedErrorColumns E S) ≤
      (Submodule.span ℂ (Set.range (pairWith J))).comap F := by
    apply Submodule.span_le.mpr
    rintro L ⟨e, y, he, hL⟩
    obtain ⟨w, hw⟩ := D.corrects e he
    have hEq : F L = pairWith J (Q.pair w y) := by
      apply ContinuousLinearMap.ext
      intro x
      have hket (i : k.Data) : F L (ket i) = pairWith J (Q.pair w y) (ket i) := by
        change U (L (ket i)) = J.pair (ket i) (Q.pair w y)
        rw [hL, hU, hw, hJ]
      conv_lhs => rw [← register_sum_kets x]
      conv_rhs => rw [← register_sum_kets x]
      simp only [map_sum, map_smul, hket]
    change F L ∈ Submodule.span ℂ (Set.range (pairWith J))
    rw [hEq]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hExpand : (∑ A, F (term A)) = (U.comp V).toContinuousLinearMap := by
    rw [← map_sum, expand]
    rfl
  have hLarge (A : Finset (Fin k.s)) (hA : k.s / 80 < A.card) :
      ‖F (term A)‖ ≤ ε ^ A.card := by
    apply (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (term A)) fun x => ?_).trans
      (large A hA)
    change ‖U (term A x)‖ ≤ ‖term A‖ * ‖x‖
    rw [U.norm_map]
    exact (term A).le_opNorm x
  have hBell := station_band_bell J (U.comp V) (fun A => F (term A))
    hExpand (fun A hA => hspan (small A hA)) hε hLarge
  have hChannel : ((process J.left (U.comp V)).pull : Pull k.Message k.Message) =
      isometry V ∘ S.left.pull ∘ isometry D.outer ∘ D.code.left.pull := by
    funext X
    change isometry (U.comp V) (J.left.pull X) =
      isometry V (S.left.pull (isometry D.outer (D.code.left.pull X)))
    rw [corrected_pull, hLeft, hPull]
  rwa [← hChannel]

private theorem syndrome_kills_correctable (D : Checked E B) (S : Split (Logical k) R Z)
    {x : (Logical k).E} (hx : x ∈ correctable E) (y : R.E) :
    S.left.pull (1 - D.project) (S.pair x y) = 0 := by
  obtain ⟨w, rfl⟩ := D.range.symm ▸ (show x ∈ (correctable E : Set (Logical k).E) from hx)
  have hfix : D.project (D.project w) = D.project w := DFunLike.congr_fun D.idempotent w
  rw [S.first, sub_apply, one_apply_eq_self, hfix, sub_self]
  exact map_zero (pairWith S y)

/-- The same squared tail bounds the syndrome failure effect on every
normal message state. -/
theorem station_corrected_failure (D : Checked E B) (S : Split (Logical k) R Z)
    (V : Iso k.Message Z) (term : Finset (Fin k.s) → Between k.Message Z)
    (expand : (∑ A, term A) = V.toContinuousLinearMap)
    (small : ∀ A : Finset (Fin k.s), A.card ≤ k.s / 80 →
      term A ∈ Submodule.span ℂ (stationBoundedErrorColumns E S))
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (large : ∀ A : Finset (Fin k.s), k.s / 80 < A.card → ‖term A‖ ≤ ε ^ A.card)
    (ρ : State k.Message) :
    (ρ.read (isometry V (S.left.pull (1 - D.project)))).re ≤
      (2 ^ k.s * ε ^ (k.s / 80 + 1)) ^ 2 := by
  let P := S.left.pull (1 - D.project)
  have hproject : IsStarProjection D.project := ⟨D.idempotent, D.selfAdjoint⟩
  have hP : IsStarProjection P := split_left_projection S hproject.one_sub
  let F : Between k.Message Z →ₗ[ℂ] Between k.Message Z :=
    (ContinuousLinearMap.compL ℂ k.Message.E Z.E Z.E P).toLinearMap
  have hkill : Submodule.span ℂ (stationBoundedErrorColumns E S) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro L ⟨e, y, he, hL⟩
    change F L = 0
    apply ContinuousLinearMap.ext
    intro x
    have hket (i : k.Data) : F L (ket i) = 0 := by
      change P (L (ket i)) = 0
      rw [hL]
      exact syndrome_kills_correctable D S (corrupted_mem E he i) y
    conv_lhs => rw [← register_sum_kets x]
    simp only [map_sum, map_smul, hket, smul_zero, Finset.sum_const_zero,
      zero_apply]
  let A := P.comp V.toContinuousLinearMap
  have hA : ‖A‖ ≤ 2 ^ k.s * ε ^ (k.s / 80 + 1) := by
    change ‖F V.toContinuousLinearMap‖ ≤ _
    rw [← expand, map_sum]
    apply bands_le_of_vanish _ hε (fun I hI => hkill (small I hI))
    intro I hI
    change ‖P.comp (term I)‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le P hP)).trans
      (large I hI)
  have hEffect : isometry V P = A.adjoint.comp A := by
    change V.toContinuousLinearMap.adjoint.comp (P.comp V.toContinuousLinearMap) =
      (P.comp V.toContinuousLinearMap).adjoint.comp (P.comp V.toContinuousLinearMap)
    rw [ContinuousLinearMap.adjoint_comp, hP.isSelfAdjoint.adjoint_eq]
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply]
    rw [show P (P (V.toContinuousLinearMap x)) = P (V.toContinuousLinearMap x) from
      DFunLike.congr_fun hP.isIdempotentElem.eq (V.toContinuousLinearMap x)]
  change (ρ.read (isometry V P)).re ≤ _
  rw [hEffect]
  refine (Complex.re_le_norm _).trans ((readBound ρ _).trans ?_)
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) hA 2

end QG.Scalar.Measurements.Stations
