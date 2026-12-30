import QG.Scalar.Measurements.Stations.Recovery.StationCorrected
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct
import QG.Scalar.BlackHoles.Records.Memory.Stability
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

/-! Transfer the common coherent correction through an unhalved
comparison at the logical input, before the outer decoder. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.StationRows QG.Scalar.Laboratory.ReferenceCompression

set_option autoImplicit false

private theorem station_bell_transfer {H : Hilbert} {Φ Ψ : Pull H H} {δ η : ℝ}
    (h : ErrorLE Φ Ψ η) (hBell : BellError Ψ δ) :
    BellError Φ (δ+η) := by
  obtain ⟨A,B,hAB,hErr⟩ := h
  refine ⟨⟨A,fun T => (hAB T).1⟩, ?_⟩
  intro I _ v hv
  obtain ⟨D, hD, τ, hτ, hd⟩ := hBell.2 I v hv
  have he : D = B := channel_eq_of_pull_eq fun X => (hD X).symm.trans (hAB X).2
  subst D
  let ρ : Density (Idle H I) := Density.pure v hv
  obtain ⟨σ,hσ,_⟩ := extendedState A ρ
  obtain ⟨ω,hω⟩ := marginalExists ρ
  let P : Op (joint H I) := InnerProductSpace.rankOne ℂ v v
  have hP : IsStarProjection P := InnerProductSpace.isStarProjection_rankOne_self hv
  have hnorm : ‖σ.read P - τ.read P‖ ≤ η :=
    (le_csSup (unitBound σ τ) ⟨P, Set.mem_univ _, IsStarProjection.norm_le P hP, rfl⟩).trans
      ((le_completeError (Set.mem_univ ω) hω hσ hτ).trans hErr)
  refine ⟨A,fun X => (hAB X).1,σ,hσ,?_⟩
  have hdiff := (Complex.abs_re_le_norm _).trans hnorm
  rw [Complex.sub_re] at hdiff
  change 1 - (σ.read P).re ≤ _
  change 1 - (τ.read P).re ≤ δ at hd
  linarith only [hd,(abs_le.mp hdiff).1]

/-- Both the Bell test and the unconditioned failure test cost the
squared coherent tail plus the same complete error at the inner read. -/
theorem station_checked_transfer {N : ℕ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅}
    {B R Z : Hilbert} (D : Checked E B) (Φ : Pull k.Message B)
    (S : Split (Logical k) R Z) (V : Iso k.Message Z)
    (term : Finset (Fin k.s) → Between k.Message Z)
    (expand : (∑ A, term A) = V.toContinuousLinearMap)
    (small : ∀ A : Finset (Fin k.s), A.card ≤ k.s / 80 →
      term A ∈ Submodule.span ℂ (stationBoundedErrorColumns E S))
    {ε η : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (large : ∀ A : Finset (Fin k.s), k.s / 80 < A.card → ‖term A‖ ≤ ε ^ A.card)
    (hcomp : ErrorLE (Φ ∘ D.inner.pull) (isometry V ∘ S.left.pull) η) :
    let loss := (2 ^ k.s * ε ^ (k.s / 80 + 1)) ^ 2 + η
    BellError (Φ ∘ D.message) loss ∧
      ∀ ρ : State k.Message, (ρ.read (Φ D.failed)).re ≤ loss := by
  intro loss
  have he := ErrorLE_post (postChannel (inclusionChannel D.outer) D.code.left) hcomp
  have hm : (Φ ∘ D.inner.pull) ∘ (postChannel (inclusionChannel D.outer) D.code.left).pull =
      Φ ∘ D.message := by
    funext X
    simp only [Function.comp_apply, postChannel_pull, station_inclusion_pull, D.message_eq]
  have hV : (isometry V ∘ S.left.pull) ∘ (postChannel (inclusionChannel D.outer) D.code.left).pull =
      isometry V ∘ S.left.pull ∘ isometry D.outer ∘ D.code.left.pull := by
    funext X
    simp only [Function.comp_apply, postChannel_pull, station_inclusion_pull]
  rw [hm,hV] at he
  refine ⟨station_bell_transfer he (station_corrected_bell D S V term expand small hε large), ?_⟩
  intro ρ
  have hP : IsStarProjection D.project := ⟨D.idempotent,D.selfAdjoint⟩
  obtain ⟨A,B,hAB,hErr⟩ := hcomp
  have hDist := predual_of_error
    (show ErrorLE A.pull B.pull η from ⟨A,B,fun _ => ⟨rfl,rfl⟩,hErr⟩)
    (Set.mem_univ ρ) (pushed_reduced A ρ) (pushed_reduced B ρ)
  have hnorm : ‖(pushed A ρ).read (1-D.project) - (pushed B ρ).read (1-D.project)‖ ≤ η :=
    (le_csSup (unitBound _ _) ⟨_, Set.mem_univ _, IsStarProjection.norm_le _ hP.one_sub, rfl⟩).trans hDist
  have hr := (Complex.re_le_norm _).trans hnorm
  rw [Complex.sub_re, pushed_reduced A ρ, pushed_reduced B ρ,
    ← (hAB _).1, ← (hAB _).2, Function.comp_apply, Function.comp_apply] at hr
  rw [D.failed_eq]
  unfold loss
  linarith only [hr,station_corrected_failure D S V term expand small hε large ρ]

end QG.Scalar.Measurements.Stations
