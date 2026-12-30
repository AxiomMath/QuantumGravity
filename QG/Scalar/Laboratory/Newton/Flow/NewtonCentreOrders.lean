import QG.Scalar.Laboratory.Newton.Flow.NewtonCentreRegularity
import QG.Scalar.Laboratory.Newton.Flow.NewtonTrialCentres
import QG.Scalar.Geometry.Flow.ReadingWeighted
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! Uniform weighted energy bounds on a closed signed curve of forward centres. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open _root_.QG.Scalar.Geometry (lower_X xNorm_le_coordinates)
open private centrePhase centrePhase_contDiff centre_orbit from QG.Scalar.Laboratory.Newton.Flow.NewtonCentreRegularity
open private spatialWord_continuousOn from QG.Scalar.Geometry.Flow.ReadingWeighted
open private translate_at_zero from QG.Scalar.Geometry.Dirichlet.SpatialGenerator

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem centre_word_coordinates (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    {n : ℕ} (a : Fin n → Axis) :
    coordinates 2 (spatialWord a (newtonStrongCentre c y)) =
      ∑ p : OrderedFinpartition n, iteratedFDeriv ℝ p.length (centrePhase c) (coordinates 2 y)
        (fun i => coordinates 2 (spatialWord (a ∘ p.emb i) y)) := by
  let F := fun b : Space3 => coordinates 2 (DS.translate b y)
  have h0 : F 0 = coordinates 2 y := congrArg (coordinates 2) (translate_at_zero y)
  have hOuter : ContDiffAt ℝ n (centrePhase c) (F 0) :=
    (contDiff_infty.mp (centrePhase_contDiff c) n).contDiffAt
  have hInner : ContDiffAt ℝ n F 0 := (contDiff_coordinates_translate hy 2 n).contDiffAt
  rw [← (spatialWord_iteratedFDeriv (newton_centre_smooth c hy) a).2, centre_orbit c (hy 2),
    iteratedFDeriv_comp hOuter hInner le_rfl, h0, FormalMultilinearSeries.taylorComp, sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply]
  change iteratedFDeriv ℝ p.length (centrePhase c) (coordinates 2 y)
    (fun i => iteratedFDeriv ℝ (p.partSize i) F 0 ((axis ∘ a) ∘ p.emb i)) = _
  apply congrArg (iteratedFDeriv ℝ p.length (centrePhase c) (coordinates 2 y))
  exact funext fun i => (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).2

private theorem centre_word_continuousOn (c : Constants) {I : Set ℝ} {u : ℝ → Amp}
    (hu : ∀ s ∈ I, SmoothEnergy (u s))
    (hc : ∀ k, ContinuousOn (fun s => coordinates k (u s)) I)
    {n : ℕ} (a : Fin n → Axis) :
    ContinuousOn (fun s => coordinates 2 (spatialWord a (newtonStrongCentre c (u s)))) I := by
  let term (p : OrderedFinpartition n) (s : ℝ) :=
    iteratedFDeriv ℝ p.length (centrePhase c) (coordinates 2 (u s))
      (fun i => coordinates 2 (spatialWord (a ∘ p.emb i) (u s)))
  have hTerm (p : OrderedFinpartition n) : ContinuousOn (term p) I := by
    have hOuter := (contDiff_infty.mp (centrePhase_contDiff c) p.length).continuous_iteratedFDeriv'
    have hSlots : ContinuousOn (fun s i => coordinates 2 (spatialWord (a ∘ p.emb i) (u s))) I :=
      continuousOn_pi.mpr fun i => spatialWord_continuousOn (a ∘ p.emb i) 2 hu (hc (2 + p.partSize i))
    exact (hOuter.comp_continuousOn (hc 2)).eval hSlots
  exact (continuousOn_finsetSum Finset.univ fun p _ => hTerm p).congr
    (fun s hs => centre_word_coordinates c (hu s hs) a)

/-- The full signed family of centres has a uniform bound at every
fixed weighted energy order. -/
theorem newton_centre_orders {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {S : History → Tangent} {z : Label} {δ t : ℝ} (he : Geometry.ShortSignedEntrance e S z δ t)
    (m : ℕ) : ∃ M ≥ (0 : ℝ), ∀ w ∈ newtonTrialCentres e z t, xNorm m w ≤ M := by
  let I := Icc (-t) t
  let u := e.flow (energyData c z)
  let w (s : ℝ) := newtonStrongCentre c (u s)
  have hu (s : ℝ) (hs : s ∈ I) : SmoothEnergy (u s) :=
    (he.solves.2 s (abs_le.mp ((abs_le.mpr hs).trans he.horizon.2.le))).2.1
  have hc (k : ℕ) : ContinuousOn (fun s => coordinates k (u s)) I := fun _ hs =>
    ((he.derivatives (abs_le.mpr hs)).1 k).continuousAt.continuousWithinAt
  let wordSum (n : ℕ) (s : ℝ) := ∑ a : Fin n → Axis, ‖coordinates 2 (spatialWord a (w s))‖
  let W (s : ℝ) := ∑ n ∈ Finset.range (m + 1), wordSum n s
  have hW : ContinuousOn W I := by
    refine continuousOn_finsetSum _ fun n _ => continuousOn_finsetSum _ fun a _ => ?_
    exact (centre_word_continuousOn c hu hc a).norm
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hW
  let M := Real.sqrt (Fintype.card Component) * max 0 K
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
  refine ⟨4 ^ m * M, mul_nonneg (by positivity) hM, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hw := newton_centre_smooth c (hu s hs)
  refine (xNorm_bound_of_spatialWord m (y := w s) (M := M) ?_).2
  intro n hn a
  have hWord := (spatialWord_bound 2 a (hw (2 + n))).1
  refine ⟨(lower_X (by decide) hWord).1, ?_⟩
  have hWordNorm : ‖coordinates 2 (spatialWord a (w s))‖ ≤ max 0 K := by
    calc
      _ ≤ wordSum n s :=
        Finset.single_le_sum (fun a' _ => norm_nonneg _) (Finset.mem_univ a)
      _ ≤ W s := Finset.single_le_sum (f := fun k => wordSum k s)
        (fun k _ => Finset.sum_nonneg (fun a' _ => norm_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      _ ≤ K := hK ⟨s, hs, rfl⟩
      _ ≤ max 0 K := le_max_right _ _
  exact (amplitude_norm_of_order hWord).2.trans
    ((xNorm_le_coordinates hWord).trans (mul_le_mul_of_nonneg_left hWordNorm (Real.sqrt_nonneg _)))

end QG.Scalar.Laboratory
