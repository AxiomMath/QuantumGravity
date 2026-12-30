import QG.Scalar.Geometry.ForwardRates.ForwardPrimalIncrements
import QG.Scalar.Geometry.ForwardRates.ForwardBufferedLaunch
import QG.Scalar.Geometry.Dirichlet.Descent

/-! Physical primal increments of the buffered trajectory and its radial centre. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

/-- The same metric and momentum increment estimates hold for every
admissible launch on the supplied buffered slab and for the radial centre.
For each fixed launch the bounds are uniform in the dates and spatial indices. -/
theorem radial_forward_buffered_primal_increments
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ ε > (0 : ℝ), ∀ a ∈ K, ∀ z, admissible (A.y a) ε z →
      let f (s : ℝ) := A.flow a s z
      let H (central : Bool) (s : ℝ) :=
        if central then spatialMetric units (A.y s) (A.a s)
        else spatialMetric units (f s) (A.solve s (f s))
      let P (central : Bool) (s : ℝ) :=
        if central then spatialMomentum units (A.y s) (A.a s)
        else spatialMomentum units (f s) (A.solve s (f s))
      ∀ central : Bool, ∃ C ≥ (0 : ℝ), ForwardPrimalSlices K (H central) (P central) C ∧
        ∀ t ∈ K, ∀ u ∈ K, ∀ i j,
        (∀ x, ‖H central u x i j - H central t x i j‖ ≤ C * |u-t|) ∧
        (∀ k, let G := entryD (H central u) k i j - entryD (H central t) k i j;
          MemLp G 3 volume ∧ lpNorm G 3 volume ^ (3 : ℕ) ≤ C * |u-t|^2) ∧
        (let M := fun x => P central u x i j - P central t x i j;
          MemLp M 3 volume ∧ lpNorm M 3 volume ^ (3 : ℕ) ≤ C * |u-t|^2) := by
  obtain ⟨I,hI,_,hKI,_,_,_,d,hd,ε,hε,_,⟨B,hB⟩,hSolve,hDescend,hMove⟩ := A.moves K hK
  obtain ⟨M,hM,hNorm⟩ := continuation_compact_xNorm_bound A hK 6
  have hChart (s : ℝ) (hs : s ∈ K) :
      Canonical.BH.onBranch (A.y s) (A.solve s (A.y s)) 6 d B (A.solve s) := by
    rw [hSolve s (hKI hs)]
    exact hB s (hKI hs)
  have hEst (w : ℝ → Amp) (hw : slab I A.y d w A.solve) :
      ∀ s ∈ K, xNorm 6 (w s) ≤ M+d := by
    intro s hs
    have hW := (hw.2 s (hKI hs)).1
    have hY := (A.lift s).2.1
    calc
      xNorm 6 (w s) = xNorm 6 ((w s - A.y s) + A.y s) := by rw [sub_add_cancel]
      _ ≤ xNorm 6 (w s - A.y s) + xNorm 6 (A.y s) :=
        xNorm_add_le (x_sub (hW.1 6) (hY 6)) (hY 6)
      _ ≤ M+d := (add_le_add hW.2.le (hNorm s hs)).trans_eq (add_comm _ _)
  refine ⟨ε, hε, fun a ha z hz => ?_⟩
  intro f H P central
  cases central
  · have hSlab := ((hMove a ha).2.2.2.1 z hz).2
    simpa only [H, P, Bool.false_eq_true, ite_false, f] using
      radial_forward_primal_increments hI hK hc hKI hSlab hChart
        (show 0 ≤ M+d by positivity) (hEst _ hSlab)
  · let b (s : ℝ) := A.flow a s (A.y a)
    have hz₀ : admissible (A.y a) ε (A.y a) := by
      exact ⟨(A.lift a).2.1, by simpa only [sub_self, xNorm_zero] using hε⟩
    have hSlab : slab I A.y d b A.solve := ((hMove a ha).2.2.2.1 _ hz₀).2
    have he (s : ℝ) (hs : s ∈ I) : b s =ᵐ[volume] A.y s := (hMove a ha).1 s hs
    have hAux (s : ℝ) (hs : s ∈ I) : A.solve s (b s) = A.a s := by
      rw [← hSolve s hs]
      apply hDescend s hs _ _ (hSlab.2 s hs).1 _ (he s hs)
      exact ⟨(A.lift s).2.1, by simpa only [sub_self, xNorm_zero] using hd⟩
    have hMetric (s : ℝ) (hs : s ∈ K) :
        spatialMetric units (b s) (A.solve s (b s)) = H true s := by
      rw [hAux s (hKI hs)]
      simpa only [H, ite_true] using congrFun (spatialMetric_congr units (he s (hKI hs))) (A.a s)
    have hMomentum (s : ℝ) (hs : s ∈ K) :
        spatialMomentum units (b s) (A.solve s (b s)) = P true s := by
      rw [hAux s (hKI hs)]
      funext x i j
      simp only [P, ite_true, spatialMomentum, (RegularSlices.fields_congr (he s (hKI hs))).2]
    obtain ⟨C,hC,hSlices,h⟩ := radial_forward_primal_increments hI hK hc hKI hSlab hChart
      (show 0 ≤ M+d by positivity) (hEst _ hSlab)
    refine ⟨C,hC,?_,fun t ht u hu i j => ?_⟩
    · intro t ht i j
      simpa only [hMetric t ht,hMomentum t ht] using hSlices t ht i j
    · simpa only [hMetric t ht,hMetric u hu,hMomentum t ht,hMomentum u hu] using h t ht u hu i j

end QG.Scalar.Geometry.Dirichlet
