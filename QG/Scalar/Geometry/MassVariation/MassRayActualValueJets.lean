import QG.Scalar.Geometry.MassVariation.MassRayValueDifference
import QG.Scalar.Geometry.MassVariation.MassRayAuxJets

/-! Uniform pointwise time derivatives of the actual stationary auxiliary
values from its order-six derivative bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry

set_option maxHeartbeats 1200000

private theorem parameterJet_spatial_word (f : ℝ → Aux) (k : ℕ) (t : ℝ)
    (q : Fin 8) (m : Fin 3) (word : Fin (m.val + 1) → Axis) :
    SmallBranch.derivative (parameterJetAux f k t) (q, ⟨m, word⟩) =
      spatialDerivative (fun x => iteratedDeriv k (fun s => auxiliarySlot (f s) (coordinateSlot q) x) t)
        (List.ofFn word) := by
  change spatialDerivative ((auxFields (parameterJetAux f k t))[q.val]?.getD 0) (List.ofFn word) = _
  rw [← auxiliarySlot_coordinateSlot]
  congr 1
  exact funext (parameterJetAux_apply f k t (coordinateSlot q))

private theorem onBranch_timeL2JetsOn_of_spatialWord {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d)
    {S : ℝ → Space3 → ℝ} (hc : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => S p.1 p.2)
      (I ×ˢ (univ : Set Space3))) (q : SmallBranch.AuxCoordinate)
    (he : ∀ k t, 1 ≤ k → k ≤ 2 → t ∈ I →
      (fun x => iteratedDeriv k (S · x) t) =
        SmallBranch.derivative (parameterJetAux (fun s => solve (y + s • v)) k t) q) :
    TimeL2JetsOn I (max (max (B 1) (B 2)) 0) S := by
  refine ⟨hc, fun k hk₁ hk₂ t ht => ?_⟩
  rw [he k t hk₁ hk₂ ht]
  obtain ⟨hmem, hb⟩ := onBranch_parameterJet_spatial_memLp h hy hv hn (hnear t ht) k q
  refine ⟨hmem, ?_⟩
  have hB : B k ≤ max (B 1) (B 2) := by
    interval_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [toReal_eLpNorm, ENNReal.toReal_ofReal'] at hle
  exact hle.trans (max_le_max_right 0 hB)

/-- Joint C⁴ regularity of the selected auxiliary lift is sufficient for
uniform pointwise bounds on both of its first two time derivatives, on
any open interval in the normalized order-six chart. The theorem uses
the chart's own mixed derivative bounds and stationary spatial slices. -/
theorem onBranch_auxValue_timeJets_bounded {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hI : IsOpen I) (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d)
    (q : Fin 8)
    (hjoint : ContDiffOn ℝ 4 (fun p : ℝ × Space3 =>
      auxiliarySlot (solve (y + p.1 • v)) (coordinateSlot q) p.2)
      (I ×ˢ (univ : Set Space3))) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ I, ∀ x,
      ‖deriv (fun s => auxiliarySlot (solve (y + s • v)) (coordinateSlot q) x) t‖ ≤ L ∧
      ‖deriv (deriv (fun s => auxiliarySlot (solve (y + s • v)) (coordinateSlot q) x)) t‖ ≤ L := by
  let F (t : ℝ) := auxiliarySlot (solve (y + t • v)) (coordinateSlot q)
  let H (p : ℝ × Space3) := F p.1 p.2
  let C := max (max (B 1) (B 2)) 0
  have hF : ContDiffOn ℝ 4 H (I ×ˢ (univ : Set Space3)) := hjoint
  have hC : 0 ≤ C := le_max_right _ _
  have hslice (t : ℝ) (ht : t ∈ I) : ContDiff ℝ 2 (F t) ∧ MemLp (F t) 6 volume := by
    have hs : SmoothEnergy (y+t • v) := fun m => x_add (hy m) (x_smul t (hv m))
    have hstat := (h.2 _ hs (hnear t ht)).1
    have hf := auxiliarySlot_mem (solve (y+t • v)) (coordinateSlot q)
    exact ⟨(hstat.regular _ hf).1 2, hstat.dirichlet _ hf⟩
  have hG (i : Axis) : ContDiffOn ℝ 3 (fun p : ℝ × Space3 => partialD (F p.1) i p.2)
      (I ×ˢ (univ : Set Space3)) := contDiffOn_partialD_of_joint hI (n := 3) hF i
  have hcomm (i : Axis) (k : ℕ) (hk : k ≤ 2) {t : ℝ} (ht : t ∈ I) (x : Space3) :
      iteratedDeriv k (fun s => partialD (F s) i x) t =
        partialD (fun z => iteratedDeriv k (F · z) t) i x := by
    exact iteratedDeriv_partialD_of_joint hI k
      (hF.of_le (by exact_mod_cast (show 1 + k ≤ 4 by omega))) ht x i
  have hg (i : Axis) : TimeL2JetsOn I C (fun t => partialD (F t) i) := by
    apply onBranch_timeL2JetsOn_of_spatialWord h hy hv hn hnear
      ((hG i).of_le (by norm_num)) (q, ⟨0, fun _ => i⟩)
    intro k t _ hk ht
    rw [parameterJet_spatial_word]
    funext x
    simpa only [List.ofFn_succ, List.ofFn_zero, spatialDerivative, List.foldr_cons, List.foldr_nil]
      using hcomm i k hk ht x
  have hh (i j : Axis) : TimeL2JetsOn I C (fun t => partialD (partialD (F t) i) j) := by
    let w : Fin 2 → Axis := Fin.cases j (fun _ => i)
    have hword : List.ofFn w = [j,i] := by
      simp [w, List.ofFn_succ]
    have hc := contDiffOn_partialD_of_joint hI (n := 2) (hG i) j
    apply onBranch_timeL2JetsOn_of_spatialWord h hy hv hn hnear hc (q, ⟨1, w⟩)
    intro k t _ hk ht
    rw [parameterJet_spatial_word, hword]
    funext x
    have he := iteratedDeriv_partialD_of_joint hI k
      ((hG i).of_le (by exact_mod_cast (show 1 + k ≤ 3 by omega))) ht x j
    simp_rw [hcomm i k hk ht] at he
    exact he
  exact norm_value_timeJets_of_spatial_jets hI hC (hF.of_le (by norm_num)) hslice hg hh


end QG.Scalar.Geometry.Dirichlet
