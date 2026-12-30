import QG.Scalar.Geometry.MassVariation.MassRayGradientEnvelope
import QG.Scalar.Geometry.MassVariation.MassRayMixed

/-! A joint regularity supplier for the continuation's spatial L² envelopes. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical

private theorem parameterJet_first_derivative (f : ℝ → Aux) (k : ℕ) (t : ℝ)
    (q : Fin 8) (i : Axis) :
    SmallBranch.derivative (parameterJetAux f k t) (q, ⟨0, fun _ => i⟩) =
      partialD (fun x => iteratedDeriv k (fun s => auxiliarySlot (f s) (coordinateSlot q) x) t) i := by
  unfold SmallBranch.derivative
  change spatialDerivative ((auxFields (parameterJetAux f k t))[q.val]?.getD 0)
    (List.ofFn (fun _ : Fin 1 => i)) = _
  rw [← auxiliarySlot_coordinateSlot, List.ofFn_succ]
  simp only [List.ofFn_zero, spatialDerivative, List.foldr_cons, List.foldr_nil]
  rw [show auxiliarySlot (parameterJetAux f k t) (coordinateSlot q) =
    (fun x => iteratedDeriv k (fun s => auxiliarySlot (f s) (coordinateSlot q) x) t) from
      funext (parameterJetAux_apply f k t (coordinateSlot q))]

/-- Joint regularity of a selected physical auxiliary slot through order
(k+2) suffices for one Lebesgue L² envelope of its spatial gradient's
parameter jet of order (k) on a compact interval inside the chart. -/
theorem onBranch_gradient_jet_envelope_of_joint_contDiff
    {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    {v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hI : IsOpen I) {l r t₀ : ℝ} (ht₀ : t₀ ∈ Icc l r) (hsub : Icc l r ⊆ I)
    (hnear : ∀ t ∈ Icc l r, xNorm 6 (y + t • v - y) < d)
    (k : ℕ) (q : Fin 8) (i : Axis)
    (hjoint : ContDiffOn ℝ ((2 + k : ℕ) : WithTop ℕ∞)
      (fun p : ℝ × Space3 => auxiliarySlot (solve (y + p.1 • v)) (coordinateSlot q) p.2)
      (I ×ˢ (univ : Set Space3))) :
    ∃ G : Space3 → ℝ, MemLp G 2 volume ∧
      ∀ᵐ x ∂volume, ∀ t ∈ Icc l r,
        ‖iteratedDeriv k (fun s => partialD (auxiliarySlot (solve (y + s • v)) (coordinateSlot q)) i x) t‖
          ≤ G x := by
  let F : ℝ × Space3 → ℝ := fun p => auxiliarySlot (solve (y + p.1 • v)) (coordinateSlot q) p.2
  have hmeas (j : ℕ) (hj : j ∈ ({k, k+1} : Set ℕ)) :
      AEStronglyMeasurable (fun p : ℝ × Space3 =>
        partialD (fun x => iteratedDeriv j (fun s => F (s,x)) p.1) i p.2)
        ((volume.restrict (Icc l r)).prod volume) := by
    have hle : 1 + j ≤ 2 + k := by
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      omega
    have hc := contDiffOn_iterated_timeDeriv_of_joint hI (n := 1) (k := j)
      (hjoint.of_le (by exact_mod_cast hle))
    have hs := continuousOn_partialD_of_joint_contDiff hI (by exact_mod_cast hc) i
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hs.mono (Set.prod_mono hsub Subset.rfl)).aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hh := onBranch_spatial_jet_envelope h hy hv hn ht₀ hnear k (q, ⟨0, fun _ => i⟩)
  simp only [parameterJet_first_derivative] at hh
  obtain ⟨G, hG, hb⟩ := hh (fun j hj => hmeas j hj) (.of_forall fun x t ht =>
    hasDerivAt_iterated_partialD_of_joint hI k hjoint (hsub ht) x i)
  refine ⟨G, hG, hb.mono fun x hx t ht => ?_⟩
  have he := iteratedDeriv_partialD_of_joint hI k
    (hjoint.of_le (by exact_mod_cast (show 1 + k ≤ 2 + k by omega))) (hsub ht) x i
  exact he ▸ hx t ht


end QG.Scalar.Geometry.Dirichlet
