import QG.Scalar.Scattering.LateTime.Groups.LateGroupCross
import QG.Scalar.Scattering.LateTime.Waves.LateTreeSplit
import QG.Scalar.Scattering.LateTime.Waves.LateTreeOperations
import QG.Scalar.Scattering.Trees.Expansion.FastTreeCross

/-! The ordered actions on a finite family of grouped waves. A join
across different groups goes into the error before any further row. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

open private fastTreeCross_join_congr from QG.Scalar.Scattering.Trees.Expansion.FastTreeCross

/-- An ordered split preserves all original momenta, even for mixed
occupation inputs. -/
theorem late_flight_split :
    ∃ C ≥ (0 : ℝ), ∀ {n m : ℕ} {K : FastTreeKernel} {a b δ η B D : ℝ},
      δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ B → FastTreeRegular K → LateTreeRow K δ B →
      ∀ {v : ℝ → Sector (m+1)}, LateTreeFlight n a b δ η v D →
      LateTreeFlight n a b (δ^2/16) η (fun t => fastTreeSplit K (v t)) (C*B*D) := by
  obtain ⟨C,hC,h⟩ := late_tree_split
  refine ⟨C,hC,?_⟩
  intro n m K a b δ η B D hδ hB hreg hK v hv
  induction hv with
  | @mode ρ u D hD hp hu =>
    obtain ⟨_,hl,hne⟩ := h hδ hB hD hK hp.toLateTreeBox
    have hb : LateGroupBand (Fin.cons (ρ 0) ρ) (fastTreeSplit K u) a b := by
      intro k i hk
      obtain ⟨j,hj⟩ := hne k i hk
      rw [lateGrouped_split]
      exact hu _ j hj
    exact (LateTreeFlight.mode (by positivity) (hl hp) hb).congr
      (fun t => ae_of_all _ fun k => congrFun (late_group_split_mode K ρ u t).symm k)
  | @error u D hD hl h₀ he =>
    refine .error (by positivity) (fun t => hreg.split (hl t)) ?_ ?_
    · intro hn t
      simp [h₀ hn t,fastTreeSplit,funext_iff]
    · intro t ht
      have hη : 0 ≤ D*η := (norm_nonneg _).trans ((he t ht).size 0 (fun _ => sc))
      rw [mul_assoc (C*B)]
      exact (h hδ hB hη hK (he t ht)).1
  | @add u v D E _ _ ih ig =>
    rw [mul_add]
    exact (ih.add ig).congr fun t => ae_of_all _ (fun k => by
      funext i
      simp only [Pi.add_apply,fastTreeSplit,mul_add,Finset.sum_add_distrib])
  | congr _ he ih =>
    apply ih.congr
    intro t
    filter_upwards [(fastTreeIncident_quasi m).ae (he t)] with k hk
    funext i
    simp only [fastTreeSplit,hk]
  | mono _ hle ih => exact ih.mono (mul_le_mul_of_nonneg_left hle (by positivity))

private theorem late_flight_join_add {m : ℕ} {K : FastTreeKernel} (hK : FastTreeRegular K)
    {u v : Sector (m+2)} (hu : FastTreeL2 u) (hv : FastTreeL2 v) :
    fastTreeJoin K u + fastTreeJoin K v =ᵐ[volume] fastTreeJoin K (u+v) := by
  have ha {w : Sector (m+2)} (hw : FastTreeL2 w) :
      ∀ᵐ k ∂volume, ∀ i x y, Integrable (lateJoinEntry K w i x y k) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun x => ae_all_iff.mpr fun y =>
      hK.join_integrable hw i x y
  filter_upwards [ha hu,ha hv] with k h₁ h₂
  funext i
  simp only [fastTreeJoin,Pi.add_apply,mul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact (integral_add (h₁ i x y) (h₂ i x y)).symm

/-- Uniform over the spectator count and the cutoff prefix. Inside a
group the coefficient is integrated without any date dependence. -/
theorem late_flight_join :
    ∃ C ≥ (0 : ℝ), ∀ {n m : ℕ} {K : FastTreeKernel} {a b δ η B D : ℝ},
      δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ B → FastTreeRegular K → LateTreeRow K δ B →
      b ≤ 1 → η ∈ Ioc (0 : ℝ) 1 →
      ∀ {v : ℝ → Sector (m+2)}, LateTreeFlight n a b δ η v D →
      LateTreeFlight n a b (δ^2/16) η (fun t => fastTreeJoin K (v t)) (C*B*D) := by
  obtain ⟨C,hC,h⟩ := late_tree_join
  obtain ⟨P,hP,hcross⟩ := late_group_cross
  refine ⟨C+P,by positivity,?_⟩
  intro n m K a b δ η B D hδ hB hreg hK hb hη v hv
  have hη' := hη.1
  have hprice (D : ℝ) (hD : 0 ≤ D) : C*B*D ≤ (C+P)*B*D :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP) hB) hD
  induction hv with
  | @mode ρ u D hD hp hu =>
    by_cases he : ρ 0 = ρ 1
    · obtain ⟨_,hne,hl⟩ := h hδ hB hD hK hp.toLateTreeBox
      have hu' : LateGroupBand (Fin.tail ρ) (fastTreeJoin K u) a b := by
        intro k i hk
        obtain ⟨p,j,hj⟩ := hne k i hk
        rw [← lateGrouped_join ρ he k p]
        exact hu _ j hj
      exact ((LateTreeFlight.mode (by positivity) (hl hp).1 hu').congr
        (fun t => ae_of_all _ fun k => congrFun (late_group_join_mode K ρ he u t).symm k)).mono
          (hprice D hD)
    · have hle : P*B*D ≤ (C+P)*B*D :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hB) hD
      refine LateTreeFlight.mono (.error (by positivity)
        (fun t => hreg.join (late_group_mode_l2 (ρ := ρ) hD hp t)) ?_
        (fun t ht => hcross hδ hB hD hK hb hη ht he hu hp)) hle
      intro hn
      exact (he (Fin.ext (by omega))).elim
  | @error u D hD hl h₀ he =>
    refine LateTreeFlight.mono (.error (by positivity) (fun t => hreg.join (hl t)) ?_ ?_)
      (hprice D hD)
    · intro hn t
      simp [h₀ hn t,fastTreeJoin,funext_iff]
    · intro t ht
      rw [mul_assoc (C*B)]
      exact (h hδ hB (by positivity) hK (he t ht)).1
  | @add u v D E hu hv ih ig =>
    rw [mul_add]
    exact (ih.add ig).congr fun t => late_flight_join_add hreg (hu.l2 t) (hv.l2 t)
  | congr _ he ih => exact ih.congr fun t => fastTreeCross_join_congr K (he t)
  | mono _ hle ih => exact ih.mono (mul_le_mul_of_nonneg_left hle (by positivity))

end QG.Scalar.Scattering
