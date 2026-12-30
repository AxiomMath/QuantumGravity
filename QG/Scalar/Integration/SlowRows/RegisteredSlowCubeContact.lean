import QG.Scalar.Integration.SlowRows.RegisteredSlowContactAction
import QG.Scalar.Integration.SlowRows.RegisteredSlowLocalIntegral
import QG.Scalar.Integration.SlowRows.RegisteredSlowNormalized

/-! One physical triple of cosine modes, including coincidences.
Every removal is summed once per distinct mode. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (legEnergy)
open private slow_particleCut_count from QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Matrix element of the three translated creators with the occupied
correction on the input. The spatial measure is normalized by (2π)³. -/
def slowCubeForm (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (k M : ℕ) (u v : completedHilbert.E) : ℂ :=
  let T := wickVertexCubeColumns C l completedSectors
  let s := wickVertexCubeSlot l
  let P (m : ℕ) := (slowAnnularCount c (slowCubeLo c) (slowCubeHi c) k).P {(m : ℝ)}
  let V := fieldLocalInput completedSectors c.hbar
  (∫ b : Space3, ⟪V b (P (M+3) u),
    slowThreeCreatorOp T M (s 0) (s 1) (s 2)
      (slowMiddleDiagonal T k M (V b (P M v)))⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)

/-- Exact sharp raising block of a single cube triple with simultaneous
signed action, uniform norm bound and readback on every total prefix. -/
theorem slow_cube_contact (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {k : ℕ} (hk : 2 ≤ r k)
    (hl : ∀ j, ∃ p ∈ WickVertexShellCell.region
      (⟨(l j).ring, (l j).cell⟩ : WickVertexShellCell N),
        p ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k)) (M : ℕ) :
    let P (m : ℕ) := (slowAnnularCount c (slowCubeLo c) (slowCubeHi c) k).P {(m : ℝ)}
    ∃ U : Op completedHilbert, U ∈ slowActions c ∧ ‖U‖ ≤ 3 * slowCubePrice N k M ∧
      P (M+3) * U * P M = U ∧ ∀ d u v,
        ⟪u, U (particleCut completedSectors d v)⟫_ℂ =
          slowCubeForm c C l k M u (particleCut completedSectors d v) := by
  intro P
  let s := wickVertexCubeSlot l
  let a := slowCubeLabel l
  have ha (q : Fin (wickVertexCubeDimension l)) :
      ∃ p ∈ WickVertexShellCell.region (⟨(a q).ring, (a q).cell⟩ : WickVertexShellCell N),
        p ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k) := by
    obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective l q
    unfold a
    rw [slowCubeLabel_slot]
    exact hl j
  choose Y hY using fun q => slow_normalized_contact c C l (a (s 0)) (a q) hk
    (ha (s 0)) (ha q) M q (s 1) (s 2)
  refine ⟨∑ q, Y q, ?_, ?_, ?_, ?_⟩
  · exact (slowActions c).sum_mem fun q _ => slow_contact_actions c (slowCubeLo c) (slowCubeHi c)
      C l (a (s 0)) (a q) k M q (s 1) (s 2) (Y q) (hY q).2.2.1 (hY q).2.2.2
  · have hCard : Fintype.card (Fin (wickVertexCubeDimension l)) ≤ 3 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ (wickVertexCubeSlot_surjective l)
    calc
      _ ≤ ∑ q, ‖Y q‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Fin (wickVertexCubeDimension l), slowCubePrice N k M :=
        Finset.sum_le_sum fun q _ => (hY q).1
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (slowCubePrice_nonneg N k M)
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => (hY q).2.1
  · intro d u v
    let F := particleCut completedSectors d
    have hComm : Commute (P M) F :=
      slow_annular_number c (slowCubeLo c) (slowCubeHi c) k (measurableSet_singleton _) d
    have hLow : P M (F v) ∈ orderedLow completedSectors d := by
      rw [show P M (F v) = F (P M v) from DFunLike.congr_fun hComm.eq v]
      intro n hn
      exact (slow_particleCut_count completedSectors d n (P M v)).1.trans (ite_eq_right (by omega))
    let ann := legEnergy c ⁻¹'
      Icc (slowCubeLo c / (r k * Real.sqrt (Real.log (r k)))) (slowCubeHi c / r k)
    have hAnn : MeasurableSet ann := Canonical.CellRegion.legEnergy_measurable c measurableSet_Icc
    have hMode (q : Fin (wickVertexCubeDimension l)) :
        ∀ᵐ p ∂volume, p ∉ ann → wickVertexCubeModes C l q p = 0 :=
      ae_of_all _ fun _ hp => slow_cube_mode_zero_off C c hk (a q) (ha q) hp
    have hFixed : P M (P M (F v)) = P M (F v) := by
      let A := slowAnnularCount c (slowCubeLo c) (slowCubeHi c) k
      have he : P M * P M = P M :=
        (A.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _)).symm.trans
          (congrArg A.P (inter_self _))
      exact DFunLike.congr_fun he (F v)
    rw [sum_apply, inner_sum]
    exact (Finset.sum_congr rfl fun q _ => (hY q).2.2.1 u (F v)).trans
      (slow_local_integral completedSectors c.quantum.ne' C l hAnn hMode k M
        (s 0) (s 1) (s 2) (P (M+3) u) (P M (F v)) hLow hFixed)

end QG.Scalar.Integration.RegisteredSplitting
