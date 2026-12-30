import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Vacuum expectations of words in distinct commuting station copies. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

set_option autoImplicit false

theorem stationCopyFactor {H : Hilbert} {ι : Type} {K : ι → Hilbert}
    (J : ∀ i, Split H (K i) H) (o : H.E) (ho : ‖o‖ = 1)
    (z : ∀ i, (K i).E) (hJ : ∀ i, (J i).pair o (z i) = o)
    (hc : ∀ i j, i ≠ j → ∀ A B, Commute ((J i).left.pull A) ((J j).left.pull B))
    (A : ι → Op H) (l : List ι) (hl : l.Nodup) :
    ev o (l.map (fun i => (J i).left.pull (A i))).prod =
      (l.map (fun i => ev o (A i))).prod := by
  have hUnit : ⟪o, o⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, ho]
  induction l with
  | nil => simpa [ev] using hUnit
  | cons i l ih =>
    obtain ⟨hNotMem, hNodup⟩ := List.nodup_cons.mp hl
    let T := (l.map (fun j => (J j).left.pull (A j))).prod
    have hComm (B : Op H) : Commute T ((J i).left.pull B) := by
      apply Commute.symm
      apply Commute.list_prod_right
      intro C hC
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hC
      exact hc i j (fun hij => hNotMem (hij ▸ hj)) B (A j)
    let S := sandwich (pairWith (swapLegs (J i)) o) T
    have hS : (J i).right.pull S = T :=
      left_of_commute (swapLegs (J i)) o ho T hComm
    have hTail : ev o T = ⟪z i, S (z i)⟫_ℂ := by
      calc
        _ = ⟪(J i).pair o (z i), (J i).right.pull S ((J i).pair o (z i))⟫_ℂ := by
          simp only [ev, hJ i, hS]
        _ = _ := by rw [(J i).second, (J i).inner, hUnit, one_mul]
    change ev o ((J i).left.pull (A i) * T) = ev o (A i) * (l.map (fun j => ev o (A j))).prod
    calc
      _ = ⟪(J i).pair o (z i),
          ((J i).left.pull (A i) * (J i).right.pull S) ((J i).pair o (z i))⟫_ℂ := by
        simp only [ev, hJ i, hS]
      _ = ev o (A i) * ⟪z i, S (z i)⟫_ℂ := by
        simp only [mul_apply_eq_comp, (J i).second, (J i).first, (J i).inner, ev]
      _ = _ := by rw [← hTail, ih hNodup]

end QG.Scalar.Measurements.Stations
