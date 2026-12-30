import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

namespace QG.Scalar.Measurements.Stations

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι α : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] {K Y : Hilbert}

/-- Pair the installed read and write on each row in list order. -/
theorem StationCopies.pairWords (P : StationCopies x Z) (R : Split x.H K Y)
    (row : α → ι) (hr : Function.Injective row) (l : List α) (hl : l.Nodup)
    (D W : α → Op Y)
    (h : ∀ i j, i ≠ j → StationEquipmentApart R (D i) (W j)) :
    let install := fun i => ((P.own (row i)).install R).left.pull
    (l.map (fun i => install i (D i))).prod * (l.map (fun i => install i (W i))).prod =
      (l.map (fun i => install i (D i * W i))).prod := by
  intro install
  induction l with
  | nil => simp
  | cons i l ih =>
    let reads := (l.map (fun j => install j (D j))).prod
    let writes := (l.map (fun j => install j (W j))).prod
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    have hComm : Commute reads (install i (W i)) := by
      apply Commute.list_prod_left
      intro A hA
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      exact P.independent R (fun e => hji (hr e)) (D j) (W i) (h j i hji)
    have hPair : install i (D i) * install i (W i) = install i (D i * W i) :=
      stationLeft_mul ((P.own (row i)).install R) (D i) (W i)
    simp only [List.map_cons, List.prod_cons]
    change (install i (D i) * reads) * (install i (W i) * writes) =
      install i (D i * W i) * _
    calc
      _ = install i (D i) * ((reads * install i (W i)) * writes) := by
        simp only [mul_assoc]
      _ = (install i (D i) * install i (W i)) * (reads * writes) := by
        rw [hComm.eq]
        simp only [mul_assoc]
      _ = _ := by rw [hPair, ih hl.tail]

end QG.Scalar.Measurements.Stations
