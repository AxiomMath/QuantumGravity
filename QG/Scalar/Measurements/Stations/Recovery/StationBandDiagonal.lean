import QG.Scalar.Measurements.Stations.Recovery.StationBandLocal
import QG.Scalar.Measurements.Stations.Recovery.StationBandCompression

/-! Spectator occupations do not affect a diagonal spectator entry. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Canonical QG.Canonical.Stations

open private stationCountMove_adjoint_column from QG.Scalar.Measurements.Stations.Writing.StationCountMove

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

/-- A single-band operator has the same entry at every common spectator occupation. -/
theorem bandDiagonal (y : B.idle.E) (F : Fin k.s → Op B.rest)
    (h : ∀ j, B.BandLocal j (F j)) :
    ∃ f : Fin k.s → StationBandPattern k → StationBandPattern k → ℂ,
      ∀ j a b, (∀ i, i ≠ j → a i = b i) →
        ⟪B.bandInput y a,F j (B.bandInput y b)⟫_ℂ = f j (a j) (b j) := by
  let embed (j : Fin k.s) (t : StationBandPattern k) :=
    Function.update (fun _ => (0 : StationBandPattern k)) j t
  refine ⟨fun j p q => ⟪B.bandInput y (embed j p), F j (B.bandInput y (embed j q))⟫_ℂ, ?_⟩
  intro j a b hab
  let cols := stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit
  let reader := stationEquipmentBasis A.layout.Ports A.layout.Keys (StationRows.Group k A.layout.rows)
    (StationReaderSlot T.records) ((0,fun _ => true),B.reader.nominal)
  let u (p : k.Ports → ℕ) : B.rest.E :=
    B.U.pair (B.X.pair (cols.V (p,fun _ => true) (ket B.writer.nominal)) reader) y
  have hu (t : Fin k.s → StationBandPattern k) : u (stationBandNumber k t) = B.bandInput y t := by
    dsimp only [u, cols, bandInput, reader]
    rw [stationEquipmentColumns_ket]
  let move (i : k.Ports) (n m : ℕ) : Op B.rest :=
    B.U.left.pull (B.X.left.pull (stationNumberMove cols i n m))
  have hMove (i : k.Ports) (n m : ℕ) (p : k.Ports → ℕ) (hp : p i = n) :
      move i n m (u p) = u (changeNumber p i m) := by
    dsimp only [move, u]
    rw [B.U.first, B.X.first, stationNumberMove_apply, ite_eq_left hp]
  have hAdj (i : k.Ports) (n m : ℕ) (p : k.Ports → ℕ) (hp : p i = m) :
      (move i n m).adjoint (u p) = u (changeNumber p i n) := by
    dsimp only [move, u]
    rw [← pullAdjoint B.U.left.toOperation, ← pullAdjoint B.X.left.toOperation, B.U.first,
      B.X.first, stationCountMove_adjoint_column, ite_eq_left hp]
  have hStep (i : k.Ports) (hi : i.2.1 ≠ j)
      (p q : k.Ports → ℕ) (hpq : p i = q i) :
      ⟪u p, F j (u q)⟫_ℂ = ⟪u (changeNumber p i 0), F j (u (changeNumber q i 0))⟫_ℂ := by
    let R := move i 0 (p i)
    have hRight : R (u (changeNumber q i 0)) = u q := by
      dsimp only [R]
      rw [hMove _ _ _ _ (by simp [changeNumber])]
      simp only [changeNumber, Function.update_idem, hpq, Function.update_eq_self]
    have hComm : Commute (F j) R := (h j).2.2.2 i hi 0 (p i)
    calc
      ⟪u p, F j (u q)⟫_ℂ = ⟪u p, F j (R (u (changeNumber q i 0)))⟫_ℂ := by rw [hRight]
      _ = ⟪u p, R (F j (u (changeNumber q i 0)))⟫_ℂ :=
        congrArg (fun z => ⟪u p,z⟫_ℂ)
          (congrArg (fun G : Op B.rest => G (u (changeNumber q i 0))) hComm.eq)
      _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left, hAdj _ _ _ _ rfl]
  let p := stationBandNumber k a
  let q := stationBandNumber k b
  let cut (s : Finset k.Ports) (v : k.Ports → ℕ) (i : k.Ports) :=
    if i ∈ s then 0 else v i
  have hCut (s : Finset k.Ports) (hs : ∀ i ∈ s, i.2.1 ≠ j) :
      ⟪u p, F j (u q)⟫_ℂ = ⟪u (cut s p), F j (u (cut s q))⟫_ℂ := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s his ih =>
      have hi := hs i (Finset.mem_insert_self i s)
      have hv : cut s p i = cut s q i := by
        simp only [cut, ite_eq_right his, p, q, stationBandNumber, hab _ hi]
      have hInsert (v : k.Ports → ℕ) : changeNumber (cut s v) i 0 = cut (insert i s) v := by
        funext l
        by_cases hl : l = i
        · subst l
          simp [changeNumber, cut]
        · simp [changeNumber, cut, hl]
      rw [ih (fun l hl => hs l (Finset.mem_insert_of_mem hl)), hStep i hi _ _ hv, hInsert, hInsert]
  let outside : Finset k.Ports := Finset.univ.filter (fun i : k.Ports => i.2.1 ≠ j)
  have hOutside (t : Fin k.s → StationBandPattern k) :
      cut outside (stationBandNumber k t) = stationBandNumber k (embed j (t j)) := by
    funext i
    by_cases hi : i.2.1 = j
    · simp [cut, outside, stationBandNumber, embed, hi]
    · simp [cut, outside, stationBandNumber, embed, hi]
  have hFinal := hCut outside (fun i hi => (Finset.mem_filter.mp hi).2)
  change ⟪u (stationBandNumber k a),F j (u (stationBandNumber k b))⟫_ℂ =
    ⟪u (cut outside (stationBandNumber k a)),F j (u (cut outside (stationBandNumber k b)))⟫_ℂ at hFinal
  simpa only [hOutside, hu] using hFinal

end StationSharpRows

end QG.Scalar.Measurements.Stations
