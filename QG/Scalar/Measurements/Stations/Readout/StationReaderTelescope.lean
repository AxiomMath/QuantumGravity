import QG.Scalar.Measurements.Stations.Readout.StationReaderClock

/-! Chronological addition of completed errors through the true unitary suffix. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

open private stationOrder from QG.Scalar.Measurements.Stations.Pulses.StationPredictionPath

def stationEnabledRows (D : Reader w S A T) (mask : Mask) (r : Record)
    (hr : r ∈ T.records) : List Row :=
  (stationOrder (Finset.univ.filter (rowEnabled T D.date D.allow mask r))
    (D.date r) (stationDate_injective D r hr)).choose

theorem stationEnabledRows_spec (D : Reader w S A T) (mask : Mask) (r : Record)
    (hr : r ∈ T.records) :
    let l := stationEnabledRows D mask r hr
    l.Pairwise (fun i j => D.date r i < D.date r j) ∧
    (∀ i, i ∈ l ↔ rowEnabled T D.date D.allow mask r i) ∧
    l.length ≤ Fintype.card Row := by
  intro l
  obtain ⟨hs,hm⟩ := (stationOrder (Finset.univ.filter (rowEnabled T D.date D.allow mask r))
    (D.date r) (stationDate_injective D r hr)).choose_spec
  have hn : l.Nodup := hs.imp fun h he => h.ne (congrArg (D.date r) he)
  refine ⟨hs, fun i => (hm i).trans (by simp), ?_⟩
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_univ _

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

def received (mask : Mask) (r : Record) (hr : r ∈ T.records) : Unitary Y Y :=
  (stationEnabledRows D mask r hr).foldl (fun v j => v.trans (B.read mask r j)) B.written

/-- A single global phase works on the full bare space, including all
untouched registers. The empty list includes every vetoed record. -/
theorem readerTelescope (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) (mask : Mask) (r : Record)
    (hr : r ∈ T.records) (V : ℝ → Unitary Y Y)
    (hV : StationSolution (B.readerDrive sh sectors basis hx mask r) T.finish V) {η : ℝ}
    (hstep : ∀ i, rowEnabled T D.date D.allow mask r i →
      ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ u ∈ B.before mask r hr i '' B.inputs,
        ‖readerLocal D V r i D.σ u - q • B.read mask r i u‖ ≤ η) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ B.inputs,
      ‖V P.time (B.written v) - q • B.received mask r hr v‖ ≤
        ((stationEnabledRows D mask r hr).length:ℝ) * η := by
  let t := D.date r
  let enabled := rowEnabled T D.date D.allow mask r
  have hσ : 0 < D.σ := D.pulseLaw.1
  have hwin (i) := (D.place.2.2.2.2 r hr).1 i
  have hsep (i j : Row) (hij : t i < t j) : t i+D.σ ≤ t j-D.σ := by
    have h : 2*D.σ ≤ |t i-t j| :=
      (D.place.2.2.2.2 r hr).2.2 (fun he => hij.ne (congrArg t he))
    rw [abs_of_neg (sub_neg.mpr hij)] at h
    linarith only [h]
  let _ : Std.Irrefl (fun i j : Row => t i < t j) := ⟨fun _ => lt_irrefl _⟩
  let _ : Std.Antisymm (fun i j : Row => t i < t j) := ⟨fun _ _ h h' => (h.not_ge h'.le).elim⟩
  let partialRead (l : List Row) : Unitary Y Y :=
    l.foldl (fun v i => v.trans (B.read mask r i)) B.written
  have compare (l : List Row) (s : ℝ) (hs : T.finish ≤ s)
      (ho : l.Pairwise (fun i j => t i < t j))
      (ha : ∀ j ∈ l, enabled j ∧ t j+D.σ ≤ s)
      (hb : ∀ j, enabled j → j ∉ l → s ≤ t j-D.σ) :
      ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ B.inputs,
        ‖V s (B.written v) - q • partialRead l v‖ ≤ (l.length:ℝ) * η := by
    induction l using List.reverseRecOn generalizing s with
    | nil =>
      have hIdle := B.readerIdle sh sectors basis hx mask r V hV hs
        (fun j hj => Or.inl (hb j hj (by simp)))
      refine ⟨1, norm_one, fun v _ => ?_⟩
      rw [hIdle,hV.1,one_smul]
      simp [partialRead]
    | append_singleton l i ih =>
      obtain ⟨hi,hiEnd⟩ := ha i (by simp)
      obtain ⟨hSorted,_,hLess⟩ := List.pairwise_append.mp ho
      have hLt (j) (hj : j ∈ l) : t j < t i := hLess j hj i (by simp)
      have hLeft (j) (hj : j ∈ l) : enabled j ∧ t j+D.σ ≤ t i-D.σ :=
        ⟨(ha j (List.mem_append_left _ hj)).1,hsep j i (hLt j hj)⟩
      have hRight (j) (hj : enabled j) (hn : j ∉ l) : t i-D.σ ≤ t j-D.σ := by
        by_cases he : j = i
        · rw [he]
        have hb' := hb j hj (by simp [hn,he])
        linarith only [hiEnd,hb',hσ]
      have hEarlier : l = stationEarlier D mask r hr i := by
        refine hSorted.eq_of_mem_iff (stationEarlier_pairwise D mask r hr i) ?_
        intro j
        rw [stationEarlier_mem]
        refine ⟨fun hj => ⟨(hLeft j hj).1,hLt j hj⟩,?_⟩
        rintro ⟨hj,hji⟩
        by_contra hn
        exact hji.not_ge ((sub_le_sub_iff_right _).mp (hRight j hj hn))
      have hIdle : V s = V (t i+D.σ) := by
        apply B.readerIdle sh sectors basis hx mask r V hV hiEnd
        intro j hj
        by_cases hm : j ∈ l ++ [i]
        · right
          rcases List.mem_append.mp hm with h | h
          · have hji := hLt j h
            exact add_le_add_left hji.le _
          · rw [List.mem_singleton.mp h]
        · exact Or.inl (hb j hj hm)
      obtain ⟨p,hp,hOld⟩ := ih (t i-D.σ) (hwin i).1.le hSorted hLeft hRight
      obtain ⟨q,hq,hNew⟩ := hstep i hi
      refine ⟨p*q,by rw [norm_mul,hp,hq,one_mul],fun v hv => ?_⟩
      have heq : partialRead l = B.before mask r hr i := by rw [hEarlier]; rfl
      let U := readerLocal D V r i D.σ
      have hEnd : V s (B.written v) = U (V (t i-D.σ) (B.written v)) := by
        rw [hIdle]
        exact (congrArg (V (t i+D.σ)) ((V (t i-D.σ)).symm_apply_apply _)).symm
      have hNext : partialRead (l ++ [i]) v = B.read mask r i (partialRead l v) := by
        simp only [partialRead, List.foldl_append, List.foldl_cons, List.foldl_nil,
          LinearIsometryEquiv.trans_apply]
      have hMember : partialRead l v ∈ B.before mask r hr i '' B.inputs := ⟨v,hv,by rw [heq]⟩
      rw [hEnd,hNext,mul_smul,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (U (p • partialRead l v)) _).trans
        (add_le_add ?_ ?_)
      · rw [← map_sub,U.norm_map]
        exact hOld v hv
      · rw [map_smul, ← smul_sub, norm_smul, hp, one_mul]
        exact hNew _ hMember
  obtain ⟨hs,hm,_⟩ := stationEnabledRows_spec D mask r hr
  exact compare _ P.time T.limits.2.1.le hs (fun i hi => ⟨(hm i).mp hi,(hwin i).2.1.le⟩)
    (fun i hi hn => (hn ((hm i).mpr hi)).elim)

end StationSharpRows

end QG.Scalar.Measurements.Stations
