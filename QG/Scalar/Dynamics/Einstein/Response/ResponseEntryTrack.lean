import QG.Scalar.Dynamics.Einstein.Response.ResponseEntry

/-! Assembling a broad track from the entry invariant on history prefixes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- A prefix invariant with one signed cut step extends the zero entry
to a broad track for every finite history. -/
theorem response_track_of_steps {c : Constants} {x : Realized c} (w : Field x)
    (e : Canonical.Background x) {L b : ℕ → ℝ}
    (P : History → (ℕ → Amp) → Prop) (hZero : P [] 0)
    (hData : ∀ d u, P d u → BroadEntry c L b u ∧
      Tendsto (fun n => xNorm 0 (toEnergy c (u n) - Canonical.follow e (scaled (b n) d)) /
        (b n)^2) atTop (𝓝 0))
    (hNext : ∀ d u, P d u → ∀ z T, ∃ v, P (d ++ [(z,T)]) v ∧ ResponseStep w L b u z T v) :
    ∀ d, ResponseBroadTrack w e L b d := by
  have tracks (d : History) : ∃ u : ℕ → ℕ → Amp,
      u 0 = 0 ∧ (∀ i ≤ d.length, P (d.take i) (u i)) ∧
        ∀ i (hi : i < d.length), ResponseStep w L b (u i) d[i].1 d[i].2 (u (i+1)) := by
    induction d using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => 0, rfl, fun _ _ => by simpa only [List.take_nil] using hZero, ?_⟩
      intro i hi
      exact (Nat.not_lt_zero i hi).elim
    | append_singleton d a ih =>
      obtain ⟨u, huZero, hPrefix, hSteps⟩ := ih
      have hLast : P d (u d.length) := by simpa only [List.take_length] using hPrefix _ le_rfl
      obtain ⟨v, hv, hStep⟩ := hNext d (u d.length) hLast a.1 a.2
      let u' (i : ℕ) := if i = d.length + 1 then v else u i
      have hOld {i : ℕ} (hi : i ≤ d.length) : u' i = u i := ite_eq_right (by omega)
      have hNew : u' (d.length + 1) = v := ite_eq_left rfl
      have hLength : (d ++ [a]).length = d.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      refine ⟨u', (hOld (Nat.zero_le _)).trans huZero, ?_, ?_⟩
      · intro i hi
        by_cases hiOld : i ≤ d.length
        · rw [List.take_append_of_le_length hiOld, hOld hiOld]
          exact hPrefix i hiOld
        · have hiLast : i = d.length + 1 := by omega
          rw [hiLast, hNew, ← hLength, List.take_length]
          exact hv
      · intro i hi
        by_cases hiOld : i < d.length
        · rw [List.getElem_append_left hiOld, hOld hiOld.le, hOld (Nat.succ_le_of_lt hiOld)]
          exact hSteps i hiOld
        · have hiLast : i = d.length := by omega
          subst i
          simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            hOld le_rfl, hNew] using hStep
  intro d
  obtain ⟨u, huZero, hPrefix, hSteps⟩ := tracks d
  let y (i n : ℕ) := toEnergy c (u i n)
  have hEntry (i : ℕ) (hi : i ≤ d.length) : BroadEntry c L b (u i) :=
    (hData _ _ (hPrefix i hi)).1
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    funext k
    simp only [y, huZero, Pi.zero_apply, toEnergy, weightedAmp, smul_zero]
  · intro i hi
    exact .of_forall fun n => (amplitude_congr (toAmp_toEnergy c (u i n))).mpr
      ((hEntry i hi).input.valid n)
  · exact .of_forall fun n => (QG.Scalar.Laboratory.newton_energy_label c 0
      ((hEntry _ le_rfl).input.valid n) ((hEntry _ le_rfl).input.weighted n 1)).1
  · have hLast : P d (u d.length) := by simpa only [List.take_length] using hPrefix _ le_rfl
    exact (hData _ _ hLast).2
  · intro i hi
    obtain ⟨V, hV⟩ := hSteps i hi
    refine ⟨V, ?_⟩
    simpa only [y, waitTime, scaled, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] using hV

end QG.Scalar.Fields
