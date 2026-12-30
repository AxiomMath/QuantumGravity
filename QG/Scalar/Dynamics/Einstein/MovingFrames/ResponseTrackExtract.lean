import QG.Scalar.Dynamics.Einstein.Response.ResponseEntry
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRestriction

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- At each signed step, keep the entry invariant at the last prefix
and restrict the earlier entries and comparisons to the retained indices. -/
theorem response_track_extract {c : Constants} {x : Realized c} (w : Field x)
    (e : Canonical.Background x) {L b : ℕ → ℝ}
    (P : (ℕ → ℕ) → History → (ℕ → Amp) → Prop) (hZero : P id [] 0)
    (hData : ∀ φ, StrictMono φ → ∀ d u, P φ d u →
      BroadEntry c (L ∘ φ) (b ∘ φ) u ∧
      Tendsto (fun n => xNorm 0 (toEnergy c (u n) - Canonical.follow e (scaled (b (φ n)) d)) /
        (b (φ n))^2) atTop (𝓝 0))
    (hNext : ∀ φ, StrictMono φ → ∀ d u, P φ d u → ∀ z T,
      ∃ (ψ : ℕ → ℕ) (v : ℕ → Amp), StrictMono ψ ∧
        P (φ ∘ ψ) (d ++ [(z,T)]) v ∧
        ResponseStep w (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) (u ∘ ψ) z T v) :
    ∀ d, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ResponseBroadTrack w e (L ∘ φ) (b ∘ φ) d := by
  have tracks (d : History) : ∃ (φ : ℕ → ℕ) (u : ℕ → ℕ → Amp),
      StrictMono φ ∧ u 0 = 0 ∧ P φ d (u d.length) ∧
      (∀ i ≤ d.length, BroadEntry c (L ∘ φ) (b ∘ φ) (u i)) ∧
      ∀ i (hi : i < d.length),
        ResponseStep w (L ∘ φ) (b ∘ φ) (u i) d[i].1 d[i].2 (u (i+1)) := by
    induction d using List.reverseRecOn with
    | nil =>
      refine ⟨id, fun _ => 0, strictMono_id, rfl, hZero, ?_, ?_⟩
      · intro i hi
        exact (hData id strictMono_id [] 0 hZero).1
      · intro i hi
        exact (Nat.not_lt_zero i hi).elim
    | append_singleton d a ih =>
      obtain ⟨φ, u, hφ, huZero, hLast, hEntry, hSteps⟩ := ih
      obtain ⟨ψ, v, hψ, hv, hStep⟩ :=
        hNext φ hφ d (u d.length) hLast a.1 a.2
      let u' (i : ℕ) := if i = d.length + 1 then v else u i ∘ ψ
      have hOld {i : ℕ} (hi : i ≤ d.length) : u' i = u i ∘ ψ := ite_eq_right (by omega)
      have hNew : u' (d.length + 1) = v := ite_eq_left rfl
      have hLength : (d ++ [a]).length = d.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      refine ⟨φ ∘ ψ, u', hφ.comp hψ, ?_, ?_, ?_, ?_⟩
      · simp only [hOld (Nat.zero_le _), huZero]
        rfl
      · rw [hLength, hNew]
        exact hv
      · intro i hi
        by_cases hiOld : i ≤ d.length
        · rw [hOld hiOld]
          exact (hEntry i hiOld).subseq hψ.tendsto_atTop
        · have hiLast : i = d.length + 1 := by omega
          rw [hiLast, hNew]
          exact (hData (φ ∘ ψ) (hφ.comp hψ) (d ++ [a]) v hv).1
      · intro i hi
        by_cases hiOld : i < d.length
        · rw [List.getElem_append_left hiOld, hOld hiOld.le, hOld (Nat.succ_le_of_lt hiOld)]
          obtain ⟨V, hV⟩ := hSteps i hiOld
          exact ⟨V ∘ ψ, response_comparison_subseq hV hψ.tendsto_atTop⟩
        · have hiLast : i = d.length := by omega
          subst i
          simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            hOld le_rfl, hNew] using hStep
  intro d
  obtain ⟨φ, u, hφ, huZero, hLast, hEntry, hSteps⟩ := tracks d
  let y (i n : ℕ) := toEnergy c (u i n)
  refine ⟨φ, hφ, y, ?_, ?_, ?_, (hData φ hφ d (u d.length) hLast).2, ?_⟩
  · intro n
    funext k
    simp only [y, huZero, Pi.zero_apply, toEnergy, weightedAmp, smul_zero]
  · intro i hi
    exact .of_forall fun n => (amplitude_congr (toAmp_toEnergy c (u i n))).mpr
      ((hEntry i hi).input.valid n)
  · exact .of_forall fun n => (QG.Scalar.Laboratory.newton_energy_label c 0
      ((hEntry _ le_rfl).input.valid n) ((hEntry _ le_rfl).input.weighted n 1)).1
  · intro i hi
    obtain ⟨V, hV⟩ := hSteps i hi
    refine ⟨V, ?_⟩
    simpa only [y, waitTime, scaled, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] using hV

end QG.Scalar.Fields
