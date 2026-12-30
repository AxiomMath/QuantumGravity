import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadTrack
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRestriction

/-! Simultaneous broad tracks for the histories of a finite marked list. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {L b : ℕ → ℝ} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

/-- All parts of a track persist on a cofinal sequence of indices. -/
theorem ResponseBroadTrack.subseq {d : History} {φ : ℕ → ℕ}
    (h : ResponseBroadTrack w e L b d) (hφ : Tendsto φ atTop atTop) :
    ResponseBroadTrack w e (L ∘ φ) (b ∘ φ) d := by
  obtain ⟨y, hZero, hValid, hLast, hClose, hStep⟩ := h
  refine ⟨fun i => y i ∘ φ, fun n => hZero (φ n),
    fun i hi => hφ.eventually (hValid i hi), hφ.eventually hLast, hClose.comp hφ, ?_⟩
  intro i hi
  obtain ⟨V, hV⟩ := hStep i hi
  exact ⟨V ∘ φ, response_comparison_subseq hV hφ⟩

/-- One track for each history occurring in the list supplies the broad datum. -/
theorem response_broad_datum_of_marked_tracks (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : ComovingPrice x x.J.symm) (s : TestsAtMarks)
    (hb : SmallSignal L b)
    (h : ∀ d ∈ s.map Prod.fst, ResponseBroadTrack w e L b d) : ResponseBroadDatum w e s L b := by
  classical
  let y (d : History) : ℕ → ℕ → Amp :=
    if hd : d ∈ s.map Prod.fst then Classical.choose (h d hd) else fun _ _ => 0
  refine response_broad_datum_of_runs w hx hF hJ hb ⟨fun n d => y d d.length n, ?_⟩
  intro a ha
  have hd : a.1 ∈ s.map Prod.fst := List.mem_map_of_mem ha
  obtain ⟨hZero, hValid, hLast, hClose, hStep⟩ := Classical.choose_spec (h a.1 hd)
  simp only [y, dite_eq_left hd]
  exact ⟨hLast.and (hValid _ le_rfl), hClose,
    response_broad_run w (b := b) hx hb.1 (d := a.1) hZero hValid hStep⟩

/-- Further extraction for each individual history gives a single strict
subsequence on which the entire marked list has a broad datum. -/
theorem response_broad_datum_extract (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : ComovingPrice x x.J.symm) (s : TestsAtMarks)
    (hb : SmallSignal L b)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ d, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ResponseBroadTrack w e (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ResponseBroadDatum w e s (L ∘ φ) (b ∘ φ) := by
  have simultaneous (ds : List History) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ d ∈ ds,
        ResponseBroadTrack w e (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) d := by
    induction ds generalizing φ with
    | nil => exact ⟨id, strictMono_id, fun _ hd => (List.not_mem_nil hd).elim⟩
    | cons d ds ih =>
      obtain ⟨ψ, hψ, hHead⟩ := h φ hφ d
      obtain ⟨χ, hχ, hTail⟩ := ih (φ ∘ ψ) (hφ.comp hψ)
      refine ⟨ψ ∘ χ, hψ.comp hχ, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hHead.subseq hχ.tendsto_atTop
      · exact hTail a ha
  obtain ⟨φ, hφ, hTracks⟩ := simultaneous (s.map Prod.fst) id strictMono_id
  exact ⟨φ, hφ, response_broad_datum_of_marked_tracks hx hF hJ s
    ⟨hb.1.comp hφ.tendsto_atTop, hb.2.comp hφ.tendsto_atTop⟩ hTracks⟩

end QG.Scalar.Fields
