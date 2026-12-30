import QG.Scalar.Dynamics.Einstein.Response.ResponseObserved
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTrackList

/-! `sp:II:dy:shares`. Separate the two ranges of the scaled clock on arbitrary further
subsequences. Reading the phase from the actual vacuum makes both limits independent of
this split. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}

/-- On each sequence where the scaled clock tends to zero or stays
above a positive constant, each history may extract its own fitted track. -/
theorem response_broad_phase_of_extracted_tracks {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (W : Canonical.RadialDelay.Windows)
    (h : ∀ {L b}, SmallSignal L b → subpower atTop L (fun n => (b n)⁻¹) 0 →
      (Tendsto (fun n => (b n)^2*(1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
        ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2*(1+(W.stage ((L n)^5):ℝ))) →
      ∀ d, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ResponseBroadTrack w e (L ∘ φ) (b ∘ φ) d)
    (s : TestsAtMarks) (L : ℕ → ℝ) :
    ResponseBroadPhase w e s L := by
  intro b hs slow
  let clock (n : ℕ) := (b n)^2*(1+(W.stage ((L n)^5):ℝ))
  have small {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ,hs.2.comp hφ⟩
  have rate {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
      subpower atTop (L ∘ φ) (fun n => (b (φ n))⁻¹) 0 :=
    fun ε hε => hφ.eventually (slow ε hε)
  have pass {P : ℕ → Prop}
      (hp : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ResponseBroadDatum w e s (L ∘ φ) (b ∘ φ) →
        ∀ᶠ n in atTop, P (φ n)) : ∀ᶠ n in atTop, P n := by
    by_contra bad
    obtain ⟨φ,hφ,fail⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
    have ok (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
        (test : Tendsto (clock ∘ ψ) atTop (𝓝 0) ∨
          ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ clock (ψ n))
        (hFail : ∀ n, ¬ P (ψ n)) : False := by
      have tracks (θ : ℕ → ℕ) (hθ : StrictMono θ) (d : History) :
          ∃ χ : ℕ → ℕ, StrictMono χ ∧
            ResponseBroadTrack w e ((L ∘ ψ) ∘ θ ∘ χ) ((b ∘ ψ) ∘ θ ∘ χ) d := by
        have hIndex := hψ.tendsto_atTop.comp hθ.tendsto_atTop
        apply h (small hIndex) (rate hIndex) ?_ d
        rcases test with hZero | ⟨ε,hε,hLow⟩
        · exact Or.inl (hZero.comp hθ.tendsto_atTop)
        · exact Or.inr ⟨ε,hε,hθ.tendsto_atTop.eventually hLow⟩
      obtain ⟨χ,hχ,hDatum⟩ := response_broad_datum_extract hx hF hJ s
        (small hψ.tendsto_atTop) tracks
      obtain ⟨n,hn⟩ := (hp (ψ ∘ χ) (hψ.tendsto_atTop.comp hχ.tendsto_atTop) hDatum).exists
      exact hFail (χ n) hn
    by_cases hz : Tendsto (clock ∘ φ) atTop (𝓝 0)
    · exact ok φ hφ (Or.inl hz) fail
    have freq : ∃ ε > (0:ℝ), ∃ᶠ n in atTop, ε ≤ clock (φ n) := by
      by_contra none
      apply hz
      refine tendsto_order.2 ⟨fun δ hδ => .of_forall fun n => hδ.trans_le ?_,?_⟩
      · dsimp [clock]
        positivity
      · intro ε hε
        exact (not_frequently.mp fun hh => none ⟨ε,hε,hh⟩).mono fun _ hn => lt_of_not_ge hn
    obtain ⟨ε,hε,freq⟩ := freq
    obtain ⟨ψ,hψ,lo⟩ := extraction_of_frequently_atTop freq
    exact ok (φ ∘ ψ) (hφ.comp hψ) (Or.inr ⟨ε,hε,.of_forall lo⟩) (fun n => fail (ψ n))
  let p n := responseObservedPhase w s (L n) (b n)
  refine ⟨p,?_,?_⟩
  · apply tendsto_def.mpr
    intro U hU
    exact pass (P := fun n =>
      (p n - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2 ∈ U)
      fun _ hφ datum => (datum.observed (small hφ) (rate hφ)).1.eventually hU
  · intro R hR hR₁
    apply pass
    intro φ hφ datum
    exact (datum.observed (small hφ) (rate hφ)).2 (R ∘ φ)
      (fun ε hε => hφ.eventually (hR ε hε)) (hφ.eventually hR₁)

/-- Tracks already defined on the whole sequence use the identity extraction. -/
theorem response_broad_phase_of_tracks {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (W : Canonical.RadialDelay.Windows)
    (h : ∀ {L b}, SmallSignal L b → subpower atTop L (fun n => (b n)⁻¹) 0 →
      (Tendsto (fun n => (b n)^2*(1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
        ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2*(1+(W.stage ((L n)^5):ℝ))) →
      ∀ d, ResponseBroadTrack w e L b d) (s : TestsAtMarks) (L : ℕ → ℝ) :
    ResponseBroadPhase w e s L := by
  refine response_broad_phase_of_extracted_tracks hx hF hJ W ?_ s L
  intro l b hs hr hc d
  exact ⟨id,strictMono_id,h hs hr hc d⟩

end QG.Scalar.Fields
