import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedCharge
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin

/-! Fitted charge data before the raw radial energy insertion is applied. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Transport the actual residual on all retained small-entry bands, and
compare it in norm with a uniformly priced column at the lowest counts.
The broad-entry test uses its original physical comparison column. -/
def FittedChargeTransport (w : Field x) (f : Factors x) (S : Sectors x.H) (d : History)
    (L b : ℕ → ℝ) (y grad : ℕ → Amp) (F : ℝ → Amp → ℝ)
    (W : Canonical.RadialDelay.Windows) (ε : ℝ) : Prop :=
  let J (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let s := countScale L b
  let E := (S.fock c.hbar).energy
  let out (n : ℕ) (v : x.H.E) := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
  ∃ (κ G : ℕ → ℝ) (D : ℝ), 1 ≤ D ∧ subpower atTop L κ 0 ∧ subpower atTop L G 0 ∧
    (∀ᶠ n in atTop, 1 ≤ κ n ∧ 1 ≤ G n) ∧
    (∀ᶠ n in atTop, κ n * |b n| ≤ 1 →
      xNorm 1 (y n)^2 * (1+(W.stage (L n^5):ℝ)) ≤ ε) ∧
    (∀ m : ℕ, ∃ H : ℕ → ℝ, subpower atTop L H 0 ∧ ∀ᶠ n in atTop,
      κ n * |b n| ≤ 1 → ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(9/10:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
        let R := (2:ℝ)^j
        let z := (J n).symm (out n v)
        E.graphBound m z (|H n| * R^m * ‖v‖)) ∧
    (∀ᶠ n in atTop, κ n * |b n| ≤ 1 → s n ≤ (L n)^(1/4:ℝ) →
      ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
        let R := (2:ℝ)^j
        let z := (J n).symm (out n v)
        ∃ u : x.H.E, ‖z-u‖ ≤ (L n)^(-(1/4:ℝ)) * ‖v‖ ∧
          E.graphBound 1 u (D * R * ‖v‖) ∧ E.graphBound 2 u (D * R^2 * ‖v‖)) ∧
    ∀ᶠ n in atTop, 1 < κ n * |b n| → ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(41/100:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(41/100:ℝ)) →
        let R := (2:ℝ)^j
        ∃ φ : x.H.E, ‖out n v - φ‖ ≤ D*(L n)^(-(9/10:ℝ))*R^(3/2:ℝ)*‖v‖ ∧
          E.graphBound 1 ((J n).symm φ) (|G n| * R * ‖v‖) ∧
          ClockRawTimeComparison f S (L n) (b n) (y n) (grad n) (F (L n) (y n))
            ((J n).symm φ) 0 (|G n| * R * ‖v‖)

/-- A slightly enlarged raw comparison bound concerns exactly the same
physical column and its same spectral centre. -/
theorem softCharge_raw_mono {f : Factors x} {S : Sectors x.H}
    {L b a : ℝ} {y grad : Amp} {v : x.H.E} {m : ℕ} {P Q : ℝ} (hPQ : P ≤ Q)
    (h : ClockRawTimeComparison f S L b y grad a v m P) :
    ClockRawTimeComparison f S L b y grad a v m Q := by
  have hMono {u : x.H.E} : (S.fock c.hbar).energy.graphBound m u P →
      (S.fock c.hbar).energy.graphBound m u Q := fun ⟨z,hz,hN⟩ => ⟨z,hz,hN.trans hPQ⟩
  rcases h with ⟨raw,hRaw⟩ | ⟨hy,hA,hRaw⟩
  · exact Or.inl ⟨raw,fun h => (hRaw h).imp fun _ h => ⟨h.1,hMono h.2⟩⟩
  · exact Or.inr ⟨hy,hA,fun h => (hRaw h).imp fun _ h => ⟨h.1,hMono h.2⟩⟩

end QG.Scalar.Dynamics.Radiation
