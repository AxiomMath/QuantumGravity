import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
import QG.Boson.Free

/-! The averages use the two additive observables on the native Fock carrier, including the
spectators' contribution to both observables. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} (S : Sectors H)

/-- `dΓ(h²)` for `h(k) = ħ‖k‖` on the original momentum lists. -/
def relativeEntry_countSquareEnergy (hbar : ℝ) : ShellObservable ℝ where
  value n k := ∑ i : Fin n, (hbar * ‖k i‖)^2
  measurable _n := Finset.measurable_sum _ (fun i _ =>
    (measurable_const.mul (measurable_pi_apply i).norm).pow_const 2)
  perm _n σ k := Equiv.sum_comp σ fun i => (hbar * ‖k i‖)^2

private theorem countDiagonal_commute {Z : Type} [MeasurableSpace Z] (D : ShellObservable Z)
    {d : Set Z} (hd : MeasurableSet d)
    {C : Spectrum H} {F : ∀ n, Shell n → ℝ}
    (hF : ∀ t n v, ∀ᵐ k ∂volume, S.wave n (C.bounded (wave t) v) k =
      wave t (F n k) • S.wave n v k) :
    ∀ t v, (D.spectral S).P d (C.bounded (wave t) v) =
      C.bounded (wave t) ((D.spectral S).P d v) := by
  intro t v
  apply S.ext
  intro n
  filter_upwards [D.spectral_event S d hd n (C.bounded (wave t) v),
    hF t n v, hF t n ((D.spectral S).P d v), D.spectral_event S d hd n v]
      with k h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄]
  split <;> simp

/-- Compress by any diagonal event on the original momentum lists. The
event may test total number, active-band number, or an energy floor. -/
theorem relativeEntry_countPhysicalAverage_zero_block (hbar eWidth sWidth : ℝ)
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : ShellObservable X) (B : ShellObservable Y)
    {p : Set X} {q : Set Y} (hp : MeasurableSet p) (hq : MeasurableSet q)
    (T : Op H) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hzero : ((A.spectral S).P p).comp (T.comp ((B.spectral S).P q)) = 0) :
    ((A.spectral S).P p).comp
      ((relativeEntry_countOrderedAverages (S.fock hbar).energy
        ((relativeEntry_countSquareEnergy hbar).spectral S) eWidth sWidth T hψ).comp
          ((B.spectral S).P q)) = 0 := by
  have hE (t : ℝ) (n : ℕ) (v : H.E) :
      ∀ᵐ k ∂volume, S.wave n ((S.fock hbar).energy.bounded (wave t) v) k =
        wave t (freeTotal hbar k).1 • S.wave n v k := by
    change ∀ᵐ k ∂volume,
      S.wave n ((marginal (S.fock hbar).charge measurable_fst).spectral.bounded (wave t) v) k = _
    rw [marginalBounded (S.fock hbar).charge measurable_fst (waveBB t)]
    exact S.charge_bounded (hbar := hbar)
      ⟨(waveBB t).1.comp measurable_fst, 1, fun p => (waveNorm t p.1).le⟩ n v
  have hSquare (t : ℝ) (n : ℕ) (v : H.E) :=
    (relativeEntry_countSquareEnergy hbar).spectral_bounded S (waveBB t) n v
  apply relativeEntry_countOrderedAverages_zero_block _ _ _ _ _ _ _ hψ _ _ hzero
  · rintro C (rfl | rfl)
    · exact countDiagonal_commute S A hp hE
    · exact countDiagonal_commute S A hp hSquare
  · rintro C (rfl | rfl)
    · exact countDiagonal_commute S B hq hE
    · exact countDiagonal_commute S B hq hSquare

/-- Energy-bin projections commute with the second spectral average because
the squared-energy phases multiply the same momentum lists. -/
theorem relativeEntry_countEnergySquare_commutes {hbar : ℝ} {p : Set ℝ} (hp : MeasurableSet p) :
    ∀ t v, (S.fock hbar).energy.P p (((relativeEntry_countSquareEnergy hbar).spectral S).bounded
      (wave t) v) = ((relativeEntry_countSquareEnergy hbar).spectral S).bounded (wave t)
        ((S.fock hbar).energy.P p v) := by
  have hSquare (t : ℝ) (n : ℕ) (v : H.E) :=
    (relativeEntry_countSquareEnergy hbar).spectral_bounded S (waveBB t) n v
  exact countDiagonal_commute S (ShellObservable.charge hbar) (measurable_fst hp) hSquare

end QG.Scalar.Fields
