import QG.Scalar.Scattering.Trees.Expansion.FastTreeMark
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWave
import QG.Scalar.Scattering.DatedPackets.DatedFlightParity
import QG.Boson.Vacuum

/-! The empty term starts the ordered word. The unsupported
occupations are identically zero. -/

noncomputable section
open Finset Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {D : RareGapCut} {ι : Type} {n m d N : ℕ} {H : Hilbert}
    {S : Sectors H} {g : ℕ → ι → Fin n → Amp}

theorem FastTreeLabels.vacuum (g : ℕ → ι → Fin n → Amp) (S : Sectors H) (d m : ℕ) :
    FastTreeLabels c D g ∅ d (fun _ _ => S.wave m (if d = 0 then S.vac else 0)) := by
  intro r e
  by_cases hd : d = 0
  · subst d
    rw [ite_eq_left rfl]
    by_cases hm : m = 0
    · subst m
      have h := Fintype.card_congr e
      simp only [Fintype.card_fin,Fintype.card_coe,card_empty] at h
      subst r
      apply FastTreeWalk.start.congr
      intro j a
      refine EventuallyEq.trans ?_ (S.exponential zero_amplitude 0).symm
      exact ae_of_all _ fun k => funext fun i => by simp [productLabel,exponentialSector]
    · exact FastTreeWalk.zero.congr fun _ _ => (vacuum_positive (S.fock 1) hm).symm
  · rw [ite_eq_right hd]
    exact FastTreeWalk.wave_zero _ _

theorem fastTreeWeight_outside (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E) (A : Finset (Fin n)) (d m : ℕ)
    (h : ¬ ((A ≠ ∅ → 0 < m) ∧ m ≤ 2*n)) :
    S.wave m (datedFlightWeight S T N u r A d) =ᵐ[volume] 0 := by
  refine (orderedCount_wave_same S m _).symm.trans ?_
  have he : orderedCount S m (datedFlightWeight S T N u r A d) = 0 := by
    by_contra hn
    obtain ⟨hz,hb,_⟩ := datedFlightWeight_count S T N u r A d m hn
    have ha : A.card ≤ n := by simpa using card_le_univ A
    have hd : d ≤ A.card := le_of_not_gt fun h' =>
      hn (by rw [datedFlightWeight_support S T N u r A d h',map_zero])
    exact h ⟨hz,by omega⟩
  rw [he]
  exact Fields.wave_zero S m

end QG.Scalar.Scattering
