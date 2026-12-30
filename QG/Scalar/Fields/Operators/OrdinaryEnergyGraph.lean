import QG.Scalar.Fields.Operators.Ordinary
import QG.Boson.SmoothCut

/-! Weighted graph control of the ordinary Stone generator. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- Realize the ordinary Stone generator on the full first cut-energy graph
    and move each higher integer graph past one linear insertion. -/
theorem ordinary_linear_energy_graph {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight (m + 1)) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∃ T U Q : Op H, ‖T‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        ‖U‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        ‖Q‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        (∀ v, Graph X.operator (Removal.graphInverse (S.fock h).energy 1 v) (T v)) ∧
        (∀ v, T (Removal.graphInverse (S.fock h).energy m v) =
          Removal.graphInverse (S.fock h).energy m (U v)) ∧
        (∀ v, T (Removal.graphInverse (S.fock h).energy m v) -
          Removal.graphInverse (S.fock h).energy m (T v) =
          Removal.graphInverse (S.fock h).energy m
            (Q (Removal.graphInverse (S.fock h).energy 1 v))) := by
  let E := (S.fock h).energy
  have hE := S.energyScale hh
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, hRealize⟩ :=
    Removal.realizes_linear S hh hs _ (Removal.graphInverse_self hE.nonnegative) hWaves m
  refine ⟨C, hC, fun {g} hg hw {X} hStone => ?_⟩
  exact Removal.extend_realization hh hE.nonnegative (hE.core zero_le_one)
    (hRealize g hg hw) fun u => by
      obtain ⟨y, hy, hsymbol⟩ := ordinary_graph S hg (config_valid u) hStone
      exact ⟨y, hy, fun z => hsymbol (config_valid z)⟩

end QG.Scalar.Fields
