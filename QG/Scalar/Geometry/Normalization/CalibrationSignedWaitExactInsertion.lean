import QG.Scalar.Geometry.Normalization.CalibrationSignedWaitInputs
import QG.Scalar.Geometry.Normalization.CalibrationLinearRemovalExact
import QG.Boson.SmoothCut

/-! Weighted graph control of the ordinary Stone generator. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Boson.Removal

open ScalarModel

theorem realizes_linear_exact {H : Hilbert} (S : Sectors H) {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h s) G)
    (m : ℕ) :
    ∃ C > 0, ∀ a : Amp, Amplitude a → Amplitude (weightAmp (linearRemovalWeight (m + 1)) a) →
      Realizes S G m (fun u v => -Complex.I *
        (pairAmp (configuration u) a - pairAmp a (configuration v)))
        (C * normAmp (weightAmp (linearRemovalWeight (m + 1)) a)) := by
  obtain ⟨C, hC, hkernel⟩ := realizes_kernel S hh hs G hG hw m
  obtain ⟨D, hD, hlinear⟩ := linear_symbols_exact (m + 1)
  refine ⟨2 * C * Real.sqrt D, by positivity, ?_⟩
  intro a ha haw
  obtain ⟨K10, K01, ⟨h10, hc10, hn10⟩, ⟨h01, hc01, hn01⟩, hsymbol⟩ := hlinear a ha haw
  let B := Real.sqrt D * normAmp (weightAmp (linearRemovalWeight (m + 1)) a)
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB_sq : B ^ 2 = D * normAmp (weightAmp (linearRemovalWeight (m + 1)) a) ^ 2 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hD.le]
  have hr10 := hkernel (by decide : 1 + 0 ≤ 2) K10 hB h10 hc10 (hn10.trans_eq hB_sq.symm)
  have hr01 := hkernel (by decide : 0 + 1 ≤ 2) K01 hB h01 hc01 (hn01.trans_eq hB_sq.symm)
  convert (hr10.smul (-Complex.I)).add (hr01.smul Complex.I) using 1
  · funext u v
    obtain ⟨hpu, hpv⟩ := hsymbol _ _ (config_valid u) (config_valid v)
    rw [hpu, hpv]
    ring
  · simp only [norm_neg, Complex.norm_I, one_mul, B]
    ring

end QG.Boson.Removal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- Realize the ordinary Stone generator on the full first cut-energy graph
    and move each higher integer graph past one linear insertion. -/
theorem ordinary_linear_energy_graph_exact {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (Removal.linearRemovalWeight (m + 1)) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∃ T U Q : Op H, ‖T‖ ≤ C * normAmp (weightAmp (Removal.linearRemovalWeight (m + 1)) g) ∧
        ‖U‖ ≤ C * normAmp (weightAmp (Removal.linearRemovalWeight (m + 1)) g) ∧
        ‖Q‖ ≤ C * normAmp (weightAmp (Removal.linearRemovalWeight (m + 1)) g) ∧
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
    Removal.realizes_linear_exact S hh hs _ (Removal.graphInverse_self hE.nonnegative) hWaves m
  refine ⟨C, hC, fun {g} hg hw {X} hStone => ?_⟩
  exact Removal.extend_realization hh hE.nonnegative (hE.core zero_le_one)
    (hRealize g hg hw) fun u => by
      obtain ⟨y, hy, hsymbol⟩ := ordinary_graph S hg (config_valid u) hStone
      exact ⟨y, hy, fun z => hsymbol (config_valid z)⟩

end QG.Scalar.Fields

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private columns_of_bound from QG.Scalar.Geometry.Normalization.CalibrationSignedWaitInputs

variable {H : Hilbert}

/-- The ordinary inverse-tangent probe can be applied once before the
wait. An input graph of integer order `m + 1` gives a square-summable
ordinary graph of order `m` on exactly those inserted columns. The
probe may vary if its weighted amplitude norm is controlled. -/
theorem signedWait_ordinary_inserted_columns_exact {ħ : ℝ} (S : Sectors H) (hħ : 0 < ħ)
    (m : ℕ) :
    let E := (S.fock ħ).energy
    ∃ K > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (Removal.linearRemovalWeight (m+1)) f) →
      ∀ {B : Spectrum H}, Stone B (fun s => S.displacement (s • f)) →
      ∀ (v : ℕ → H.E) (y : lp (fun _ : ℕ => H.E) 2),
        (∀ j, Graph (E.power ((m+1 : ℕ) : ℝ)) (v j) (y j)) →
        ∃ b : ℕ → H.E, (∀ j, Graph B.operator (v j) (b j)) ∧
          ∃ z : lp (fun _ : ℕ => H.E) 2,
            (∀ j, Graph (E.power (m : ℝ)) (b j) (z j)) ∧
            ‖z‖ ≤ (K * normAmp (weightAmp (Removal.linearRemovalWeight (m+1)) f)) * ‖y‖ := by
  let E := (S.fock ħ).energy
  have hE := (S.energyScale hħ).nonnegative
  obtain ⟨K, hK, hPrice⟩ := ordinary_linear_energy_graph_exact S hħ m
  refine ⟨K, hK, ?_⟩
  intro f hf hfw B hStone v y hy
  obtain ⟨T, U, _, _, hU, _, hT, hTransport, _⟩ := hPrice hf hfw hStone
  let b j := T (Removal.graphInverse E m (y j))
  refine ⟨b, fun j => ?_, ?_⟩
  · have hInput : v j =
        Removal.graphInverse E 1 (Removal.graphInverse E m (y j)) := by
      rw [← Removal.graphInverse_add hE, Nat.add_comm 1 m]
      exact (Removal.graphInverse_iff hE (m+1) _ _).mp (hy j)
    rw [hInput]
    exact hT _
  obtain ⟨z, hz, hNorm⟩ := columns_of_bound (fun j => U (y j)) y
    (mul_nonneg hK.le (Real.sqrt_nonneg _))
    (fun j => (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _)))
  refine ⟨z, fun j => ?_, hNorm⟩
  apply (Removal.graphInverse_iff hE m _ _).mpr
  rw [hz]
  exact hTransport _

end QG.Scalar.Geometry
