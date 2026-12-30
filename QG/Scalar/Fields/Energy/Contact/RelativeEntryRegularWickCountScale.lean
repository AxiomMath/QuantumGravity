import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnWickKernel
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinear

/-! Weighted linear and quadratic realizations on the physical joint scale. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Boson.WickForm

open ScalarModel Recognition QG.Spectral Removal
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option maxHeartbeats 800000 in

/-- A centered quadratic inherits graph bounds directly from all its weighted
two-leg momentum kernels on the specified shifted energy and number scale. -/
theorem graphControl_of_weighted_planes_on_scale {H : Hilbert} {h : ℝ} (hh : 0 < h)
    (S : Sectors H) {E : Spectrum H} (hE : PowerScale S h E) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (B : WhiteBasis) (P : WickForm) (K : Spins 3 → MomentumPair → ℂ)
      (D : ℕ → ℝ), P.L = 0 → P.r = 0 → (∀ m, 0 ≤ D m) →
      (∀ u v, P.B u v = ∑ i : Spins 3,
        (∫ p, K i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) →
      (∀ i, MemLp (K i) 2 volume) → (∀ m i, MemLp (costPlane (m+1) (K i)) 2 volume) →
      (∀ m i, (∫ p, ‖costPlane (m+1) (K i) p‖ ^ 2) ≤ (D m)^2) →
      P.GraphControl S B E (fun m => C m * D m) := by
  let G := graphInverse E
  obtain ⟨s, hs, hw⟩ := hE.inverse
  choose C hC hReal using fun m => realizes_weighted_plane S hh hs G
    (graphInverse_self hE.nonnegative) hw m
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun m => n * C m, fun m => mul_pos hn (hC m), ?_⟩
  intro B P K D hLin hr hD hEval hK hw hCost m
  let W (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ p, K i p * frameRep u p.1 (i 1) *
    frameRep v p.2 (i 2)).re : ℂ)
  have hsum (u v : realFrameSpace) : (∑ i, W i u v) = (P.B u v : ℂ) := by
    rw [hEval u v, Complex.ofReal_sum]
  have hR : Realizes S G m (fun u v => ∑ i : Spins 3, (W i u u + -2 * W i u v + W i v v))
      (∑ _ : Spins 3, C m * D m) := by
    apply realizes_sum
    intro i
    exact hReal m (i 1) (i 2) (K i) (D m) (hD m) (hK i) (hw m i) (hCost m i)
  have hR' := hR.smul (-1)
  simp only [Finset.sum_const, nsmul_eq_mul, norm_neg, norm_one, one_mul] at hR'
  rw [← mul_assoc] at hR'
  have hSymbol (u v : realFrameSpace) :
      (P.r : ℂ) - Complex.I * P.L (v-u) - P.B (v-u) (v-u) =
        -1 * ∑ i : Spins 3, (W i u u + -2 * W i u v + W i v v) := by
    simp only [hr, hLin, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum, map_sub, sub_apply]
    rw [P.symm v u]
    push_cast
    ring
  refine extend_realization (X := P.stoneSpectrum S B) hh hE.nonnegative (hE.core zero_le_one) hR' ?_
  intro v
  obtain ⟨y, hy, hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  rw [hCoeff, hSymbol]

/-- The centered linear Wick form is the ordinary displacement with the
Riesz label in its graph estimates. -/
theorem linear_graphControl_on_scale {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {E : Spectrum H} (hE : PowerScale S h E) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (B : WhiteBasis) (P : WickForm),
      P.B = 0 → P.r = 0 →
      (∀ m, Amplitude (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))) →
      P.GraphControl S B E
        (fun m => C m * normAmp (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))) := by
  let G := graphInverse E
  obtain ⟨s, hs, hw⟩ := hE.inverse
  choose C hC hReal using fun m => realizes_linear S hh hs G (graphInverse_self hE.nonnegative) hw m
  refine ⟨C, hC, ?_⟩
  intro B P hB hr hWeight m
  let f := configuration (P.drift 1)
  refine extend_realization (X := P.stoneSpectrum S B) hh hE.nonnegative (hE.core zero_le_one)
    (hReal m f (config_valid _) (hWeight m)) ?_
  intro v
  obtain ⟨y, hy, hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  have hPair : pairAmp (configuration u) f - pairAmp f (configuration v) = (P.L (v-u) : ℂ) := by
    let q : realFrameSpace := riesz P.L
    have hq (z : realFrameSpace) : ⟪q,z⟫_ℝ = P.L z :=
      riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) z
    have hf : f = configuration ((-1 : ℝ) • q) := rfl
    rw [hf, config_pair, config_pair, ← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    calc
      _ = (-1 : ℝ) * ⟪u,q⟫_ℝ - (-1 : ℝ) * ⟪q,v⟫_ℝ :=
        congrArg₂ (· - ·) (real_inner_smul_right u q (-1)) (real_inner_smul_left q v (-1))
      _ = P.L (v-u) := by
        rw [real_inner_comm q u, hq, hq, map_sub]
        ring
  rw [hCoeff, hPair]
  simp only [hB, hr, zero_apply, Complex.ofReal_zero, zero_sub, sub_zero, neg_mul]

end QG.Boson.WickForm

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- Realize the ordinary Stone generator on the full first joint energy and count graph
    and move each higher integer graph past one linear insertion. -/
theorem ordinary_linear_graph_on_scale {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {E : Spectrum H} (hE : PowerScale S h E) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight (m + 1)) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∃ T U Q : Op H, ‖T‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        ‖U‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        ‖Q‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        (∀ v, Graph X.operator (Removal.graphInverse E 1 v) (T v)) ∧
        (∀ v, T (Removal.graphInverse E m v) =
          Removal.graphInverse E m (U v)) ∧
        (∀ v, T (Removal.graphInverse E m v) -
          Removal.graphInverse E m (T v) =
          Removal.graphInverse E m
            (Q (Removal.graphInverse E 1 v))) := by
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, hRealize⟩ :=
    Removal.realizes_linear S hh hs _ (Removal.graphInverse_self hE.nonnegative) hWaves m
  refine ⟨C, hC, fun {g} hg hw {X} hStone => ?_⟩
  exact Removal.extend_realization hh hE.nonnegative (hE.core zero_le_one)
    (hRealize g hg hw) fun u => by
      obtain ⟨y, hy, hsymbol⟩ := ordinary_graph S hg (config_valid u) hStone
      exact ⟨y, hy, fun z => hsymbol (config_valid z)⟩

end QG.Scalar.Fields
