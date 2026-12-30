import QG.Boson.Removal.Quadratic
import QG.Boson.Scale

/-! Bounds on the actual field on each power scale. Regularizing on
the right by the first inverse power gives operator-norm continuity
in the full Schwartz topology. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Boson.Shear
open ScalarModel Removal
open QG.Spectral (graphUnique)

variable {c : Constants} {H : Hilbert} (a : Shear c) {S : Sectors H} (b : WhiteBasis)
    {A : Spectrum H} (ha : PowerScale S c.hbar A)

private theorem weighted_norm_continuous (c : Constants) (m : ℕ) :
    Continuous (fun z => normAmp (weightAmp (labelWeight m) (amplitude c.hbar z))) := by
  simpa only [ampLp_norm (weighted_amplitude_valid m c.quantum _)] using
    (weighted_amplitude_continuous m c.quantum).norm

include ha in
theorem graph_estimates (m : ℕ) :
    let G := graphInverse A
    ∃ B : Label → ℝ, Continuous B ∧ B 0 = 0 ∧ ∀ z, ∃ T U Q : Op H,
      ‖T‖ ≤ B z ∧ ‖U‖ ≤ B z ∧ ‖Q‖ ≤ B z ∧
      (∀ v, Graph (a.field S b z).operator (G 1 v) (T v)) ∧
      (∀ v, T (G m v) = G m (U v)) ∧
      (∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v))) := by
  obtain ⟨s,hs,hw⟩ := ha.inverse
  obtain ⟨C,_,D,_,h⟩ := a.realizes_symbol S hs _ (graphInverse_self ha.nonnegative) hw m
  let N (k : ℕ) (z : Label) := normAmp (weightAmp (labelWeight k) (amplitude c.hbar z))
  have hz (k : ℕ) : N k 0 = 0 := by
    have he : weightAmp (labelWeight k) 0 = 0 := by funext x; simp [weightAmp]
    dsimp only [N]
    rw [amplitude_zero_label, he, normAmp_zero]
  refine ⟨fun z => C * N (m+1) z + D * N 0 z,
    ((weighted_norm_continuous c _).const_mul _).add
      ((weighted_norm_continuous c _).const_mul _), by simp only [hz, mul_zero, add_zero], ?_⟩
  intro z
  exact extend_realization c.quantum ha.nonnegative (ha.core zero_le_one)
    (h _ (amplitude_valid c.quantum z) (weighted_amplitude_valid _ c.quantum z)
      (weighted_amplitude_valid _ c.quantum z)) (a.field_graph S b z)

private theorem symbol_add (z w : Label) (u v : realFrameSpace) :
    a.symbol (amplitude c.hbar (z+w)) u v =
      a.symbol (amplitude c.hbar z) u v + a.symbol (amplitude c.hbar w) u v := by
  have hz := amplitude_valid c.quantum z
  have hw := amplitude_valid c.quantum w
  have ht (d e x : realFrameSpace) : a.A (d+e) x x = a.A d x x + a.A e x x :=
    congrArg (fun L : realFrameSpace →L[ℝ] realFrameSpace →L[ℝ] ℝ => L x x) (map_add a.A d e)
  simp only [symbol, amplitude_add_label, shift_add hz hw, ht,
    pair_add_left hz hw (config_valid _), pair_add_right hz hw (config_valid _), Complex.ofReal_add]
  ring

include ha in
private theorem regularized_add (T : Label → Op H)
    (hT : ∀ z v, Graph (a.field S b z).operator (graphInverse A 1 v) (T z v)) (z w : Label) :
    T (z+w) = T z + T w := by
  apply coherent_ext c.quantum ha.nonnegative (ha.core zero_le_one)
  intro u v y hy
  have he (q : Label) : ⟪S.expVec (configuration u), T q y⟫_ℂ =
      a.symbol (amplitude c.hbar q) u v *
        Complex.exp (pairAmp (configuration u) (configuration v)) := by
    obtain ⟨r,hr,h⟩ := a.field_graph S b q v
    have hq := hT q y
    rw [hy] at hq
    rw [graphUnique hq hr, h]
  rw [add_apply, inner_add_right, he, he, he, symbol_add, add_mul]

include ha in
theorem regularized :
    ∃ T : Label → Op H, Continuous T ∧
      (∀ z v, Graph (a.field S b z).operator (graphInverse A 1 v) (T z v)) ∧
      ∀ z w, T (z+w) = T z + T w := by
  obtain ⟨B,hB,h0,h⟩ := a.graph_estimates b ha 0
  choose T U Q ht _ _ hg _ _ using h
  have hadd := a.regularized_add b ha T hg
  refine ⟨T, continuous_iff_continuousAt.mpr fun z => ?_, hg, hadd⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun w => B (w-z)) (𝓝 z) (𝓝 0) := by
    have hc : Continuous fun w => B (w-z) := hB.comp (continuous_id.sub continuous_const)
    simpa only [sub_self, h0] using hc.tendsto z
  refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) hl
  have he : T w - T z = T (w-z) := sub_eq_iff_eq_add.mpr (by rw [← hadd, sub_add_cancel])
  rw [dist_eq_norm, he]
  exact ht _

end QG.Boson.Shear
