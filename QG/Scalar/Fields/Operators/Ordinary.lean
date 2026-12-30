import QG.Boson.Cut
import QG.Boson.OrdinaryLine
import QG.Boson.StoneProduct

/-! The ordinary displacement line and its generator on exponential vectors. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson

variable {H : Hilbert}

/-- The Weyl phase on one real amplitude line is trivial. -/
theorem phase_line (f : Amp) (s t : ℝ) : ordinaryPhase (s • f) (t • f) = 1 := by
  apply real_phase
  change pairAmp ((s : ℂ) • f) ((t : ℂ) • f) = pairAmp ((t : ℂ) • f) ((s : ℂ) • f)
  simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
  ring

/-- The ordinary displacements on one real line compose by parameter addition. -/
theorem ordinary_line (S : Sectors H) {f : Amp} (hf : Amplitude f) (s t : ℝ) (v : H.E) :
    S.displacement (s • f) (S.displacement (t • f) v) = S.displacement ((s + t) • f) v := by
  have hs : Amplitude (s • f) := amplitude_smul (s : ℂ) hf
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  rw [S.displacement_mul hs ht, phase_line f s t, one_smul, ← add_smul]

/-- Exponential vectors belong to the ordinary Stone generator domain, with an exact
matrix element against each exponential vector of a valid amplitude. -/
theorem ordinary_graph (S : Sectors H) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {A : Spectrum H} (ha : Stone A (fun t => S.displacement (t • f))) :
    ∃ y, Graph A.operator (S.expVec g) y ∧
      ∀ {h : Amp}, Amplitude h → ⟪S.expVec h, y⟫_ℂ =
        -Complex.I * (pairAmp h f - pairAmp f g) * Complex.exp (pairAmp h g) := by
  obtain ⟨C, hC⟩ := S.displacement_local hf hg
  have hdom : S.expVec g ∈ A.operator.domain := by
    apply (Recognition.derivativeDomain A ha.1 _).mpr
    refine ⟨C ^ 2, Eventually.frequently ?_⟩
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
    have hq : ‖t⁻¹ • (S.displacement (t • f) (S.expVec g) - S.expVec g)‖ ≤ C := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr ht₀), mul_comm]
      exact ht
    exact pow_le_pow_left₀ (norm_nonneg _) hq 2
  let y := A.operator ⟨S.expVec g, hdom⟩
  have hgraph : Graph A.operator (S.expVec g) y := ⟨hdom, rfl⟩
  refine ⟨y, hgraph, fun {h} hh => ?_⟩
  have hd := (ha.2 (S.expVec g) y).mpr hgraph
  have hw := ((innerSL ℂ (S.expVec h)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t => ⟪S.expVec h, S.displacement (t • f) (S.expVec g)⟫_ℂ)
    ⟪S.expVec h, Complex.I • y⟫_ℂ 0 at hw
  rw [inner_smul_right] at hw
  have he := hw.unique (S.displacement_derivative hf hg hh)
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [he]
  linear_combination (pairAmp h f - pairAmp f g) * Complex.exp (pairAmp h g) * Complex.I_sq

/-- The vacuum graph has the linear coherent symbol of the same ordinary generator. -/
theorem ordinary_vacuum_graph (S : Sectors H) {f : Amp} (hf : Amplitude f)
    {A : Spectrum H} (ha : Stone A (fun t => S.displacement (t • f))) :
    ∃ y, Graph A.operator S.vac y ∧
      ∀ {h : Amp}, Amplitude h → ⟪S.expVec h, y⟫_ℂ = -Complex.I * pairAmp h f := by
  obtain ⟨y, hy, hsymbol⟩ := ordinary_graph S hf zero_amplitude ha
  refine ⟨y, hy, fun {h} hh => ?_⟩
  simpa [pairAmp] using hsymbol hh

end QG.Scalar.Fields
