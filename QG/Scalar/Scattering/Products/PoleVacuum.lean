import QG.Scalar.Fields.Operators.MarkedCutLimit
import QG.Scalar.Scattering.Products.PoleVacuumSingle

/-! The centered physical vacuum column in the pole limit. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

/-- Every positive scale has a physical vacuum graph, and its centered
field column converges in norm to the transported, dilated single vector. -/
theorem physical_vacuum_single {c : Constants} {x : Realized c} (p : Packets x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hJ : x.J S.vac = S.vac)
    (w : Field x) {f : Amp} (hf : Amplitude f) :
    ∃ u : ℝ → x.H.E,
      (∀ L, 0 < L → Graph (w.Φ (dilate L f)).operator x.o (u L)) ∧
      Tendsto (fun L => ‖(u L - ⟪x.o, u L⟫_ℂ • x.o) - (-Complex.I) • x.J (p.single (dilate L f))‖)
        atTop (𝓝 0) := by
  classical
  have hF : x.F = S.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  have ho : x.o = S.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rwa [hx] at h
  have hcfg : S.expVec (configuration 0) = S.vac :=
    S.expVec_congr (config_valid 0) zero_amplitude config_zero
  have hcut (L : ℝ) (hL : 0 < L) : ∃ z,
      Graph (generators A S B (dilate L f)).1.operator S.vac z ∧ ⟪S.vac, z⟫_ℂ = 0 := by
    have hd := dilate_valid hL hf
    obtain ⟨z, hz, hSymbol⟩ := cut_graph A S B hd (generators_spec A S B hd).1 0
    refine ⟨z, hcfg ▸ hz, ?_⟩
    have hl : pairAmp (configuration 0) (dilate L f) = 0 := by
      rw [realFrame_pair_congr config_zero EventuallyEq.rfl]
      simp [pairAmp]
    have hr : pairAmp (dilate L f) (configuration 0) = 0 := by
      rw [realFrame_pair_congr EventuallyEq.rfl config_zero]
      simp [pairAmp]
    have h := hSymbol 0
    rw [hcfg] at h
    simpa [Shear.symbol, hl, hr] using h
  let z (L : ℝ) : x.H.E := if hL : 0 < L then (hcut L hL).choose else 0
  have hz {L : ℝ} (hL : 0 < L) :
      Graph (generators A S B (dilate L f)).1.operator S.vac (z L) ∧ ⟪S.vac, z L⟫_ℂ = 0 := by
    simpa only [z, dite_eq_left hL] using (hcut L hL).choose_spec
  let u (L : ℝ) := x.J (z L)
  refine ⟨u, ?_, ?_⟩
  · intro L hL
    have h := (field_graph x A S B hx w (dilate_valid hL hf) freqMeas S.vac (z L)).mp (hz hL).1
    rwa [hJ, ← ho] at h
  · have hX := field_ordinary x A S B hx w hf
    obtain ⟨y, hy, hNear⟩ := marked_cut_vacuum_graph_limit A S B hf hX
    obtain ⟨a, ha, hSingle⟩ := ordinary_single_graph p S hF hf hX
    rw [← Spectral.graphUnique hy ha] at hSingle
    have hySingle : y = (-Complex.I) • p.single f := by
      rw [← hSingle, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hNear ε hε] with L hL h
    obtain ⟨z', hz', hεL⟩ := h
    have hEq := Spectral.graphUnique hz' (hz hL).1
    have hu : ⟪x.o, u L⟫_ℂ = 0 := by
      rw [ho, ← hJ]
      exact (x.J.inner_map_map S.vac (z L)).trans (hz hL).2
    have hscale : x.J (S.scaling L y) = (-Complex.I) • x.J (p.single (dilate L f)) := by
      simp only [hySingle, map_smul, scaling_single p S hF hL hf]
    simp only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), hu, zero_smul, sub_zero, ← hscale]
    change ‖x.J (z L) - x.J (S.scaling L y)‖ < ε
    rw [← map_sub, x.J.norm_map, ← hEq]
    exact hεL

end QG.Scalar.Scattering
