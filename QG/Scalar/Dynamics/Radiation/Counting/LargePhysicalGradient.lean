import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalGradientWeight
import QG.Scalar.Geometry.Normalization.CalibrationSignedWaitExactInsertion
import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeLadder

/-! The vertical graph of the normalized time label at the exact removal cost. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory Removal

/-- One vertical insertion spends the exact one-mode removal weight and one
integer energy order. -/
theorem free_vertical_graph_price_exact {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (m : ℕ) : ∃ C > 0, ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (linearRemovalWeight (m+1)) f) →
      ∀ (A : OneDateLadder S f) {v z : H.E}, Graph ((S.fock h).energy.power ((m+1 : ℕ) : ℝ)) v z →
      ∃ y w, Graph A.Y.operator v y ∧ Graph ((S.fock h).energy.power m) y w ∧
        ‖w‖ ≤ C * normAmp (weightAmp (linearRemovalWeight (m+1)) f) * ‖z‖ := by
  let E := (S.fock h).energy
  have hE := (S.energyScale hh).nonnegative
  obtain ⟨C,hC,hRealize⟩ := ordinary_linear_energy_graph_exact S hh m
  refine ⟨C,hC,?_⟩
  intro f hf hfW A v z hz
  have hW : weightAmp (linearRemovalWeight (m+1)) (Complex.I • f) =
      Complex.I • weightAmp (linearRemovalWeight (m+1)) f := by
    funext k j
    simp only [weightAmp,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨T,U,_,_,hU,_,hTg,hTU,_⟩ := hRealize (amplitude_smul Complex.I hf)
    (hW.symm ▸ amplitude_smul Complex.I hfW) A.vertical
  have hV := (graphInverse_iff hE (m+1) v z).mp hz
  have hInput : v = graphInverse E 1 (graphInverse E m z) := by
    rw [hV,add_comm m 1,graphInverse_add hE]
  refine ⟨T (graphInverse E m z),U z,hInput.symm ▸ hTg _,
    (graphInverse_iff hE m _ _).mpr (hTU z),?_⟩
  have hNorm : normAmp (weightAmp (linearRemovalWeight (m+1)) (Complex.I • f)) =
      normAmp (weightAmp (linearRemovalWeight (m+1)) f) := by
    rw [hW,← ampLp_norm (amplitude_smul Complex.I hfW),ampLp_smul _ hfW,norm_smul,
      Complex.norm_I,one_mul,ampLp_norm hfW]
  exact (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right (hNorm ▸ hU) (norm_nonneg _))

/-- The vertical estimate supplying the upper fitted time insertion depends
only on the Fourier norm of the normalized gradient. -/
theorem free_vertical_gradient_graph_price {H : Hilbert} (S : Sectors H) (c : Constants)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (b : ℝ) {grad : Amp}, X (m+2) ((b ^ 2)⁻¹ • grad) →
      ∀ (A : OneDateLadder S ((b ^ 2)⁻¹ • toEnergy c grad)) {v z : H.E},
        Graph ((S.fock c.hbar).energy.power ((m+1 : ℕ) : ℝ)) v z →
        ∃ y w, Graph A.Y.operator v y ∧ Graph ((S.fock c.hbar).energy.power m) y w ∧
          ‖w‖ ≤ C * xNorm (m+2) ((b ^ 2)⁻¹ • grad) * ‖z‖ := by
  obtain ⟨A,hA,hVertical⟩ := free_vertical_graph_price_exact S c.quantum m
  let K := Real.sqrt c.hbar * (2 : ℝ)^(m+2)
  refine ⟨A*K,by dsimp [K]; positivity [c.quantum],?_⟩
  intro b grad hGrad L v z hz
  obtain ⟨hf,hfW,hWeight⟩ := normalized_time_gradient_removal c m b hGrad
  obtain ⟨y,w,hy,hw,hwN⟩ := hVertical hf hfW L hz
  refine ⟨y,w,hy,hw,hwN.trans ?_⟩
  rw [mul_assoc A K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hA.le) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
