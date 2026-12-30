import QG.Scalar.Fields.Transfers.MovingAdditiveGraph
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! One centered energy insertion in a moving coherent frame. -/

noncomputable section

open Filter Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

variable {H : Hilbert}

private theorem weighted_free_step {h : ℝ} (S : Sectors H) (hh : 0 < h) (m : ℕ)
    {v z : H.E} (hz : Graph ((S.fock h).energy.power (↑m + 1)) v z) :
    ∃ e w, Graph (S.fock h).energy.operator v e ∧
      Graph ((S.fock h).energy.power m) e w ∧ ‖w‖ ≤ 2 * ‖z‖ := by
  let A := (S.fock h).energy
  have ha := (S.energyScale hh).nonnegative
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨u, hu, _⟩ := powerMono ha (by linarith : (1 : ℝ) ≤ ↑m + 1) hz
  obtain ⟨w, hw, hN⟩ := powerMono ha (by linarith : (m : ℝ) ≤ ↑m + 1) hz
  have he : Graph A.operator v (u-v) := (powerOne A _ _).mp (by rwa [sub_add_cancel])
  have hzu : Graph (A.power m) u z :=
    (powerProduct ha hu (m : ℝ) z).mpr (by simpa only [add_comm (1 : ℝ)] using hz)
  refine ⟨u-v, z-w, he, graphMem.mpr ((A.power m).graph.sub_mem (graphMem.mp hzu) (graphMem.mp hw)), ?_⟩
  calc
    ‖z-w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ 2 * ‖z‖ := by linarith

private theorem moving_coherent_energy_action {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hω : Amplitude (weightAmp (fun k => h * ‖k‖) f))
    (hω₁ : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) f)))
    {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => h * ‖k‖) f))))
    {ε : ℝ} (hε : 0 < ε) {v u e l : H.E}
    (hu : Graph ((S.fock h).energy.power 1) v u)
    (he : Graph (S.fock h).energy.operator v e) (hl : Graph X.operator v l) :
    let D := S.displacement (ε⁻¹ • f)
    let a := (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
    Graph ((S.fock h).energy.mult (fun t => ((ε ^ 2 * t - a : ℝ) : ℂ)))
      (D v) (D (ε ^ 2 • e + ε • l)) := by
  dsimp only
  let A := (S.fock h).energy
  let b := ε⁻¹
  let D := S.displacement (b • f)
  let g := Complex.I • weightAmp (fun k => h * ‖k‖) f
  let a := (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
  have hL : Complex.I • weightAmp (fun k => h * ‖k‖) (b • f) = b • g := by
    rw [weightAmp_real_smul, smul_comm]
  have hf' := line_valid hf b
  have hf₁' : Amplitude (weightAmp (labelWeight 1) (b • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hf₁ b
  have hω' : Amplitude (weightAmp (fun k => h * ‖k‖) (b • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hω b
  have hω₁' : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) (b • f))) := by
    rw [weightAmp_real_smul, weightAmp_real_smul]
    exact line_valid hω₁ b
  obtain ⟨Y, hY⟩ := ordinaryStone_exists S (line_valid (amplitude_smul Complex.I hω) b)
  have hl' := ordinary_graph_real_smul S b hX hY hl
  have hY' : Stone Y (fun t => S.displacement (t •
      (Complex.I • weightAmp (fun k => h * ‖k‖) (b • f)))) := by
    simpa only [hL] using hY
  have hpair : (pairAmp (b • f) (weightAmp (fun k => h * ‖k‖) (b • f))).re = b ^ 2 * a := by
    rw [weightAmp_real_smul]
    change (pairAmp ((b : ℂ) • f) ((b : ℂ) • weightAmp (fun k => h * ‖k‖) f)).re = _
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hD := moving_free_graph_displacement hh S hf' hf₁' hω' hω₁' hY' hu he hl'
  rw [hpair] at hD
  have hS := graphAdd (freqMeas.const_smul ((ε ^ 2 : ℝ) : ℂ)) measurable_const
    (graphSmul freqMeas hD ((ε ^ 2 : ℝ) : ℂ)) (graphConst A (D v) (-(a : ℂ)))
  have hsym : ((ε ^ 2 : ℝ) : ℂ) • freq + (fun _ : ℝ => -(a : ℂ)) =
      fun t : ℝ => ((ε ^ 2 * t - a : ℝ) : ℂ) := by
    funext t
    simp [freq, sub_eq_add_neg]
  rw [hsym] at hS
  change Graph (A.mult (fun t => ((ε ^ 2 * t - a : ℝ) : ℂ))) (D v)
    (((ε ^ 2 : ℝ) : ℂ) • (D (e + b • l + (b ^ 2 * a) • v)) + (-(a : ℂ)) • D v) at hS
  rw [← Complex.ofReal_neg, ← Complex.coe_smul, ← Complex.coe_smul,
    ← map_smul, ← map_smul, ← map_add] at hS
  have h₁ : ε ^ 2 * b = ε := by dsimp [b]; field_simp
  have h₂ : ε ^ 2 * (b ^ 2 * a) = a := by dsimp [b]; field_simp
  have hd : ε ^ 2 • (e + b • l + (b ^ 2 * a) • v) + (-a) • v = ε ^ 2 • e + ε • l := by
    rw [smul_add, smul_add, smul_smul, smul_smul, h₁, h₂, neg_smul, add_assoc, add_neg_cancel, add_zero]
  change Graph (A.mult (fun t => ((ε ^ 2 * t - a : ℝ) : ℂ))) (D v)
    (D (ε ^ 2 • (e + b • l + (b ^ 2 * a) • v) + (-a) • v)) at hS
  rwa [hd] at hS

/-- Centering the comoving free energy on an ordinary coherent column
with amplitude ε⁻¹ f gives a first-order insertion of size ε. One input
energy order pays for the insertion, uniformly in the occupation and ε. -/
theorem moving_coherent_energy_step {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hω : Amplitude (weightAmp (fun k => h * ‖k‖) f))
    (hω₁ : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) f)))
    (m : ℕ)
    (hg : Amplitude (weightAmp (labelWeight (m + 1))
      (Complex.I • weightAmp (fun k => h * ‖k‖) f))) :
    ∃ C > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ {v z : H.E},
      let A := (S.fock h).energy
      let D := S.displacement (ε⁻¹ • f)
      let a := (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
      Graph (A.power (↑m + 1)) v z →
      ∃ u y, Graph (A.power m) u y ∧ ‖y‖ ≤ ε * C * ‖z‖ ∧
        Graph (A.mult (fun t => ((ε ^ 2 * t - a : ℝ) : ℂ))) (D v) (D u) := by
  let A := (S.fock h).energy
  have ha := (S.energyScale hh).nonnegative
  let g := Complex.I • weightAmp (fun k => h * ‖k‖) f
  obtain ⟨X, hX⟩ := ordinaryStone_exists S (amplitude_smul Complex.I hω)
  obtain ⟨C, hC, hreal⟩ := ordinary_linear_energy_graph S hh m
  obtain ⟨T, U, _, _, hU, _, hT, hTU, _⟩ := hreal (amplitude_smul Complex.I hω) hg hX
  let M := C * normAmp (weightAmp (labelWeight (m + 1)) g)
  have hM : 0 ≤ M := mul_nonneg hC.le (Real.sqrt_nonneg _)
  refine ⟨2 + M, by positivity, fun ε hε v z hz => ?_⟩
  obtain ⟨e, w, he, gew, heN⟩ := weighted_free_step S hh m hz
  obtain ⟨p, hp, _⟩ := powerMono ha (by linarith only [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ ↑m + 1) hz
  let y := T (graphInverse A m z)
  have hv : v = graphInverse A 1 (graphInverse A m z) := by
    rw [← graphInverse_add ha]
    apply (graphInverse_iff ha (1 + m) _ _).mp
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using hz
  have hy : Graph X.operator v y := by
    rw [hv]
    exact hT _
  have hy' : Graph (A.power m) y (U z) :=
    (graphInverse_iff ha m _ _).mpr (hTU z)
  have hbounded : ‖U z‖ ≤ M * ‖z‖ :=
    (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
  refine ⟨ε ^ 2 • e + ε • y, ε ^ 2 • w + ε • U z, ?_, ?_,
    moving_coherent_energy_action S hh hf hf₁ hω hω₁ hX hε.1 hp he hy⟩
  · apply graphMem.mpr
    have hSum := (A.power m).graph.add_mem
      ((A.power m).graph.smul_mem ((ε ^ 2 : ℝ) : ℂ) (graphMem.mp gew))
      ((A.power m).graph.smul_mem (ε : ℂ) (graphMem.mp hy'))
    simpa only [Complex.coe_smul, Prod.smul_mk, Prod.mk_add_mk] using hSum
  · have hε₂ : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2)]
    have hpos₂ : 0 ≤ ε ^ 2 := sq_nonneg ε
    calc
      _ ≤ ε ^ 2 * ‖w‖ + ε * ‖U z‖ := by
        have h := norm_add_le (ε ^ 2 • w) (ε • U z)
        rw [norm_smul, norm_smul, show ‖ε ^ 2‖ = ε ^ 2 from Real.norm_of_nonneg hpos₂,
          Real.norm_of_nonneg hε.1.le] at h
        exact h
      _ ≤ ε ^ 2 * (2 * ‖z‖) + ε * (M * ‖z‖) :=
        add_le_add (mul_le_mul_of_nonneg_left heN (sq_nonneg ε))
          (mul_le_mul_of_nonneg_left hbounded hε.1.le)
      _ ≤ ε * (2 + M) * ‖z‖ := by
        calc
          _ ≤ ε * (2 * ‖z‖) + ε * (M * ‖z‖) :=
            add_le_add (mul_le_mul_of_nonneg_right hε₂ (by positivity)) le_rfl
          _ = _ := by ring

end QG.Scalar.Fields
