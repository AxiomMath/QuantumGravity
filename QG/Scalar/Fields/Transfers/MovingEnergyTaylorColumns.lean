import QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

/-! The three centered Taylor columns on the maximal shifted comoving graphs. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

set_option maxHeartbeats 1600000 in
/-- Three insertions of the normalized centered free energy in the ordinary
moving coherent frame. Every insertion trades one input graph order for
one factor of the inverse scale. -/
theorem moving_coherent_energy_columns {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hω : Amplitude (weightAmp (fun k => h * ‖k‖) f))
    (hω₁ : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) f)))
    (m : ℕ) (hg : ∀ j : ℕ, Amplitude (weightAmp (labelWeight (j+1))
      (Complex.I • weightAmp (fun k => h * ‖k‖) f))) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ {v z : H.E},
        let E := (S.fock h).energy
        let D := S.displacement (ε⁻¹ • f)
        let a := (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
        let d (t : ℝ) := ((ε^2*t-a : ℝ) : ℂ)
        Graph (E.power ((m : ℝ)+3)) v z →
        ∃ u₁ u₂ u₃,
          Graph (E.mult d) (D v) (D u₁) ∧
          Graph (E.mult (d^2)) (D v) (D u₂) ∧
          Graph (E.mult (d^3)) (D v) (D u₃) ∧
          E.graphBound ((m : ℝ)+2) u₁ (C₁ * ε * ‖z‖) ∧
          E.graphBound ((m : ℝ)+1) u₂ (C₂ * ε^2 * ‖z‖) ∧
          E.graphBound m u₃ (C₃ * ε^3 * ‖z‖) := by
  obtain ⟨C₁,hC₁,h₁⟩ := moving_coherent_energy_step S hh hf hf₁ hω hω₁ (m+2) (hg (m+2))
  obtain ⟨C₂,hC₂,h₂⟩ := moving_coherent_energy_step S hh hf hf₁ hω hω₁ (m+1) (hg (m+1))
  obtain ⟨C₃,hC₃,h₃⟩ := moving_coherent_energy_step S hh hf hf₁ hω hω₁ m (hg m)
  refine ⟨C₁,C₂*C₁,C₃*C₂*C₁,hC₁,by positivity,by positivity,fun ε hε v z hz => ?_⟩
  let E := (S.fock h).energy
  let D := S.displacement (ε⁻¹ • f)
  let a := (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
  let d (t : ℝ) := ((ε^2*t-a : ℝ) : ℂ)
  have hz₁ : Graph (E.power ((↑(m+2) : ℝ)+1)) v z := by
    convert hz using 2
    push_cast
    ring
  obtain ⟨u₁,z₁,hz₁,hn₁,hu₁⟩ := h₁ ε hε hz₁
  have hz₂ : Graph (E.power ((↑(m+1) : ℝ)+1)) u₁ z₁ := by
    convert hz₁ using 2
    push_cast
    ring
  obtain ⟨u₂,z₂,hz₂,hn₂,hu₂⟩ := h₂ ε hε hz₂
  have hz₂' : Graph (E.power ((m : ℝ)+1)) u₂ z₂ := by exact_mod_cast hz₂
  obtain ⟨u₃,z₃,hz₃,hn₃,hu₃⟩ := h₃ ε hε hz₂'
  change Graph (E.mult d) (D v) (D u₁) at hu₁
  change Graph (E.mult d) (D u₁) (D u₂) at hu₂
  change Graph (E.mult d) (D u₂) (D u₃) at hu₃
  have hd : Measurable d := (measurable_const.mul measurable_id |>.sub_const _).complex_ofReal
  have hd₂ : Graph (E.mult (d^2)) (D v) (D u₂) := by
    rw [pow_two]
    exact (graphProduct (A := E) (f := d) (g := d) (y := D u₂) hd hd hu₁).mp hu₂
  have hd₃ : Graph (E.mult (d^3)) (D v) (D u₃) := by
    rw [pow_succ']
    exact (graphProduct (A := E) (f := d^2) (g := d) (y := D u₃) (hd.pow_const 2) hd hd₂).mp hu₃
  refine ⟨u₁,u₂,u₃,hu₁,hd₂,hd₃,⟨z₁,by exact_mod_cast hz₁,?_⟩,
    ⟨z₂,hz₂',?_⟩,⟨z₃,hz₃,?_⟩⟩
  · simpa only [mul_comm ε C₁] using hn₁
  · calc
      _ ≤ ε * C₂ * ‖z₁‖ := hn₂
      _ ≤ ε * C₂ * (ε * C₁ * ‖z‖) := mul_le_mul_of_nonneg_left hn₁ (mul_nonneg hε.1.le hC₂.le)
      _ = _ := by ring
  · calc
      _ ≤ ε * C₃ * ‖z₂‖ := hn₃
      _ ≤ ε * C₃ * (ε * C₂ * (ε * C₁ * ‖z‖)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hε.1.le hC₃.le)
        exact hn₂.trans (mul_le_mul_of_nonneg_left hn₁ (mul_nonneg hε.1.le hC₂.le))
      _ = _ := by ring

end QG.Scalar.Fields
