import QG.Scalar.Measurements.Stations.Readout.StationRowSynthesis
import QG.Scalar.Geometry.Flow.ForcedRelative

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags Set
open Filter MeasureTheory
open scoped Topology
open QG.Scalar.Geometry.DifferenceProof QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Fields (line_valid)
open private l2Limit_unique from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem stationVelocityDifference_sub {ι : Type} [Fintype ι]
    {p q : AxisIndex ι → Amp} {A B : ℝ}
    (hp : ∀ j, Amplitude (p j)) (hq : ∀ j, Amplitude (q j))
    (hA : stationSynthesisBound p A) (hB : stationSynthesisBound q B) :
    stationSynthesisBound (p-q) (A+B) := by
  intro a
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  exact (normAmp_sub_le_add (stationAxis_sum p hp a).1 (stationAxis_sum q hq a).1).trans
    ((add_le_add (hA a) (hB a)).trans_eq (by ring))

-- The explicit remainder bound suffices for the comparison. The station
-- interface also assumes `0 ≤ ω` and `0 ≤ m`.
set_option linter.unusedVariables false in
/-- Symmetric endpoint differences cancel the quadratic columns of both
Taylor expansions. The estimate applies before choosing any coordinates. -/
theorem stationVelocityDifference {ι : Type} [Fintype ι]
    {f g : ℝ → AxisIndex ι → Amp} {σ ω m δ ν : ℝ}
    (hσ : 0 < σ) (hω : 0 ≤ ω) (hm : 0 ≤ m)
    (hf : StationPulseTaylor f σ ω m) (hg : StationPulseTaylor g σ ω m)
    (hd : ∀ s ∈ Icc (-σ) σ, stationSynthesisBound (f s - g s) δ)
    (hδ : δ ≤ m*ν)
    (hsmall : δ + 2*m*(ω*σ)^3 ≤ m*(ω*σ)*ν)
    (v : AxisIndex ι → Amp)
    (hv : ∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => s⁻¹ • (g s j - g 0 j)) (v j)) :
    (∀ j, Amplitude (v j)) ∧ stationSynthesisBound (g 0) m ∧
    stationSynthesisBound v (m*ω) ∧ stationSynthesisBound (f 0-g 0) (m*ν) ∧
    ∃ u : AxisIndex ι → Amp,
      (∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => s⁻¹ • (f s j - f 0 j)) (u j)) ∧
      stationSynthesisBound (u-v) (m*ω*ν) := by
  classical
  obtain ⟨hF, u, F₂, hu, hF₂, _, _, _, hFTests⟩ := hf
  obtain ⟨hG, v₀, G₂, hv₀, hG₂, hG₀, hGV, _, hGTests⟩ := hg
  have hV (j : AxisIndex ι) : v₀ j =ᵐ[volume] v j := l2Limit_unique (hv₀ j) (hv j)
  have transfer {p q : AxisIndex ι → Amp} {R : ℝ}
      (he : ∀ j, p j =ᵐ[volume] q j) (h : stationSynthesisBound p R) :
      stationSynthesisBound q R := by
    intro a
    have hSum : (∑ j, a j • p j) =ᵐ[volume] ∑ j, a j • q j := by
      filter_upwards [eventually_all.2 he] with x hx
      simp only [Finset.sum_apply, Pi.smul_apply, hx]
    rw [← normCongr hSum]
    exact h a
  have h₀ : (0:ℝ) ∈ Icc (-σ) σ := ⟨neg_nonpos.mpr hσ.le, hσ.le⟩
  have hPlus : σ ∈ Icc (-σ) σ := ⟨by linarith only [hσ], le_rfl⟩
  have hMinus : -σ ∈ Icc (-σ) σ := ⟨le_rfl, hPlus.1⟩
  refine ⟨fun j => (hv j).1, hG₀, transfer hV hGV, ?_, ⟨u, hu, ?_⟩⟩
  · intro a
    exact (hd 0 h₀ a).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))
  · let Rf (s : ℝ) := f s - f 0 - (s • u+s^2 • F₂)
    let Rg (s : ℝ) := g s - g 0 - (s • v₀+s^2 • G₂)
    have hResidual {p : ℝ → AxisIndex ι → Amp} {w₁ w₂ : AxisIndex ι → Amp}
        (hP : ∀ t j, Amplitude (p t j)) (h₁ : ∀ j, Amplitude (w₁ j))
        (h₂ : ∀ j, Amplitude (w₂ j)) (s : ℝ) (j : AxisIndex ι) :
        Amplitude ((p s-p 0-(s • w₁+s^2 • w₂)) j) :=
      amplitude_sub (amplitude_sub (hP s j) (hP 0 j))
        (amplitude_add (line_valid (h₁ j) s) (line_valid (h₂ j) (s^2)))
    have hRf := hResidual (fun t => stationAxis_valid (hF t))
      (fun j => (hu j).1) (fun j => (hF₂ j).1)
    have hRg := hResidual (fun t => stationAxis_valid (hG t))
      (fun j => (hv₀ j).1) (fun j => (hG₂ j).1)
    let M := m*(ω*σ)^3
    have hRfPlus : stationSynthesisBound (Rf σ) M := by
      simpa only [Rf, M, abs_of_pos hσ] using (hFTests σ hPlus).2.2.2
    have hRfMinus : stationSynthesisBound (Rf (-σ)) M := by
      simpa only [Rf, M, abs_neg, abs_of_pos hσ] using (hFTests (-σ) hMinus).2.2.2
    have hRgPlus : stationSynthesisBound (Rg σ) M := by
      simpa only [Rg, M, abs_of_pos hσ] using (hGTests σ hPlus).2.2.2
    have hRgMinus : stationSynthesisBound (Rg (-σ)) M := by
      simpa only [Rg, M, abs_neg, abs_of_pos hσ] using (hGTests (-σ) hMinus).2.2.2
    have hDateA (s : ℝ) (j : AxisIndex ι) : Amplitude ((f s-g s) j) :=
      amplitude_sub (stationAxis_valid (hF s) j) (stationAxis_valid (hG s) j)
    have hGap := stationVelocityDifference_sub (hDateA σ) (hDateA (-σ))
      (hd σ hPlus) (hd (-σ) hMinus)
    have hRfGap := stationVelocityDifference_sub (hRf σ) (hRf (-σ)) hRfPlus hRfMinus
    have hRgGap := stationVelocityDifference_sub (hRg σ) (hRg (-σ)) hRgPlus hRgMinus
    have hCubic := stationVelocityDifference_sub
      (p := Rf σ-Rf (-σ)) (q := Rg σ-Rg (-σ))
      (fun j => amplitude_sub (hRf σ j) (hRf (-σ) j))
      (fun j => amplitude_sub (hRg σ j) (hRg (-σ) j)) hRfGap hRgGap
    have hTotal := stationVelocityDifference_sub
      (p := f σ-g σ-(f (-σ)-g (-σ))) (q := (Rf σ-Rf (-σ))-(Rg σ-Rg (-σ)))
      (fun j => amplitude_sub (hDateA σ j) (hDateA (-σ) j))
      (fun j => amplitude_sub (amplitude_sub (hRf σ j) (hRf (-σ) j))
        (amplitude_sub (hRg σ j) (hRg (-σ) j))) hGap hCubic
    have hCancel : (f σ-g σ-(f (-σ)-g (-σ))) -
        ((Rf σ-Rf (-σ))-(Rg σ-Rg (-σ))) = (2*σ) • (u-v₀) := by
      dsimp only [Rf, Rg]
      module
    rw [hCancel] at hTotal
    refine transfer (p := u-v₀) (q := u-v)
      (fun j => (EventuallyEq.rfl : u j =ᵐ[volume] u j).sub (hV j)) ?_
    intro a
    have hA := (stationAxis_sum (u-v₀) (fun j => amplitude_sub (hu j).1 (hv₀ j).1) a).1
    have hSum : (∑ j, a j • ((2*σ) • (u-v₀)) j) = (2*σ) • ∑ j, a j • (u-v₀) j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm (a j) (2*σ) ((u-v₀) j)
    have hScaled := hTotal a
    have hFactor : 0 < 2*σ := by positivity
    rw [hSum, normAmp_real_smul _ hA, abs_of_pos hFactor] at hScaled
    apply le_of_mul_le_mul_left _ hFactor
    calc
      _ ≤ ((δ+δ)+((M+M)+(M+M)))*Real.sqrt (∑ j, (a j)^2) := hScaled
      _ = 2*(δ+2*m*(ω*σ)^3)*Real.sqrt (∑ j, (a j)^2) := by dsimp only [M]; ring
      _ ≤ 2*(m*(ω*σ)*ν)*Real.sqrt (∑ j, (a j)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (Real.sqrt_nonneg _)
      _ = (2*σ)*((m*ω*ν)*Real.sqrt (∑ j, (a j)^2)) := by ring

end QG.Scalar.Measurements.Stations
