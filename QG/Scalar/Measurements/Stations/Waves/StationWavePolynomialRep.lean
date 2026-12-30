import QG.Scalar.Measurements.Stations.Waves.StationWaveAnnular
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomial

/-! A smooth spacetime representative for a finite annular radial synthesis. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWavePolynomialRep {T : ℝ} (hT : 0 < T)
    (S : Finset ℤ) (x : ℤ → Lp ℂ 2 (volume : Measure ℝ)) (hx : ∀ n, StationWaveAnnular (x n)) :
    ∃ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F ∧
      (∀ s, (s,(0:ℝ)) ∉ tsupport F) ∧
      ∀ s, ⇑(stationWavePolynomial T S x s) =ᵐ[volume] fun r => F (s,r) := by
  choose g hSmooth _ hAxis hRep using hx
  let χ (n : ℤ) (s : ℝ) : ℂ := fourier n (s : AddCircle T)
  let F (p : ℝ × ℝ) : ℂ := (Real.sqrt T)⁻¹ • ∑ n ∈ S, χ n p.1 • g n p.2
  have hχ (n : ℤ) : ContDiff ℝ ∞ (χ n) := by
    simp only [χ, fourier_coe_apply, mul_div_assoc, ← Complex.ofReal_div]
    have hScale : ContDiff ℝ ∞ (fun s : ℝ => s / T) :=
      contDiff_id.div contDiff_const (fun _ => hT.ne')
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hScale))
  have hF : ContDiff ℝ ∞ F :=
    (ContDiff.sum fun n _ =>
      ((hχ n).comp contDiff_fst).smul ((hSmooth n).comp contDiff_snd)).const_smul (Real.sqrt T)⁻¹
  refine ⟨F, hF, ?_, ?_⟩
  · intro s
    rw [notMem_tsupport_iff_eventuallyEq]
    have hZero : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ n ∈ S, g n r = 0 :=
      (eventually_all_finset S).mpr fun n _ => notMem_tsupport_iff_eventuallyEq.mp (hAxis n)
    have hSnd : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (s, (0 : ℝ))) (𝓝 0) :=
      continuous_snd.tendsto _
    filter_upwards [hSnd.eventually hZero] with p hp
    have hSum : (∑ n ∈ S, χ n p.1 • g n p.2) = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [hp n hn, smul_zero]
    simp only [F, hSum, smul_zero, Pi.zero_apply]
  · intro s
    let u (n : ℤ) := χ n s • x n
    have hTerm (n : ℤ) : ⇑(u n) =ᵐ[volume] fun r => χ n s • g n r :=
      (Lp.coeFn_smul _ _).trans ((hRep n).const_smul (χ n s))
    have hSum : ⇑(∑ n ∈ S, u n) =ᵐ[volume] fun r => ∑ n ∈ S, χ n s • g n r := by
      refine (Lp.coeFn_finsetSum S u).trans ?_
      filter_upwards [(eventually_all_finset S).mpr (fun n _ => hTerm n)] with r hr
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl hr
    exact (Lp.coeFn_smul _ _).trans (hSum.const_smul (Real.sqrt T)⁻¹)

end QG.Scalar.Measurements.Stations
