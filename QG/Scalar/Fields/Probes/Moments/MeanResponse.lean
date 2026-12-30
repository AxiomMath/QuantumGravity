import QG.ScalarModel.Motion
import QG.Boson.Free
import QG.Spectral.Powers
import QG.Recognition.Readings
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! The density response means from equal-split spectral graph forms. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Fields
open ScalarModel Recognition Spectral

/-- A finite spectral moment gives the square-summable graph vectors of the half power,
with their total squared norm equal to the moment. -/
theorem moment_power_vectors {H : Hilbert} {A : Spectrum H} (hA : A.nonnegative)
    (ρ : Density H.E) (p : ℝ) (hm : moment A ρ p < ⊤) :
    ∃ v : ℕ → H.E, (∀ j, Graph (A.power (p / 2)) (ρ.vec j) (v j)) ∧
      HasSum (fun j => ‖v j‖ ^ 2) (moment A ρ p).toReal := by
  let w (e : ℝ) := (1 + e) ^ p
  let mass (j : ℕ) := ∫⁻ e, ENNReal.ofReal ((1 + max e 0) ^ p) ∂A.law (ρ.vec j)
  have hw : Measurable w := by unfold w; fun_prop
  have hn (j : ℕ) : 0 ≤ᵐ[A.law (ρ.vec j)] w :=
    (positiveAE hA (ρ.vec j)).mono fun e he => Real.rpow_nonneg (by linarith) p
  have he (j : ℕ) : (∫⁻ e, ENNReal.ofReal (w e) ∂A.law (ρ.vec j)) = mass j := by
    apply lintegral_congr_ae
    filter_upwards [positiveAE hA (ρ.vec j)] with e he
    rw [max_eq_left he]
  have hi (j : ℕ) : Integrable w (A.law (ρ.vec j)) := by
    refine ⟨hw.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hn j)).mpr ?_⟩
    rw [he j]
    exact (ENNReal.le_tsum (f := mass) j).trans_lt hm
  have hp : 2 * (p / 2) = p := by ring
  have hd (j : ℕ) : ρ.vec j ∈ (A.power (p / 2)).domain := by
    apply (powerMoment hA _ _).mpr
    simpa only [hp] using hi j
  let v (j : ℕ) := (A.power (p / 2)) ⟨ρ.vec j, hd j⟩
  have hv (j : ℕ) : Graph (A.power (p / 2)) (ρ.vec j) (v j) := ⟨hd j, rfl⟩
  have hv'mass (j : ℕ) : ENNReal.ofReal (‖v j‖ ^ 2) = mass j := by
    rw [powerNorm hA (hv j), hp]
    exact (ofReal_integral_eq_lintegral_ofReal (hi j) (hn j)).trans (he j)
  have htotal : (∑' j, ENNReal.ofReal (‖v j‖ ^ 2)) = moment A ρ p := by
    simp_rw [hv'mass]
    rfl
  have hs : Summable (fun j => ‖v j‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal (f := fun j => ENNReal.ofReal (‖v j‖ ^ 2)) (htotal.trans_ne hm.ne)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs] at htotal
  have ha := congrArg ENNReal.toReal htotal
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))] at ha
  exact ⟨v, hv, ha ▸ hs.hasSum⟩

variable {c : Constants} {x : Realized c}

private theorem formResponse_hasSum {p : ℝ} (hp : 46 / 15 ≤ p)
    (ρ : Density x.H.E) {v : ℕ → x.H.E} {m : ℝ}
    (hv : ∀ j, Graph (x.F.energy.power (p / 2)) (ρ.vec j) (v j))
    (hm : HasSum (fun j => ‖v j‖ ^ 2) m)
    {T : x.H.E → x.H.E} {B : Op x.H} (he : FormExtension (x := x) T p (p / 2) B) :
    HasSum (fun j => ⟪ρ.vec j, T (ρ.vec j)⟫_ℂ) (∑' j, ⟪v j, B (v j)⟫_ℂ) ∧
      ‖∑' j, ⟪v j, B (v j)⟫_ℂ‖ ≤ ‖B‖ * m := by
  have hA := (Boson.freeOrbit x.F c.quantum).positive
  have hp' : 23 / 15 ≤ p / 2 := by linarith
  have hs : HasSum (fun j => ⟪v j, B (v j)⟫_ℂ) (∑' j, ⟪v j, B (v j)⟫_ℂ) :=
    (Summable.of_norm_bounded (hm.summable.mul_left ‖B‖) fun j => diagonalBound le_rfl (v j)).hasSum
  refine ⟨?_, hs.norm_le_of_bounded (hm.mul_left ‖B‖) fun j => diagonalBound le_rfl (v j)⟩
  have hform (j : ℕ) : ⟪v j, B (v j)⟫_ℂ = ⟪ρ.vec j, T (ρ.vec j)⟫_ℂ :=
    he _ _ _ _ (hv j) (by rw [show p - p / 2 = p / 2 by ring]; exact hv j)
      (powerDomainAnti hA hp' (hv j).choose)
  simpa only [hform] using hs

/-- Amplified strong convergence at the threshold controls the mean of each fixed density
of finite threshold moment. -/
theorem responseMean_fixed {T : ℕ → x.H.E → x.H.E} {B : ℕ → Op x.H}
    (he : ∀ᶠ n in atTop, FormExtension (x := x) (T n) (46 / 15) ((46 / 15) / 2) (B n))
    (hB : AmplifiedStrong B) (ρ : Density x.H.E) (hm : moment x.F.energy ρ (46 / 15) < ⊤) :
    ResponseMean (x := x) T (fun _ => ρ) := by
  obtain ⟨v, hv, hm'⟩ := moment_power_vectors (Boson.freeOrbit x.F c.quantum).positive ρ _ hm
  obtain ⟨C, hC⟩ := banach_steinhaus (g := B) fun z => by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hB.1 z).1).exists_norm_le
    exact ⟨C, fun n => hC _ (Set.mem_range_self n)⟩
  have hlim : Tendsto (fun n => ∑' j, ⟪v j, B n (v j)⟫_ℂ) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℂ)) (hm'.summable.mul_left C)
        (fun j => by simpa only [inner_zero_right] using
          tendsto_const_nhds.inner (𝕜 := ℂ) (x := v j) (hB.1 (v j)).1)
        (Eventually.of_forall fun n j => diagonalBound (hC n) (v j)))
  intro ε hε
  filter_upwards [he, hlim.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ε by simpa using hε)]
    with n hn hsmall
  exact ⟨_, hsmall, (formResponse_hasSum le_rfl ρ hv hm' hn).1⟩

/-- In operator norm convergence the density may move with the sequence, provided its
higher moments have one finite upper bound. -/
theorem responseMean_moving {T : ℕ → x.H.E → x.H.E} {B : ℕ → Op x.H} {p : ℝ}
    (hp : 46 / 15 < p)
    (he : ∀ᶠ n in atTop, FormExtension (x := x) (T n) p (p / 2) (B n))
    (hB : Tendsto B atTop (𝓝 0)) (ρ : ℕ → Density x.H.E)
    (hm : (⨆ n, moment x.F.energy (ρ n) p) < ⊤) : ResponseMean (x := x) T ρ := by
  let M := (⨆ n, moment x.F.energy (ρ n) p).toReal
  have hm_le (n : ℕ) : moment x.F.energy (ρ n) p ≤ ⨆ j, moment x.F.energy (ρ j) p :=
    le_iSup (fun j => moment x.F.energy (ρ j) p) n
  have hlim : Tendsto (fun n => ‖B n‖ * M) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_mul] using hB.norm.mul_const M
  intro ε hε
  filter_upwards [he, hlim.eventually_lt_const hε] with n hn hsmall
  obtain ⟨v, hv, hvsum⟩ := moment_power_vectors (Boson.freeOrbit x.F c.quantum).positive
    (ρ n) p ((hm_le n).trans_lt hm)
  obtain ⟨hs, hb⟩ := formResponse_hasSum hp.le (ρ n) hv hvsum hn
  have hbound := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hm.ne (hm_le n)) (norm_nonneg (B n))
  exact ⟨_, (hb.trans hbound).trans_lt hsmall, hs⟩

end QG.Scalar.Fields
