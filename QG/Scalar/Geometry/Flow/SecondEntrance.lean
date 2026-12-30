import QG.Scalar.Geometry.Flow.SmoothFamilies
import QG.Scalar.Geometry.Flow.TangentWindow

/-! A common small entrance with room for two nested tangent propagations. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

/-- A smooth ray stays within one tangent entrance size throughout a signed
interval that is strictly larger than the public second-variation interval. -/
theorem TangentWindow.second_entrance {c : Constants} {F : EinsteinFlow c} {d K : ℝ}
    (W : F.TangentWindow d K) :
    ∃ d₀ > 0, d₀ ≤ d ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {δ : ℝ} {x a : Amp}, δ ∈ Ioc 0 d₀ → SmoothEnergy x → xNorm 6 x ≤ δ → SmoothEnergy a →
        ∃ ε ∈ Ioc (0 : ℝ) d, ∃ r > 0, ∃ T > τ / δ, 4 * T < F.time / ε ∧
          (∀ h ∈ Ioo (-r) r, SmoothEnergy (x + h • a) ∧ xNorm 6 (x + h • a) ≤ ε ∧
            ∀ s, |s| ≤ T → xNorm 6 (F.flow (x + h • a) s) ≤ ε) ∧
          ∀ m, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (x + p.1 • a) p.2))
            (Ioo (-r) r ×ˢ Ioo (-T) T) := by
  obtain ⟨D, hD, hDF, hfamily⟩ := F.family_c1
  have hG : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hG₀ : 0 < F.growth := zero_lt_one.trans_le hG
  let d₀ := min D (d / (2 * F.growth))
  let τ := F.time / (32 * F.growth)
  have hden : 0 < 2 * F.growth := mul_pos (by norm_num) hG₀
  have hτ : 0 < τ := div_pos F.sizes.2.1 (mul_pos (by norm_num) hG₀)
  refine ⟨d₀, lt_min hD (div_pos W.positive hden), ?_, τ, hτ, ?_, ?_⟩
  · exact (min_le_right _ _).trans (div_le_self W.positive.le (by linarith))
  · exact div_le_self F.sizes.2.1.le (by linarith)
  intro δ x a hδ hx hsize ha
  have hδD : δ ∈ Ioc 0 D := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨mul_pos zero_lt_two hδ.1, mul_le_mul_of_nonneg_left (hδD.2.trans hDF) zero_le_two⟩
  let ε := F.growth * (2 * δ)
  have hε : ε ∈ Ioc 0 d := by
    refine ⟨mul_pos hG₀ hδ₂.1, ?_⟩
    have hc := (le_div_iff₀ hden).mp (hδ.2.trans (min_le_right _ _))
    change F.growth * (2 * δ) ≤ d
    calc
      F.growth * (2 * δ) = δ * (2 * F.growth) := by ring
      _ ≤ d := hc
  have hδε : 2 * δ ≤ ε := le_mul_of_one_le_left hδ₂.1.le hG
  let T := F.time / ε / 8
  have hTτ : τ / δ < T := by
    have heq : T = 2 * (τ / δ) := by
      dsimp only [T, ε, τ]
      field_simp [hG₀.ne', hδ.1.ne']
      ring
    rw [heq]
    linarith [div_pos hτ hδ.1]
  have hT₄ : 4 * T < F.time / ε := by
    dsimp only [T]
    linarith [div_pos F.sizes.2.1 hε.1]
  have hTε : T ≤ F.time / ε := div_le_self (div_nonneg F.sizes.2.1.le hε.1.le) (by norm_num)
  have hTδ : T ≤ F.time / δ :=
    hTε.trans (div_le_div_of_nonneg_left F.sizes.2.1.le hδ.1 (by linarith [hδ.1]))
  have hTsol : T ≤ 4 * F.time / (2 * δ) := by
    calc
      T ≤ F.time / ε := hTε
      _ ≤ F.time / (2 * δ) := div_le_div_of_nonneg_left F.sizes.2.1.le hδ₂.1 hδε
      _ ≤ 4 * F.time / (2 * δ) := div_le_div_of_nonneg_right (by linarith [F.sizes.2.1]) hδ₂.1.le
  let z (h : ℝ) := x + h • a
  have hz : TangentBuffer.SmoothFamily z univ := by
    simpa only [z, add_comm] using smoothFamily_kick (smoothFamily_ray ha) hx
  have hzsize : xNorm 6 (z 0) ≤ δ := by simpa only [z, zero_smul, add_zero] using hsize
  obtain ⟨r, hr, _, T', hT', hsize', hc⟩ :=
    hfamily isOpen_univ (mem_univ (0 : ℝ)) hz hzsize hδD
  have hball : Ioo (-r) r = Metric.ball (0 : ℝ) r := by
    ext h
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, mem_Ioo, abs_lt]
  refine ⟨ε, hε, r, hr, T, hTτ, hT₄, ?_, ?_⟩
  · intro h hh
    rw [hball] at hh
    have hhS := hz.1 h (mem_univ h)
    have hhsize := (hsize' h hh).1
    refine ⟨hhS, hhsize.trans hδε, fun s hs => ?_⟩
    exact (F.solved (z h) hhS (2 * δ) hhsize hδ₂).2 s (hs.trans hTsol)
  · intro m
    exact (hc m).mono (Set.prod_mono hball.le (Ioo_subset_Ioo
      (neg_le_neg (hTδ.trans hT'.le)) (hTδ.trans hT'.le)))

end QG.Scalar.Geometry.EinsteinFlow
