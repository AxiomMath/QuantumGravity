import QG.Scalar.Geometry.Flow.CommutatorBound
import QG.Scalar.Geometry.Flow.WordDynamics
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Geometry.Flow.CutLimit
import QG.Scalar.Geometry.Flow.JetUniform

/-! Uniform weighted velocity bounds for a family of frequency-cut data
with bounded weighted position norms and a tame commutator estimate. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

private theorem cutVelocity_word_split {n : ℕ} (a : Fin n → Axis) (N : ℕ) (y : Amp) :
    spatialWord a (vectorField (energyCutoff N (G.grad y))) =
      vectorField (energyCutoff N (G.linearization y (spatialWord a y))) +
      vectorField (energyCutoff N (G.wordRemainder a y)) := by
  rw [spatialWord_vectorField, spatialWord_cutoff]
  classical
  funext k i
  by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ)
  · simp [vectorField, energyCutoff, wordRemainder, hk]
    ring
  · simp [vectorField, energyCutoff, hk]

/-- The tame remainder bound and uniform weighted amplitude bounds
control the cutoff velocities at every weighted order on one phase ball. -/
theorem velocity_orders {r : ℝ} (hr : 0 < r) (h : G.TameRemainders r) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧ ∀ {s T : ℝ} {u : ℕ → ℝ → Amp}, s ≤ r₀ →
      (∀ N t, |t| ≤ T → inBall s (u N t) ∧ SmoothEnergy (u N t)) →
      (∀ m : ℕ, ∃ C : ℝ, ∀ N t, |t| ≤ T → xNorm m (u N t) ≤ C) →
      ∀ m : ℕ, ∃ K : ℝ, ∀ N t, |t| ≤ T → xNorm m (u N t) ≤ K ∧
        xNorm m (vectorField (energyCutoff N (G.grad (u N t)))) ≤ K := by
  obtain ⟨ρ, hρ, hρG, hJ⟩ := G.jet_uniform
  obtain ⟨D, hD, hJet⟩ := hJ 1
  let r₀ := min r ρ
  have h₀r : r₀ ≤ r := min_le_left _ _
  have h₀ρ : r₀ ≤ ρ := min_le_right _ _
  have h₀G := h₀ρ.trans hρG
  refine ⟨r₀, lt_min hr hρ, h₀G, ?_⟩
  intro s T u hs hu hbounds m
  choose C hC using hbounds
  let p := max m 6
  have hmp : m ≤ p := le_max_left _ _
  obtain ⟨A, hA, hArem⟩ := h p (le_max_right _ _)
  let M := max 1 (max (C (p - 1)) (max (C p) (C (2 + m))))
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  have hMprev : C (p - 1) ≤ M := le_max_of_le_right (le_max_left _ _)
  have hMp : C p ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hMm : C (2 + m) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  let L := Real.sqrt (Fintype.card Component) * (D * M)
  let R := A * M ^ (p + 1) * M * M
  refine ⟨max (C m) (4 ^ m * (L + R)), ?_⟩
  intro N t ht
  refine ⟨(hC m N t ht).trans (le_max_left _ _), ?_⟩
  let y := u N t
  obtain ⟨hy, hyS⟩ := hu N t ht
  have hyr : inBall r y := ⟨hy.1, hy.2.trans_le (hs.trans h₀r)⟩
  have hyρ : inBall ρ y := ⟨hy.1, hy.2.trans_le (hs.trans h₀ρ)⟩
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le (hs.trans h₀G)⟩
  have hDF : ‖fderiv ℝ (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_one] using hJet y hyρ 1 le_rfl
  have hwords (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :
      X 0 (spatialWord a (vectorField (energyCutoff N (G.grad y)))) ∧
        normAmp (spatialWord a (vectorField (energyCutoff N (G.grad y)))) ≤ L + R := by
    let w := spatialWord a y
    let wlin := vectorField (energyCutoff N (G.linearization y w))
    let wrem := vectorField (energyCutoff N (G.wordRemainder a y))
    have hw := spatialWord_bound 2 a (hyS (2 + n))
    have hwh : xNorm 2 w ≤ M := hw.2.trans
      (((lower_X (Nat.add_le_add_left hn 2) (hyS (2 + m))).2.trans (hC (2 + m) N t ht)).trans hMm)
    have hlinX := G.linearization_X y w
    have hlin : X 0 wlin ∧ normAmp wlin ≤ L := by
      have hc := cutoff_order_bound N hlinX
      have hb := vectorField_amplitude_bound hc.1
      refine ⟨cutJ_X N (lower_X (by decide : 0 ≤ 2) hlinX).1, hb.2.trans (hc.2.trans ?_)⟩
      apply (xNorm_le_coordinates hlinX).trans
      rw [G.coordinates_linearization hyG]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      refine ((fderiv ℝ (physicalRiesz ∘ G.load) (coordinates 2 y)).le_opNorm _).trans ?_
      exact mul_le_mul hDF ((coordinates_norm_le_xNorm hw.1).trans hwh) (norm_nonneg _) hD.le
    have hremX : X 2 (G.wordRemainder a y) :=
      x_sub (G.grad_spatialWord hyG hyS a).1 hlinX
    have hremX₀ : X 0 wrem := cutJ_X N (lower_X (by decide : 0 ≤ 2) hremX).1
    have hrem : normAmp wrem ≤ R := by
      have hb := hArem y hyr hyS n (hn.trans hmp) a N
      have hprev : xNorm (p - 1) y ≤ M := (hC (p - 1) N t ht).trans hMprev
      have hpM : xNorm p y ≤ M := (hC p N t ht).trans hMp
      have hbase : max 1 (xNorm (p - 1) y) ≤ M := max_le hM₁ hprev
      apply hb.trans
      dsimp only [R]
      gcongr <;> exact xNorm_nonneg _ _
    rw [G.cutVelocity_word_split]
    change X 0 (wlin + wrem) ∧ normAmp (wlin + wrem) ≤ L + R
    refine ⟨x_add hlin.1 hremX₀, ?_⟩
    have htri := xNorm_add_le hlin.1 hremX₀
    simp only [xNorm_zero_eq_normAmp] at htri
    exact htri.trans (add_le_add hlin.2 hrem)
  exact (xNorm_bound_of_spatialWord m hwords).2.trans (le_max_right _ _)

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
