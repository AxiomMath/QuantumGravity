import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeries
import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! A single order-zero polynomial occupies one component of the transformed grazing series. -/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel (Axis Component Space3)
open QG.Scalar.Laboratory (faceFlatComplexFourier)
open QG.Scalar.Measurements.Stations (pilotGrazingSeries pilotGrazingWave pilotGrazingEval)

set_option autoImplicit false

local notation "Mat" => Matrix Axis Axis ℂ
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

theorem flight_frame_time_single {k n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {P : Poly} (hP : P.totalDegree ≤ n) (hC : ∀ h, ‖coeff h P‖ ≤ R)
    (a : Component) :
    ∃ u : ℕ → Component → Poly,
      (∀ i ≤ k, ∀ j, (u i j).totalDegree ≤ n+i*(k+2) ∧ ∀ h, ‖coeff h (u i j)‖ ≤ R) ∧
      ∀ {l : ℝ} {y p : Space3} {Z : Mat} {f : Env},
      (∀ z, f z = pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z P) z) →
      ∀ {q : ℕ → Component → Poly}, (∀ i ≤ k, q i = u i) →
      ∀ {g : Component → Env}, (∀ j z, g j z = pilotGrazingSeries l y p Z q k j z) →
        (fun j => (faceFlatComplexFourier (g j)).toLp 2 volume) =
          Pi.single a ((faceFlatComplexFourier f).toLp 2 volume) := by
  let u (i : ℕ) (j : Component) : Poly := if i = 0 ∧ j = a then P else 0
  refine ⟨u, ?_, ?_⟩
  · intro i _ j
    by_cases hij : i = 0 ∧ j = a
    · simp only [u, ite_eq_left hij]
      exact ⟨hP.trans (Nat.le_add_right _ _), hC⟩
    · have hR0 : 0 ≤ R := zero_le_one.trans hR
      simp [u, hij, hR0]
  · intro l y p Z f hf q hq g hg
    have hSeries (j : Component) (z : Space3) :
        g j z = pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z (u 0 j)) z := by
      rw [hg, pilotGrazingSeries, Finset.sum_eq_single 0]
      · rw [hq 0 (Nat.zero_le k), pow_zero, one_mul]
      · intro i hi hi0
        have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        simp [hq i hik, u, hi0, pilotGrazingWave, pilotGrazingEval]
      · simp
    funext j
    by_cases hja : j = a
    · subst j
      have hga : g a = f := SchwartzMap.ext fun z => by
        rw [hSeries, show u 0 a = P by simp [u], hf]
      rw [hga, Pi.single_eq_same]
    · have hgj : g j = 0 := SchwartzMap.ext fun z => by
        simpa [u, hja, pilotGrazingWave, pilotGrazingEval] using hSeries j z
      rw [hgj, Pi.single_eq_of_ne hja]
      have hFourier : faceFlatComplexFourier (0 : Env) = 0 := by
        simp [faceFlatComplexFourier]
      rw [hFourier]
      change SchwartzMap.toLpCLM ℝ ℂ 2 volume (0 : Env) = 0
      exact map_zero _

end QG.Scalar.Fields
