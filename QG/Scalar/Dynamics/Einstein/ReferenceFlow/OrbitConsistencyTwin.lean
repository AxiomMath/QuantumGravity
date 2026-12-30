import QG.Scalar.Laboratory.Newton.Flow.NewtonCopyVariation
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyDifference

/-! The ordered plateau copies agree in the scalar and moving first-difference limits. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Canonical Canonical.RadialDelay
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open QG.Scalar.Laboratory (NewtonFirstLimit newton_copy_variation newtonPlateauCopy newtonPhysicalEdge)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- With a common stage word, the two ordered copies have vanishing difference
and vanishing first difference quotient along bounded moving directions. -/
theorem orbit_consistency_twin (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, 0 < t → t ≤ r → K * t ^ 7 ≤ P.b₀ * a ^ 3 →
      Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ (j : ℕ → ℕ) (hj : ∀ n, P.first ≤ j n), Tendsto j atTop atTop →
      (∀ n, 1 ≤ ℓ (j n)) → ∀ {u : ℕ → E} {y : E}, ‖y‖ < t → Tendsto u atTop (𝓝 y) →
        let f (n : ℕ) (x : E) (q : ℝ) :=
          let W := P.words ⟨j n, hj n⟩
          newtonPlateauCopy c a (j n) W.saturation
            (newtonPhysicalEdge c a (P.start.trans (hj n)) (P.lower _ (hj n)) (P.upper _ (hj n))
              (P.widths _ (hj n)) x q)
        let diff n x := f n x 1 - f n x 2
        Tendsto (fun n => diff n (u n)) atTop (𝓝 0) ∧
          ∀ {v : ℕ → E} {t : ℕ → ℝ} {B : ℝ}, (∀ n, ‖v n‖ ≤ B) →
            (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
            Tendsto (fun n => (diff n (u n + t n • v n) - diff n (u n)) / t n) atTop (𝓝 0) := by
  obtain ⟨r, K, hr, hK, copy⟩ := newton_copy_variation c
  refine ⟨r, K, hr, hK, ?_⟩
  intro x U a C₀ m b ℓ d A P t ht htr hS hb hℓ j hj hjt hWidth u y hy hu f diff
  let p n := (P.words ⟨j n, hj n⟩).saturation
  have hp (n i : ℕ) (hi : i ≤ j n) (v : ℝ) (hv : v ∈ Icc (-(P.b₀ * a ^ 3)) (P.b₀ * a ^ 3)) :
      |iteratedDeriv i (p n).eval v - iteratedDeriv i id v| ≤
        Real.exp (-8 * (j n : ℝ) ^ 4) * (P.b₀ * a ^ 3) := by
    rw [← mul_assoc]
    exact (P.words ⟨j n, hj n⟩).saturation_jets i hi v hv
  have hLimit (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (w : ℕ → E) (hw : Tendsto w atTop (𝓝 y)) :
      NewtonFirstLimit w (diff ∘ φ) 0 0 := by
    have hjφ := hjt.comp hφ
    have edge {q : ℝ} (hq : 1 ≤ q) := copy a ht htr hS (fun n => j (φ n))
      (fun n => P.start.trans (hj (φ n))) (fun n => b (j (φ n))) (fun n => ℓ (j (φ n)))
      (fun n => P.lower _ (hj (φ n))) (fun n => P.upper _ (hj (φ n)))
      (fun n => hWidth (φ n)) hjφ (tendsto_natCast_atTop_atTop.comp (hb.comp hjφ))
      (hℓ.comp hjφ) (fun n => p (φ n)) (fun n => hp (φ n)) hq hy hw
    change NewtonFirstLimit w (fun n x => f (φ n) x 1 - f (φ n) x 2) 0 0
    simpa only [f, p, sub_self] using (edge (q := 1) le_rfl).sub (edge (q := 2) (by norm_num))
  refine ⟨(hLimit id tendsto_id u hu).value, ?_⟩
  intro v s B hv hs hs₀
  simpa only [map_zero, zero_apply, sub_zero] using
    orbit_consistency_difference hLimit hu hv hs hs₀

end QG.Scalar.Dynamics.Einstein
