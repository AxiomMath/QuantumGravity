import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Fields.Newton.Angular.HighWeakRadial
import QG.Scalar.Laboratory.Newton.Densities.NewtonUniformJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonHessianIncrements

/-! Polarization on a finite family of directions instead of the entire
strong ball. This retains the small mass of each weak input, even at
an unbounded laboratory-to-shell ratio. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Geometry.Dirichlet
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem restrict_increments (T : P →L[ℝ] E) {m : ℕ} {f : ℕ → E → ℝ}
    (h : ∀ n, ∃ p : MultilinearMap ℝ (fun _ : Fin (n+m) => E) ℝ,
      newtonIncrement f n = fun x => p (fun _ => x)) (n : ℕ) :
    ∃ p : MultilinearMap ℝ (fun _ : Fin (n+m) => P) ℝ,
      newtonIncrement (fun k => f k ∘ T) n = fun x => p (fun _ => x) := by
  obtain ⟨p,hp⟩ := h n
  refine ⟨p.compLinearMap (fun _ => T.toLinearMap),funext fun x => ?_⟩
  have he : newtonIncrement (fun k => f k ∘ T) n x = newtonIncrement f n (T x) := by
    cases n <;> rfl
  rw [he,hp]
  rfl

/-- For any number of prescribed strong directions the differentiated
scalar tests on the unit ball cost the weak Hessian bound on the
twelvefold ball times the two remaining weak radii. -/
theorem high_directional_series (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (k : ℕ) :
    ∃ M > (0:ℝ), ∀ {f : ℕ → E → ℝ}, NewtonIncrements 6 f →
      ∀ (T : P →L[ℝ] E) {C d : ℝ}, 0 ≤ C →
      (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ d) →
      (∀ n z, ‖z‖ ≤ 12 → ∀ v w,
        |fderiv ℝ (fderiv ℝ (f n)) (T z) v w| ≤ C * weakNorm v * weakNorm w) →
      ∀ n u, ‖u‖ ≤ 1 → HighDirectionalJets k u T d (f n) (M * (C * d^2)) := by
  obtain ⟨M,hM,price⟩ := newton_uniform_jets (E := P) (F := ℝ)
    (by norm_num : (0:ℝ) < 12) k
  refine ⟨M,hM,?_⟩
  intro f hf T C d hC hT hH n u hu
  have hd : 0 ≤ d := (weakNorm_nonneg _).trans (hT 0 (by simp))
  have charge : 0 ≤ C*d^2 := mul_nonneg hC (sq_nonneg _)
  have hu' : ‖u‖ ≤ (12:ℝ)/12 := by norm_num; exact hu
  have radial (m : ℕ) (z : P) (hz : ‖z‖ ≤ 12) :=
    high_weak_radial hf m (T z) hC (fun r hr => by
      rw [← map_smul]
      apply hH m
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hr.2).trans hz)
  have diag {p : ℕ} {g : ℕ → E → ℝ} (hg : NewtonIncrements p g) (i : ℕ) :
      ∃ D : MultilinearMap ℝ (fun _ : Fin (i+p) => E) ℝ,
        newtonIncrement g i = fun x => D (fun _ => x) := by
    obtain ⟨D,hD⟩ := hg i
    exact ⟨D.toMultilinearMap,hD⟩
  refine ⟨AnalyticOnNhd.contDiff (fun z _ => hf.analyticAt n z), ?_, ?_, ?_⟩
  · refine price charge _ (restrict_increments T (diag hf)) ?_ n u hu'
    intro m z hz
    rw [Function.comp_apply, Real.norm_eq_abs]
    exact (radial m z hz).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weakNorm_nonneg _) (hT z hz) 2) hC)
  · intro v hv
    let A := (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap
    refine price charge _ (restrict_increments T (hf.lift (d := 5) A)) ?_ n u hu'
    intro m z hz
    change ‖fderiv ℝ (f m) (T z) v‖ ≤ _
    rw [Real.norm_eq_abs, sq, ← mul_assoc]
    exact ((radial m z hz).2 v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hT z hz) hC) hv (weakNorm_nonneg _) (by positivity))
  · intro v w hv hw
    refine price charge _ (restrict_increments T (diag (hf.hessian (d := 4) v w))) ?_ n u hu'
    intro m z hz
    rw [Function.comp_apply, Real.norm_eq_abs, sq, ← mul_assoc]
    exact (hH m z hz v w).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hv hC) hw (weakNorm_nonneg _) (by positivity))

end QG.Scalar.Fields
