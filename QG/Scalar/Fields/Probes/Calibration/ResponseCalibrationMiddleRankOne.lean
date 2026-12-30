import QG.Boson.TripleBound
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Rank-one Cartesian contractions on the unchanged spectator measure. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open Boson

variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure B} {ρ : Measure X}
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

omit [SigmaFinite μ] in
private theorem middle_rankOne_memLp {a : A → ℂ} {b : B → ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 ν) :
    MemLp (fun z : A × B => a z.1 * conj (b z.2)) 2 (μ.prod ν) := by
  refine (memLp_two_iff_integrable_sq_norm (ha.aestronglyMeasurable.comp_fst.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable.comp_snd))).mpr ?_
  simpa only [Pi.mul_apply, norm_mul, Complex.norm_conj, mul_pow] using
    (ha.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
      (hb.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))

/-- Contract a square-integrable Cartesian kernel with the two raw
endpoint profiles, sharing the unchanged spectator variable. -/
theorem responseCalibration_middle_pair {a : A × X → ℂ} {b : B × X → ℂ}
    (ha : MemLp a 2 (μ.prod ρ)) (hb : MemLp b 2 (ν.prod ρ))
    {K : A × B → ℂ} (hK : MemLp K 2 (μ.prod ν)) :
    let F (z : (A × B) × X) := K z.1 * conj (a (z.1.1,z.2)) * b (z.1.2,z.2)
    Integrable F ((μ.prod ν).prod ρ) ∧
      ‖∫ z, F z ∂((μ.prod ν).prod ρ)‖ ≤
        Real.sqrt (∫ z, ‖K z‖^2 ∂μ.prod ν) *
        Real.sqrt (∫ z, ‖a z‖^2 ∂μ.prod ρ) *
        Real.sqrt (∫ z, ‖b z‖^2 ∂ν.prod ρ) := by
  intro F
  have hm : AEStronglyMeasurable F ((μ.prod ν).prod ρ) := (hK.aestronglyMeasurable.comp_fst.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
        (triple_fst_quasiMeasurePreserving (μ := μ) (ν := ν) (ρ := ρ))))).mul
    (hb.aestronglyMeasurable.comp_quasiMeasurePreserving
      (triple_snd_quasiMeasurePreserving (μ := μ) (ν := ν) (ρ := ρ)))
  exact triple_bound ha hb hK hm (ae_of_all _ fun z => by simp only [F, norm_mul, Complex.norm_conj, le_rfl])

/-- The Cartesian matrix of a rank-one kernel equals the spectator
pairing of the two contracted endpoints, in the creator-left orientation. -/
theorem responseCalibration_middle_rankOne {a : A × X → ℂ} {b : B × X → ℂ}
    (ha : MemLp a 2 (μ.prod ρ)) (hb : MemLp b 2 (ν.prod ρ))
    {f : A → ℂ} {g : B → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    let K (z : A × B) := f z.1 * conj (g z.2)
    (∫ z : (A × B) × X, K z.1 * conj (a (z.1.1,z.2)) * b (z.1.2,z.2) ∂((μ.prod ν).prod ρ)) =
      ∫ s, conj (∫ u, conj (f u) * a (u,s) ∂μ) * (∫ v, conj (g v) * b (v,s) ∂ν) ∂ρ := by
  intro K
  let F (z : (A × B) × X) := K z.1 * conj (a (z.1.1,z.2)) * b (z.1.2,z.2)
  have hF : Integrable F ((μ.prod ν).prod ρ) :=
    (responseCalibration_middle_pair ha hb (middle_rankOne_memLp hf hg)).1
  change (∫ z, F z ∂((μ.prod ν).prod ρ)) = _
  rw [integral_prod_symm _ hF]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    let u (k : A) := conj (conj (f k) * a (k,s))
    let v (k : B) := conj (g k) * b (k,s)
    have hEq (z : A × B) : F (z,s) = u z.1 * v z.2 := by
      simp only [F, K, u, v, map_mul, RCLike.conj_conj]
      ring
    simp_rw [hEq]
    rw [integral_prod_mul, show u = fun k => conj (conj (f k) * a (k,s)) from rfl, integral_conj]

end QG.Scalar.Fields
