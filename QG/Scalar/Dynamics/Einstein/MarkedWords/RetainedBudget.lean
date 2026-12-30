import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedLower
import QG.Scalar.Dynamics.Einstein.MarkedWords.AnnularOrder

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Fields

open private annular_incident_norm from QG.Scalar.Dynamics.Einstein.MarkedWords.AnnularOrder
open private projection_sq_hasSum from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

set_option autoImplicit false

/-- The original dyadic weights on ordinary retained groups are paid by
the incoming energy graph of order 46/45. -/
theorem response_retained_ordinary_budget {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ (R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
      (A : ℝ) (order : ResponseRetainedRow ≃ ℕ) (v y : x.H.E),
      Graph (x.F.energy.power (46/45)) v y → ∀ I : Finset ℕ,
        ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖responseRetainedGroup S C R₀ patch A order v j‖)^2 ≤
          (B*‖y‖)^2 := by
  obtain ⟨D, hD, hLower⟩ := response_retained_lower S hF hC
  let B := D ^ (-(46/45 : ℝ))
  have hB : 0 ≤ B := Real.rpow_nonneg hD.le _
  refine ⟨B, hB, ?_⟩
  intro R₀ patch A order v y hy I
  let O := responseRetainedObservable c C R₀ patch
  let σ := O.spectral S
  let E (j : ℕ) := ⋃ i : Fin 3 × ℤ, responseRetainedEvent A order (i.1, j, i.2)
  let g := responseRetainedGroup S C R₀ patch A order
  have hE (j : ℕ) : MeasurableSet (E j) :=
    MeasurableSet.iUnion fun _ => responseRetainedEvent_measurable A order _
  have hGroup (w : x.H.E) (j : ℕ) : g w j = σ.P (E j) w :=
    response_retained_group_eq_projection S C R₀ patch A order w j
  have hApart : Pairwise (fun j l => Disjoint (E j) (E l)) := by
    intro j l hjl
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    have hne : (i.1, j, i.2) ≠ (k.1, l, k.2) :=
      fun h => hjl (congrArg (fun q : ResponseRetainedRow => q.2.1) h)
    exact Set.disjoint_left.mp (responseRetainedEvent_apart A order hne) hi hk
  have hGraph (j : ℕ) : Graph (x.F.energy.power (46/45)) (g v j) (g y j) := by
    rw [hGroup v j, hGroup y j, hF]
    rw [hF] at hy
    exact O.energy_graph S (powerMeas _) (hE j) hy
  have hRadius (j : ℕ) : 0 < r j := by dsimp only [r]; positivity
  have hPrice (j : ℕ) : r j ^ (23/15 : ℝ) * ‖g v j‖ ≤ B * ‖g y j‖ := by
    let L := D * r j ^ (3/2 : ℝ)
    have hL : 0 < L := mul_pos hD (Real.rpow_pos_of_pos (hRadius j) _)
    have hCap : x.F.energy.P (Ici L) (g v j) = g v j := hLower R₀ patch A order v j
    have hBand : ∀ᵐ e ∂x.F.energy.law (g v j), L ≤ 1 + e := by
      rw [← hCap, projLaw _ measurableSet_Ici]
      exact (ae_restrict_mem measurableSet_Ici).mono fun e he =>
        (show L ≤ e from he).trans (le_add_of_nonneg_left zero_le_one)
    have hNorm := annular_incident_norm x.F.energy (by norm_num : (0 : ℝ) ≤ 46/45)
      hL hBand (hGraph j)
    calc
      _ ≤ r j ^ (23/15 : ℝ) * (L ^ (-(46/45 : ℝ)) * ‖g y j‖) :=
        mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg (hRadius j).le _)
      _ = B * (r j ^ (23/15 : ℝ) * r j ^ (-(23/15 : ℝ))) * ‖g y j‖ := by
        dsimp only [L, B]
        rw [Real.mul_rpow hD.le (Real.rpow_nonneg (hRadius j).le _),
          ← Real.rpow_mul (hRadius j).le, show (3/2 : ℝ) * (-(46/45)) = -(23/15) by norm_num]
        ring
      _ = _ := by rw [← Real.rpow_add (hRadius j), add_neg_cancel, Real.rpow_zero, mul_one]
  have hSq := projection_sq_hasSum σ E hE hApart y
  have hBessel : ∑ j ∈ I, ‖σ.P (E j) y‖^2 ≤ ‖y‖^2 :=
    ((hSq.summable.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans_eq hSq.tsum_eq).trans
      (pow_le_pow_left₀ (norm_nonneg _) (O.contract S (MeasurableSet.iUnion hE) y) 2)
  calc
    _ ≤ ∑ j ∈ I, (B * ‖σ.P (E j) y‖)^2 :=
      Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (hRadius j).le _) (norm_nonneg _))
          (by rw [← hGroup]; exact hPrice j) 2
    _ = B^2 * ∑ j ∈ I, ‖σ.P (E j) y‖^2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ B^2 * ‖y‖^2 := mul_le_mul_of_nonneg_left hBessel (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

end QG.Scalar.Fields
