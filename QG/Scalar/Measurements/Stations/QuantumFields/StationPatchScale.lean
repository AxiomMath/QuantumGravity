import QG.Canonical.Faces

/-! Real scalar multiplication preserves the completed angular patch. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal
open QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond patch)

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem scale_sum_lintegral {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : ι → α → ℝ) (r : ℝ) :
    (∑' j, ∫⁻ t, ENNReal.ofReal (r ^ 2 * q j t) ∂μ) =
      ENNReal.ofReal (r ^ 2) * (∑' j, ∫⁻ t, ENNReal.ofReal (q j t) ∂μ) := by
  simp_rw [ENNReal.ofReal_mul (sq_nonneg r), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.tsum_mul_left

private theorem halfSq_real_smul (F : Profile) (r : ℝ) :
    halfSq (r • F) = ENNReal.ofReal (r ^ 2) * halfSq F := by
  let q (j : ModeIndex) (t : ℝ × ℝ) := ((F j t.1 - F j t.2) / (t.1 - t.2)) ^ 2
  have he (j : ModeIndex) (t : ℝ × ℝ) :
      (((r • F) j t.1 - (r • F) j t.2) / (t.1 - t.2)) ^ 2 = r ^ 2 * q j t := by
    simp only [q, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc, mul_pow]
  simp only [halfSq, he]
  rw [scale_sum_lintegral volume q r]
  ac_rfl

private theorem smoothList_real_smul {F : Profile} {I : Set ℝ}
    (hF : smoothList F I) (r : ℝ) : smoothList (r • F) I := by
  obtain ⟨⟨K, hK, hKI, hKF⟩, hsmooth, hfinite⟩ := hF
  refine ⟨⟨K, hK, hKI, ?_⟩, ?_, ?_⟩
  · intro j
    exact (tsupport_smul_subset_right (fun _ : ℝ => r) (F j)).trans (hKF j)
  · intro j n
    exact (hsmooth j n).const_smul r
  · intro n m
    let q (j : ModeIndex) (t : ℝ) :=
      ((j.degree : ℝ) + 1) ^ m * (iteratedDeriv n (F j) t) ^ 2
    have he (j : ModeIndex) (t : ℝ) :
        ((j.degree : ℝ) + 1) ^ m * (iteratedDeriv n ((r • F) j) t) ^ 2 =
          r ^ 2 * q j t := by
      change ((j.degree : ℝ) + 1) ^ m * (iteratedDeriv n (fun v => r * F j v) t) ^ 2 = _
      rw [iteratedDeriv_const_mul_field]
      dsimp [q]
      ring
    simp only [he]
    rw [scale_sum_lintegral volume q r]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfinite n m)

private theorem scale_approximation {ε : ℝ} (hε : 0 < ε) (r : ℝ)
    {F : Profile} (h : halfSq F < ENNReal.ofReal (ε / (1 + r ^ 2))) :
    halfSq (r • F) < ENNReal.ofReal ε := by
  rw [halfSq_real_smul]
  calc
    _ ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (ε / (1 + r ^ 2)) := by
      gcongr
    _ = ENNReal.ofReal (r ^ 2 * (ε / (1 + r ^ 2))) :=
      (ENNReal.ofReal_mul (sq_nonneg r)).symm
    _ < ENNReal.ofReal ε := by
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 1 + r ^ 2)]
      nlinarith

private theorem completed_real_smul {B : ℝ} {F : Profile} (hF : completed B F) (r : ℝ) :
    completed B (r • F) := by
  have hm (j : ModeIndex) := (hF.1 j).1
  refine ⟨fun j => ⟨(hm j).const_smul r, ?_⟩, ?_, ?_⟩
  · intro t ht
    simp only [Pi.smul_apply, (hF.1 j).2 t ht, smul_zero]
  · rw [halfSq_real_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2.1
  · intro ε hε
    obtain ⟨G, hG, hFG⟩ := hF.2.2 (ε / (1 + r ^ 2)) (by positivity)
    refine ⟨r • G, smoothList_real_smul hG r, ?_⟩
    rw [← smul_sub]
    exact scale_approximation hε r hFG

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {I : Set ℝ} {O : Disk}

private theorem supportedPotential_real_smul {a : Species → Function4}
    (ha : supportedPotential I O a) (r : ℝ) : supportedPotential I O (r • a) := by
  intro j
  have hs : tsupport ((r • a) j) ⊆ tsupport (a j) :=
    tsupport_smul_subset_right (fun _ : Four => r) (a j)
  exact ⟨fun m => ((ha j).1 m).const_smul r,
    (ha j).2.1.of_isClosed_subset isClosed_closure hs, hs.trans (ha j).2.2⟩

private theorem angularRead_real_smul (D : Diamond e b z) (H : Harmonics)
    (a : Species → Function4) (r : ℝ) :
    QG.Canonical.Null.angularRead H D (r • a) = r • QG.Canonical.Null.angularRead H D a := by
  funext j t
  have hRead : readScalar H j (fun v => (r • a) j.type (t,v)) =
      r * readScalar H j (fun v => a j.type (t,v)) := by
    simp only [readScalar, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  simp only [QG.Canonical.Null.angularRead, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp
  · rw [show readScalar H j (fun v => r * a j.type (t,v)) =
      r * readScalar H j (fun v => a j.type (t,v)) from hRead, mul_assoc]

/-- The full real line through a completed profile stays in the same angular patch. -/
theorem station_patch_real_smul {F : Profile} (hF : F ∈ patch H D I O) (r : ℝ) :
    r • F ∈ patch H D I O := by
  refine ⟨completed_real_smul hF.1 r, ?_⟩
  intro ε hε
  obtain ⟨a, ha, haF⟩ := hF.2 (ε / (1 + r ^ 2)) (by positivity)
  refine ⟨r • a, supportedPotential_real_smul ha r, ?_⟩
  rw [angularRead_real_smul, ← smul_sub]
  exact scale_approximation hε r haF

end QG.Scalar.Measurements.Stations
