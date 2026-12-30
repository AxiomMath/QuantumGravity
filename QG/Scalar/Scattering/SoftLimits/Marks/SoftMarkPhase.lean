import QG.Scalar.Scattering.Trees.Expansion.FastTreePhase
import QG.Scalar.Scattering.Trees.Expansion.FastTreeMoving

/-! Oscillatory decay for the sum and crossed marked phases. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- The phase at one intermediate momentum of the soft marked term. -/
def softMarkPhase (cross : Bool) (r s : ℝ) (q : Shell 2) (p : Space3) : ℝ :=
  if cross then -r * (‖p + q 1‖ - ‖p‖) - s * (‖p‖ + ‖q 0 - p‖)
  else -r * (‖p‖ + ‖q 0 + q 1 - p‖)

private def sumLeg : Fin 4 → Shell 4 →ₗ[ℝ] Space3 :=
  let coord (i : Fin 4) : Shell 4 →ₗ[ℝ] Space3 := LinearMap.proj i
  ![coord 2,coord 0 + coord 1 - coord 2,coord 3,coord 0 + coord 1 - coord 3]

private theorem sumLeg_surjective (i : Fin 4) : Function.Surjective (sumLeg i) := by
  intro q
  fin_cases i
  · exact ⟨![0,0,q,0],rfl⟩
  · exact ⟨![q,0,0,0],by change q + 0 - 0 = q; simp⟩
  · exact ⟨![0,0,0,q],rfl⟩
  · exact ⟨![q,0,0,0],by change q + 0 - 0 = q; simp⟩

private theorem sumLeg_witness {w : Fin 4 → ℝ} (hw : w ≠ 0) :
    ∃ v : Shell 4, (∑ i, w i * ‖sumLeg i v‖) ≠ 0 := by
  by_contra! hzero
  let e : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hLine (a p q : ℝ) :
      w 0 * |p| + w 1 * |a-p| + w 2 * |q| + w 3 * |a-q| = 0 := by
    have h := hzero ![a • e,0,p • e,q • e]
    rw [Fin.sum_univ_four] at h
    change w 0 * ‖p • e‖ + w 1 * ‖a • e + 0 - p • e‖ +
      w 2 * ‖q • e‖ + w 3 * ‖a • e + 0 - q • e‖ = 0 at h
    simpa only [add_zero, ← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one] using h
  have ha := hLine 1 0 0
  have hp := hLine 0 1 0
  have hq := hLine 0 0 1
  have hap := hLine 1 1 0
  norm_num at ha hp hq hap
  apply hw
  funext i
  change w i = 0
  fin_cases i
  · change w 0 = 0
    linarith only [ha,hp,hap]
  · change w 1 = 0
    linarith only [ha,hp,hap]
  · change w 2 = 0
    linarith only [ha,hp,hq,hap]
  · change w 3 = 0
    linarith only [ha,hp,hap]

private def crossLeg : Fin 6 → Shell 4 →ₗ[ℝ] Space3 :=
  let coord (i : Fin 4) : Shell 4 →ₗ[ℝ] Space3 := LinearMap.proj i
  ![coord 2 + coord 1,coord 2,coord 0 - coord 2,
    coord 3 + coord 1,coord 3,coord 0 - coord 3]

private theorem crossLeg_surjective (i : Fin 6) : Function.Surjective (crossLeg i) := by
  intro q
  fin_cases i
  · exact ⟨![0,q,0,0],zero_add q⟩
  · exact ⟨![0,0,q,0],rfl⟩
  · exact ⟨![q,0,0,0],sub_zero q⟩
  · exact ⟨![0,q,0,0],zero_add q⟩
  · exact ⟨![0,0,0,q],rfl⟩
  · exact ⟨![q,0,0,0],sub_zero q⟩

private theorem crossLeg_witness {w : Fin 6 → ℝ} (hw : w ≠ 0) :
    ∃ v : Shell 4, (∑ i, w i * ‖crossLeg i v‖) ≠ 0 := by
  by_contra! hzero
  let e : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hLine (a b p q : ℝ) :
      w 0 * |p+b| + w 1 * |p| + w 2 * |a-p| +
        w 3 * |q+b| + w 4 * |q| + w 5 * |a-q| = 0 := by
    have h := hzero ![a • e,b • e,p • e,q • e]
    rw [Fin.sum_univ_six] at h
    change w 0 * ‖p • e + b • e‖ + w 1 * ‖p • e‖ + w 2 * ‖a • e - p • e‖ +
      w 3 * ‖q • e + b • e‖ + w 4 * ‖q • e‖ + w 5 * ‖a • e - q • e‖ = 0 at h
    simpa only [← add_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one] using h
  have ha := hLine 1 0 0 0
  have hb := hLine 0 1 0 0
  have hp := hLine 0 0 1 0
  have hq := hLine 0 0 0 1
  have hap := hLine 1 0 1 0
  have hbp := hLine 0 (-1) 1 0
  norm_num at ha hb hp hq hap hbp
  apply hw
  funext i
  change w i = 0
  fin_cases i
  · change w 0 = 0
    linarith only [hb,hp,hbp]
  · change w 1 = 0
    linarith only [ha,hb,hp,hap,hbp]
  · change w 2 = 0
    linarith only [ha,hp,hap]
  · change w 3 = 0
    linarith only [hb,hp,hbp]
  · change w 4 = 0
    linarith only [ha,hb,hp,hq,hap,hbp]
  · change w 5 = 0
    linarith only [ha,hp,hap]

/-- For either phase, the coefficient of the first leg is the negative of the
first time weight, so divergence of its absolute value suffices. -/
theorem softMark_phase (cross : Bool) (r s : ℕ → ℝ)
    (hr : Tendsto (fun j => |r j|) atTop atTop) (f : ℕ → Shell 4 → ℂ)
    (hf : FastTreeMoving f) {M : Shell 4 → ℝ} (hM : Integrable M)
    (hb : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k) :
    Tendsto (fun j => ∫ k : Shell 4,
      cis (softMarkPhase cross (r j) (s j) ![k 0,k 1] (k 2) -
        softMarkPhase cross (r j) (s j) ![k 0,k 1] (k 3)) * f j k) atTop (𝓝 0) := by
  cases cross with
  | false =>
    let W (j : ℕ) : Fin 4 → ℝ := ![-r j,-r j,r j,r j]
    have hW : Tendsto (fun j => ‖W j‖) atTop atTop := tendsto_atTop_mono (fun j => by
      convert norm_le_pi_norm (W j) 0 using 1
      change |r j| = ‖-r j‖
      rw [norm_neg, Real.norm_eq_abs]) hr
    have hPhase (j : ℕ) (k : Shell 4) :
        (∑ i, W j i * ‖sumLeg i k‖) =
          softMarkPhase false (r j) (s j) ![k 0,k 1] (k 2) -
            softMarkPhase false (r j) (s j) ![k 0,k 1] (k 3) := by
      rw [Fin.sum_univ_four]
      change -r j * ‖k 2‖ + -r j * ‖k 0 + k 1 - k 2‖ +
        r j * ‖k 3‖ + r j * ‖k 0 + k 1 - k 3‖ =
          -r j * (‖k 2‖ + ‖k 0 + k 1 - k 2‖) -
            -r j * (‖k 3‖ + ‖k 0 + k 1 - k 3‖)
      ring
    simpa only [hPhase] using fastTree_phase sumLeg sumLeg_surjective sumLeg_witness
      W hW f hf.measurable hM hb hf.subseq
  | true =>
    let W (j : ℕ) : Fin 6 → ℝ := ![-r j,r j - s j,-s j,r j,s j - r j,s j]
    have hW : Tendsto (fun j => ‖W j‖) atTop atTop := tendsto_atTop_mono (fun j => by
      convert norm_le_pi_norm (W j) 0 using 1
      change |r j| = ‖-r j‖
      rw [norm_neg, Real.norm_eq_abs]) hr
    have hPhase (j : ℕ) (k : Shell 4) :
        (∑ i, W j i * ‖crossLeg i k‖) =
          softMarkPhase true (r j) (s j) ![k 0,k 1] (k 2) -
            softMarkPhase true (r j) (s j) ![k 0,k 1] (k 3) := by
      rw [Fin.sum_univ_six]
      change -r j * ‖k 2 + k 1‖ + (r j - s j) * ‖k 2‖ + -s j * ‖k 0 - k 2‖ +
        r j * ‖k 3 + k 1‖ + (s j - r j) * ‖k 3‖ + s j * ‖k 0 - k 3‖ =
          (-r j * (‖k 2 + k 1‖ - ‖k 2‖) - s j * (‖k 2‖ + ‖k 0 - k 2‖)) -
            (-r j * (‖k 3 + k 1‖ - ‖k 3‖) - s j * (‖k 3‖ + ‖k 0 - k 3‖))
      ring
    simpa only [hPhase] using fastTree_phase crossLeg crossLeg_surjective crossLeg_witness
      W hW f hf.measurable hM hb hf.subseq

end QG.Scalar.Scattering
