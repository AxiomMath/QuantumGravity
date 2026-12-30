import QG.Scalar.BlackHoles.Barriers.RadialWaves.LeftWave
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Uniqueness
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Match

/-! Each checked real Frobenius step agrees, in both components, with
the same Jost solution. The first step starts at the infinite left end. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set

def atScaled (k z : ℝ) := tortoise (2 + z / k)

def factoredData (χ : Wave) (k z : ℝ) (v w : ℂ) : Prop :=
  let x := atScaled k z
  χ x = cis (k * x) * v ∧
    deriv χ x = cis (k * x) * (Complex.I * k * v + (k : ℂ) * (1 - 2 / (radius x : ℂ)) * w)

variable {k z h a c : ℝ} {N : ℕ} {d : ℕ → ℂ} {s : Species} {l : ℕ}

theorem scaled_atScaled (hk : 0 < k) (hz : 0 < z) :
    k * (radius (atScaled k z) - 2) = z := by
  rw [atScaled, radius_tortoise (lt_add_of_pos_right _ (div_pos hz hk)),
    add_sub_cancel_left, mul_div_cancel₀ _ hk.ne']

theorem atScaled_mono (hk : 0 < k) : StrictMonoOn (atScaled k) (Ioi 0) := by
  intro z hz t ht hzt
  exact strictMonoOn_tortoise (lt_add_of_pos_right _ (div_pos hz hk))
    (lt_add_of_pos_right _ (div_pos ht hk)) (by gcongr)

private theorem series_germ (hk : 0 < k) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hh : 0 < h) (hN : 3 ≤ N) (hr : (frobeniusCoefficients k z a c).recurrence d)
    (hcheck : FrobeniusCheck k z a c h N)
    {x : ℝ} (hx : |k * (radius x - 2) - z| ≤ h) :
    radialGerm (radialPotential a (2*c)) k (leftWave k z d) x := by
  have hs := frobenius_tailStep_of_check hk hz ha hh hN hr hcheck
  have he : ‖leftCoord k z x‖ < 4*h/3 := by rw [leftCoord_norm]; linarith
  exact ⟨(leftWave_deriv hh hs he).differentiableAt,
    leftWave_second_deriv hk hz ha hh hN hr hcheck he⟩

private theorem end_data (hk : 0 < k) (hz : 0 ≤ z) (hh : 0 < h)
    (hs : FrobeniusTailStep d (4*h/3) N) {χ : Wave}
    (he : sameData χ (leftWave k z d) (atScaled k (z+h))) :
    factoredData χ k (z+h) (frobeniusSeries d h) (deriv (frobeniusSeries d) h) := by
  have hcoord : leftCoord k z (atScaled k (z+h)) = (h : ℂ) := by
    rw [leftCoord, scaled_atScaled hk (by positivity), add_sub_cancel_left]
  have hd := leftWave_deriv hh hs (x := atScaled k (z+h)) (center := z) (by
    rw [hcoord, Complex.norm_real, Real.norm_of_nonneg hh.le]; linarith)
  unfold factoredData
  dsimp only
  rw [he.1, he.2, hd.deriv, leftWave, hcoord]
  exact ⟨rfl, rfl⟩

private theorem radialGerm_jost (hs : s ≠ .polar) (j : Jost s l k) (x : ℝ) :
    radialGerm (radialPotential (centrifugal l) (2 * (radialCorrection s / 2))) k j.χ x := by
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [show radialPotential (centrifugal l) (radialCorrection s) =
    (fun u => radialV s l (radius u)) from funext (radialPotential_eq hs l)]
  exact jost_germ j x

theorem propagate_origin (hs : s ≠ .polar) (j : Jost s l k) (hk : 0 < k)
    (hh : 0 < h) (hN : 3 ≤ N)
    (hcheck : FrobeniusCheck k 0 (centrifugal l) (radialCorrection s/2) h N) :
    let d := (frobeniusCoefficients k 0 (centrifugal l) (radialCorrection s/2)).originCoefficients
    factoredData j.χ k h (frobeniusSeries d h) (deriv (frobeniusSeries d) h) := by
  let d := (frobeniusCoefficients k 0 (centrifugal l) (radialCorrection s/2)).originCoefficients
  have ha : 0 ≤ centrifugal l := by unfold centrifugal; positivity
  obtain ⟨hr, h₀⟩ := frobenius_origin_coefficients (a := centrifugal l) (c := radialCorrection s/2) hk
  have hstep := frobenius_tailStep_of_check hk le_rfl ha hh hN hr hcheck
  have hl (x : ℝ) (hx : x ∈ Iic (atScaled k h)) :
      radialGerm (radialPotential (centrifugal l) (2*(radialCorrection s/2))) k (leftWave k 0 d) x := by
    refine series_germ hk le_rfl ha hh hN hr hcheck ?_
    rw [sub_zero, abs_of_pos (mul_pos hk (sub_pos.mpr (radius_gt x)))]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (strictMono_radius.monotone hx) 2)
      hk.le).trans_eq (scaled_atScaled hk hh)
  have he := incoming_data (fun x _ => radialGerm_jost hs j x) hl (fun t _ => jost_ne hk j t)
    j.inWave (leftWave_asymptote hh hstep h₀)
  simpa only [zero_add] using end_data hk le_rfl hh hstep (by simpa only [zero_add] using he :
    sameData j.χ (leftWave k 0 d) (atScaled k (0+h)))

theorem propagate_interior (hs : s ≠ .polar) (j : Jost s l k) (hk : 0 < k)
    (hz : 0 < z) (hh : 0 < h) (hN : 3 ≤ N) {v w : ℂ} (hd : factoredData j.χ k z v w)
    (hcheck : FrobeniusCheck k z (centrifugal l) (radialCorrection s/2) h N) :
    let d := (frobeniusCoefficients k z (centrifugal l) (radialCorrection s/2)).interiorCoefficients v w
    factoredData j.χ k (z+h) (frobeniusSeries d h) (deriv (frobeniusSeries d) h) := by
  let d := (frobeniusCoefficients k z (centrifugal l) (radialCorrection s/2)).interiorCoefficients v w
  have ha : 0 ≤ centrifugal l := by unfold centrifugal; positivity
  obtain ⟨hr, h₀, h₁⟩ := frobenius_interior_coefficients (a := centrifugal l)
    (c := radialCorrection s/2) hk hz v w
  have hstep := frobenius_tailStep_of_check hk hz.le ha hh hN hr hcheck
  have he : leftCoord k z (atScaled k z) = 0 := by
    rw [leftCoord, scaled_atScaled hk hz, sub_self, Complex.ofReal_zero]
  have hd' : sameData j.χ (leftWave k z d) (atScaled k z) := by
    obtain ⟨hf, hg⟩ := frobenius_series_initial hh hstep
    have hder := leftWave_deriv (k := k) hh hstep (center := z) (x := atScaled k z) (by
      rw [he, norm_zero]; positivity)
    unfold sameData
    unfold d
    rw [hder.deriv, leftWave, he, hf, hg, h₀, h₁]
    exact hd
  have hz' := add_pos hz hh
  have hle : atScaled k z ≤ atScaled k (z+h) :=
    (atScaled_mono hk hz hz' (lt_add_of_pos_right _ hh)).le
  refine end_data hk hz.le hh hstep (propagate_data hle
    (fun x _ => radialGerm_jost hs j x) ?_ (fun t _ => jost_ne hk j t) hd')
  intro x hx
  refine series_germ hk hz.le ha hh hN hr hcheck ?_
  have h₁' := mul_le_mul_of_nonneg_left (sub_le_sub_right (strictMono_radius.monotone hx.1) 2) hk.le
  have h₂' := mul_le_mul_of_nonneg_left (sub_le_sub_right (strictMono_radius.monotone hx.2) 2) hk.le
  rw [scaled_atScaled hk hz] at h₁'
  rw [scaled_atScaled hk hz'] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end QG.Scalar.Barriers
