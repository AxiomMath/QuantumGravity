import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTensor

/-! Smooth radial multipliers preserve the odd Cartesian tensor constraints. -/

noncomputable section

open QG.ScalarModel
open scoped BigOperators ContDiff FourierTransform LineDeriv SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private fourierFactor fourierFactor_ne scaleFrequency from QG.Boson.Labels.Fourier

set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev Aperture := 𝓢(Space3, ℂ)
private abbrev Tensor := Axis → Axis → Aperture

private theorem fourier_injective : Function.Injective grazingComplexFourier := by
  intro f g h
  have heq : 𝓕 f = 𝓕 g := by
    ext1 k
    have hk := congrArg (fun u : Aperture => u (scaleFrequency.symm k)) h
    change (fourierFactor : ℂ) * (𝓕 f) (scaleFrequency (scaleFrequency.symm k)) =
      (fourierFactor : ℂ) * (𝓕 g) (scaleFrequency (scaleFrequency.symm k)) at hk
    rw [scaleFrequency.apply_symm_apply] at hk
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr fourierFactor_ne) hk
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg (𝓕⁻ ·) heq

private theorem fourier_zero {f : Aperture} (h : ∀ k, grazingComplexFourier f k = 0) : f = 0 := by
  apply fourier_injective
  rw [map_zero]
  exact SchwartzMap.ext h

private def rowDiv (H : Tensor) (i : Axis) : Aperture :=
  ∑ j : Axis, grazingSchwartzD j (H i j)

private def rowMomentum (H : Tensor) (i : Axis) : Aperture :=
  ∑ j : Axis, grazingSchwartzX j (H i j)

private def radial (H : Tensor) : Aperture :=
  ∑ i : Axis, grazingSchwartzX i (rowMomentum H i)

private theorem rowMomentum_apply (H : Tensor) (i : Axis) (x : Space3) :
    rowMomentum H i x = ∑ j : Axis, grazingCoordinate j x * H i j x := by
  simp only [rowMomentum, sum_apply, grazingSchwartzX_apply]

private theorem radial_apply (H : Tensor) (x : Space3) :
    radial H x = ∑ i : Axis, ∑ j : Axis, (x i : ℂ) * (x j : ℂ) * H i j x := by
  simp only [radial, sum_apply, grazingSchwartzX_apply, rowMomentum_apply,
    Finset.mul_sum, grazingCoordinate, mul_assoc]

private theorem fourier_rowDiv (H : Tensor) (i : Axis) :
    grazingComplexFourier (rowDiv H i) =
      Complex.I • rowMomentum (fun a b => grazingComplexFourier (H a b)) i := by
  simp only [rowDiv, rowMomentum, map_sum, grazingComplexFourier_D, Finset.smul_sum]

private theorem fourier_rowMomentum (H : Tensor) (i : Axis) :
    grazingComplexFourier (rowMomentum H i) =
      Complex.I • rowDiv (fun a b => grazingComplexFourier (H a b)) i := by
  simp only [rowMomentum, rowDiv, map_sum, grazingComplexFourier_X, Finset.smul_sum]

private theorem fourier_radial (H : Tensor) :
    grazingComplexFourier (radial H) =
      -(∑ i : Axis, grazingSchwartzD i (rowDiv (fun a b => grazingComplexFourier (H a b)) i)) := by
  simp only [radial, map_sum, grazingComplexFourier_X, fourier_rowMomentum,
    grazingSchwartzD, LineDeriv.lineDerivOp_smul, smul_smul, ← pow_two,
    Complex.I_sq, neg_one_smul, Finset.sum_neg_distrib]

/-- A radial multiplier commutes with the divergence of a momentum-transverse row. -/
private theorem multiplier_div (F G : Axis → Aperture) (m : Space3 → ℂ) (hm : ContDiff ℝ ∞ m)
    (hrad : ∀ k : Space3, ∃ a : ℂ, ∀ i, grazingD i m k = a * (k i : ℂ))
    (hMom : ∀ k, (∑ i : Axis, grazingCoordinate i k * F i k) = 0)
    (hF : ∀ i k, G i k = m k * F i k) (k : Space3) :
    (∑ i : Axis, grazingSchwartzD i (G i)) k = m k * (∑ i : Axis, grazingSchwartzD i (F i)) k := by
  obtain ⟨a, ha⟩ := hrad k
  simp only [sum_apply, grazingSchwartzD_apply]
  calc
    _ = ∑ i : Axis, (m k * grazingD i (F i) k + a*(grazingCoordinate i k * F i k)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : (G i : Space3 → ℂ) = fun z => m z * F i z := funext (hF i)
      rw [hi, grazingD_mul _ hm ((F i).smooth ⊤), ha i]
      unfold grazingCoordinate
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hMom, mul_zero, add_zero]

/-- Differentiating the column contraction and taking the trace shows that
the first divergence is again momentum-transverse. -/
private theorem rowDiv_momentum (F : Tensor)
    (hSym : ∀ i j, F i j = F j i) (hTrace : ∀ k, (∑ i : Axis, F i i k) = 0)
    (hMom : ∀ i k, (∑ j : Axis, grazingCoordinate j k * F i j k) = 0) (k : Space3) :
    (∑ i : Axis, grazingCoordinate i k * rowDiv F i k) = 0 := by
  have hTerm (j : Axis) : (∑ i : Axis, grazingCoordinate i k * grazingD j (F i j) k) = -F j j k := by
    have hCol : (fun z => ∑ i : Axis, grazingCoordinate i z * F i j z) = fun _ => 0 := by
      funext z
      simpa only [hSym] using hMom j z
    have h := congrFun (congrArg (grazingD j) hCol) k
    rw [grazingD_const, grazingD_sum _ _ _ (fun i _ =>
      (grazingCoordinate_smooth i).mul ((F i j).smooth ⊤))] at h
    simp_rw [grazingD_mul _ (grazingCoordinate_smooth _) ((F _ j).smooth ⊤), grazingD_coordinate,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact eq_neg_of_add_eq_zero_left h
  calc
    _ = ∑ j : Axis, ∑ i : Axis, grazingCoordinate i k * grazingD j (F i j) k := by
      simp only [rowDiv, sum_apply, grazingSchwartzD_apply, Finset.mul_sum]
      exact Finset.sum_comm
    _ = 0 := by simp only [hTerm, Finset.sum_neg_distrib, hTrace, neg_zero]

theorem pilotGrazingOddMultiplier (H G : Axis → Axis → 𝓢(Space3, ℂ))
    (hH : PilotGrazingOddTensor (fun i j => ⇑(H i j)))
    (m : Space3 → ℂ) (hm : ContDiff ℝ ∞ m)
    (hrad : ∀ k : Space3, ∃ a : ℂ, ∀ i, grazingD i m k = a * (k i : ℂ))
    (hF : ∀ i j k, grazingComplexFourier (G i j) k = m k * grazingComplexFourier (H i j) k) :
    PilotGrazingOddTensor (fun i j => ⇑(G i j)) := by
  let FH (i j : Axis) := grazingComplexFourier (H i j)
  let FG (i j : Axis) := grazingComplexFourier (G i j)
  have hFG (i j : Axis) (k : Space3) : FG i j k = m k * FH i j k := hF i j k
  have hSymH (i j : Axis) : H i j = H j i :=
    SchwartzMap.ext (congrFun (hH.symm i j))
  have hSymFH (i j : Axis) : FH i j = FH j i := congrArg grazingComplexFourier (hSymH i j)
  have hSymG (i j : Axis) : G i j = G j i := by
    apply fourier_injective
    ext1 k
    change FG i j k = FG j i k
    simp only [hFG, hSymFH i j]
  have hTraceH : (∑ i : Axis, H i i) = 0 := by
    ext1 x
    simpa only [sum_apply, zero_apply] using hH.trace x
  have hTraceFH (k : Space3) : (∑ i : Axis, FH i i k) = 0 := by
    have h := congrArg (fun f : Aperture => grazingComplexFourier f k) hTraceH
    simpa only [map_sum, sum_apply, map_zero, zero_apply] using h
  have hTraceG : (∑ i : Axis, G i i) = 0 := by
    apply fourier_zero
    intro k
    simp only [map_sum, sum_apply]
    change (∑ i : Axis, FG i i k) = 0
    simp only [hFG, ← Finset.mul_sum, hTraceFH, mul_zero]
  have hRowDivH (i : Axis) : rowDiv H i = 0 := by
    ext1 x
    simp only [rowDiv, sum_apply, grazingSchwartzD_apply, zero_apply]
    simp_rw [hSymH i]
    exact hH.div i x
  have hMomFH (i : Axis) (k : Space3) :
      (∑ j : Axis, grazingCoordinate j k * FH i j k) = 0 := by
    have h := fourier_rowDiv H i
    rw [hRowDivH, map_zero] at h
    have h0 : rowMomentum FH i = 0 := (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
    simpa only [rowMomentum_apply, zero_apply] using congrArg (fun f : Aperture => f k) h0
  have hMomFG (i : Axis) (k : Space3) :
      (∑ j : Axis, grazingCoordinate j k * FG i j k) = 0 := by
    simp only [hFG]
    simp_rw [mul_left_comm (grazingCoordinate _ k) (m k)]
    rw [← Finset.mul_sum, hMomFH, mul_zero]
  have hRowDivG (i : Axis) : rowDiv G i = 0 := by
    apply fourier_zero
    intro k
    rw [fourier_rowDiv, smul_apply, smul_eq_mul, rowMomentum_apply]
    exact (mul_eq_zero_of_right _ (hMomFG i k))
  have hDoubleFH : (∑ i : Axis, grazingSchwartzD i (rowDiv FH i)) = 0 := by
    have hRadialH : radial H = 0 := by
      ext1 x
      simpa only [radial_apply, zero_apply] using hH.radial x
    have hp := fourier_radial H
    rw [hRadialH, map_zero] at hp
    exact neg_eq_zero.mp hp.symm
  have hDoubleFG : (∑ i : Axis, grazingSchwartzD i (rowDiv FG i)) = 0 := by
    ext1 k
    rw [multiplier_div (rowDiv FH) (rowDiv FG) m hm hrad
      (rowDiv_momentum FH hSymFH hTraceFH hMomFH) ?_ k, hDoubleFH, zero_apply, mul_zero]
    intro i z
    exact multiplier_div (FH i) (FG i) m hm hrad (hMomFH i) (hFG i) z
  have hRadialG : radial G = 0 := by
    apply fourier_injective
    rw [fourier_radial G, show (∑ i : Axis, grazingSchwartzD i
      (rowDiv (fun a b => grazingComplexFourier (G a b)) i)) = 0 from hDoubleFG, neg_zero, map_zero]
  refine ⟨fun i j => (G i j).smooth ⊤, fun i j => congrArg _ (hSymG i j), ?_, ?_, ?_⟩
  · intro x
    simpa only [sum_apply, zero_apply] using congrArg (fun f : Aperture => f x) hTraceG
  · intro i x
    have h := congrArg (fun f : Aperture => f x) (hRowDivG i)
    simpa only [rowDiv, sum_apply, grazingSchwartzD_apply, zero_apply, hSymG i] using h
  · intro x
    simpa only [radial_apply, zero_apply] using congrArg (fun f : Aperture => f x) hRadialG

end QG.Scalar.Measurements.Stations
