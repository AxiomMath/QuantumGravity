import QG.Scalar.Measurements.Stations.Pulses.StationCentralFrame
import QG.Scalar.Measurements.Stations.Pulses.StationPortForm

noncomputable section

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags MeasureTheory
open scoped BigOperators Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open private stationCentralFrame_valid from QG.Scalar.Measurements.Stations.Pulses.StationCentralFrame
open private ampLp_finite_sum real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem stationMomentFrame_norm {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i))
    (hGram : ∀ i j, 2 * (pairAmp (f i) (f j)).re = if i = j then 1 else 0)
    (b : ι → ℝ) : 2 * normAmp (∑ i, b i • f i)^2 = ∑ i, (b i)^2 := by
  let w := ∑ i, b i • f i
  let C : Amp → Amp → ℝ := fun u v => 2 * (pairAmp u v).re
  have hC : StationCovariance C := stationVacuum_covariance
  have hw : Amplitude w :=
    (ampLp_finite_sum Finset.univ _ (fun i => QG.Scalar.Fields.line_valid (hf i) (b i))).1
  change 2 * normAmp w ^ 2 = _
  calc
    _ = C w w := by simp only [C, pair_norm_sq hw, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = ∑ i, b i * C w (f i) := hC.sum f b hw hf Filter.EventuallyEq.rfl
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hC.symm w (f i), hC.sum f b (hf i) hf Filter.EventuallyEq.rfl]
      simp only [C, hGram, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq, pow_two]

/-- A finite family has real coordinates on a canonical complex vacuum frame. -/
theorem stationMomentFrame {α : Type} [Fintype α] (g : α → Amp)
    (hg : ∀ j, Amplitude (g j)) :
    ∃ (n : ℕ) (f : AxisIndex (Fin n) → Amp) (a : Matrix (AxisIndex (Fin n)) α ℝ),
      Shift (fun i => f (i,false)) (fun i => f (i,true)) ∧
      (∀ i, f (i,true) = Complex.I • f (i,false)) ∧
      (∀ j, g j =ᵐ[volume] ∑ i, a i j • f i) ∧
      (∀ i j, 2 * (pairAmp (f i) (f j)).re = if i = j then 1 else 0) ∧
      ∀ b : AxisIndex (Fin n) → ℝ, 2 * normAmp (∑ i, b i • f i)^2 = ∑ i, (b i)^2 := by
  let S := Submodule.span ℂ (Set.range fun j => ampLp (g j))
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let n := Module.finrank ℂ S
  let b : OrthonormalBasis (Fin n) ℂ S := stdOrthonormalBasis ℂ S
  let e (i : Fin n) := frameRep (b i : RealFrameAmbient)
  have he (i : Fin n) : Amplitude (e i) := stationCentralFrame_valid g hg (b i).property
  have heLp (i : Fin n) : ampLp (e i) = (b i : RealFrameAmbient) :=
    frameRep_ext (frameRep_ampLp (he i))
  have heGram (i j : Fin n) : pairAmp (e i) (e j) = if i = j then 1 else 0 := by
    rw [← ampLp_inner (he i) (he j), heLp i, heLp j]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  let t : ℝ := (Real.sqrt 2)⁻¹
  have ht : t*t = 1/2 := by
    rw [← pow_two]
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have htℂ : (t:ℂ)*(t:ℂ) = ((1/2:ℝ):ℂ) := by exact_mod_cast ht
  let q (i : Fin n) := (t:ℂ) • e i
  have hq (i : Fin n) : Amplitude (q i) := amplitude_smul _ (he i)
  have hqGram (i j : Fin n) :
      pairAmp (q i) (q j) = if i = j then ((1/2:ℝ):ℂ) else 0 := by
    simp only [q, pair_smul_left, pair_smul_right, Complex.conj_ofReal, heGram]
    by_cases hij : i = j
    · simpa only [ite_eq_left hij, mul_one] using htℂ
    · simp [hij]
  let f (i : AxisIndex (Fin n)) : Amp := if i.2 then Complex.I • q i.1 else q i.1
  have hf (i : AxisIndex (Fin n)) : Amplitude (f i) := by
    rcases i with ⟨i, s⟩
    cases s
    · exact hq i
    · exact amplitude_smul _ (hq i)
  have hShift : Shift (fun i => f (i,false)) (fun i => f (i,true)) := by
    refine ⟨fun i => ⟨hf (i,false), hf (i,true)⟩, fun i j => ?_⟩
    change (pairAmp (q i) (q j)).im = 0 ∧
      (pairAmp (Complex.I • q i) (Complex.I • q j)).im = 0 ∧
      2 * (pairAmp (q i) (Complex.I • q j)).im = _
    rw [pair_smul_left Complex.I (q i) (Complex.I • q j),
      pair_smul_right Complex.I (q i) (q j), hqGram]
    by_cases hij : i = j <;> norm_num [hij, Complex.mul_im, Complex.mul_re]
  have hGram (i j : AxisIndex (Fin n)) :
      2 * (pairAmp (f i) (f j)).re = if i = j then 1 else 0 := by
    rcases i with ⟨i, s⟩
    rcases j with ⟨j, r⟩
    cases s <;> cases r <;> by_cases hij : i = j <;>
      norm_num [f, hij, pair_smul_left, pair_smul_right, hqGram, Complex.mul_re]
  let u (j : α) : S := ⟨ampLp (g j), Submodule.subset_span ⟨j,rfl⟩⟩
  let z (j : α) (i : Fin n) : ℂ := (↑(Real.sqrt 2):ℂ) * ⟪b i, u j⟫_ℂ
  let a : Matrix (AxisIndex (Fin n)) α ℝ :=
    fun i j => if i.2 then (z j i.1).im else (z j i.1).re
  have hScale : (↑(Real.sqrt 2):ℂ) * (t:ℂ) = 1 := by
    exact_mod_cast (mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))) :
      Real.sqrt 2 * t = 1)
  refine ⟨n, f, a, hShift, fun _ => rfl, ?_, hGram, stationMomentFrame_norm f hf hGram⟩
  intro j
  have hAxisSum : (∑ i, a i j • f i) = ∑ i, z j i • q i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    change (z j i).im • (Complex.I • q i) + (z j i).re • q i = z j i • q i
    rw [real_smul_amp, real_smul_amp, smul_smul, add_comm, ← add_smul, Complex.re_add_im]
  have hBasis : (∑ i : Fin n, ⟪b i, u j⟫_ℂ • (b i : RealFrameAmbient)) = ampLp (g j) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg S.subtype (b.sum_repr' (u j))
  have hSum := ampLp_finite_sum Finset.univ (fun i => z j i • q i)
    (fun i => amplitude_smul (z j i) (hq i))
  have hLp : ampLp (∑ i, z j i • q i) = ampLp (g j) := by
    refine hSum.2.trans ((Finset.sum_congr rfl fun i _ => ?_).trans hBasis)
    have hFactor : z j i * (t:ℂ) = ⟪b i, u j⟫_ℂ := calc
      _ = ((↑(Real.sqrt 2):ℂ) * (t:ℂ)) * ⟪b i, u j⟫_ℂ := by dsimp only [z]; ring
      _ = _ := by rw [hScale, one_mul]
    simp only [q, ampLp_smul, he, heLp, smul_smul, hFactor]
  rw [hAxisSum]
  exact (frameRep_ampLp (hg j)).symm.trans (hLp ▸ frameRep_ampLp hSum.1)

end QG.Scalar.Measurements.Stations
