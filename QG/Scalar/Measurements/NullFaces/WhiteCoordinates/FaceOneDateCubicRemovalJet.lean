import QG.Scalar.Laboratory.Resets.PhaseDifferential

/-! Iterated removal through the literal finite centered cubic on the Schwartz core. -/

noncomputable section

open QG.ScalarModel QG.Oscillator QG.Boson QG.Approximation
open scoped ContDiff LineDeriv

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 800000

open private stdRead stdRead_apply from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private schwartzLower dir Q_apply from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private phaseAt from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private scale_one_sqrt_two from QG.Scalar.Laboratory.Resets.PhaseDifferential

variable {n : ℕ}

private def wickQuadSlice (B : CoordinateCubic n) (i : Fin n) (x : Coord n) : ℂ :=
  (wickQuad (B i) (stdRead n x) : ℝ)

private def linearSlice (B : CoordinateCubic n) (i j : Fin n) (x : Coord n) : ℂ :=
  (∑ k, B i j k * stdRead n x k : ℝ)

private theorem stdRead_dir_entry (i j : Fin n) :
    stdRead n (dir i) j = if j = i then Real.sqrt 2 else 0 := by
  simp [stdRead_apply, dir, EuclideanSpace.single, mul_ite]

private theorem stdRead_line (i j : Fin n) (x : Coord n) :
    HasDerivAt (fun s : ℝ => stdRead n (x + s • dir i) j)
      (if j = i then Real.sqrt 2 else 0) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (stdRead n (dir i) j)).const_add (stdRead n x j)
  simpa only [one_mul, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    stdRead_dir_entry] using h

private theorem wickQuadSlice_dir (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (i j : Fin n) (x : Coord n) :
    HasDerivAt (fun s : ℝ => wickQuadSlice B i (x + s • dir j))
      ((2 : ℂ) * (Real.sqrt 2 : ℂ) * linearSlice B i j x) 0 := by
  have hterm (a d : Fin n) :
      HasDerivAt (fun s : ℝ => B i a d *
        (stdRead n (x + s • dir j) a * stdRead n (x + s • dir j) d -
          (if a = d then 1 else 0)))
        (B i a d * ((if a = j then Real.sqrt 2 else 0) * stdRead n x d +
          stdRead n x a * (if d = j then Real.sqrt 2 else 0))) 0 := by
    simpa only [zero_smul, add_zero] using
      (((stdRead_line j a x).fun_mul (stdRead_line j d x)).sub_const
        (if a = d then 1 else 0)).const_mul (B i a d)
  let e := stdRead n x
  have hMass :
      (∑ a, ∑ d, B i a d * ((if a = j then Real.sqrt 2 else 0) * e d +
        e a * (if d = j then Real.sqrt 2 else 0))) =
      (2 : ℝ) * Real.sqrt 2 * ∑ k, B i j k * e k := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a d => B i a d * ((if a = j then Real.sqrt 2 else 0) * e d))]
    simp only [ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp_rw [hB.2 i _ j]
    simp only [two_mul, add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold wickQuadSlice wickQuad linearSlice
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum (u := Finset.univ) fun d _ => hterm a d).ofReal_comp
  rw [show (∑ a, ∑ d, B i a d *
      ((if a = j then Real.sqrt 2 else 0) * stdRead n x d +
        stdRead n x a * (if d = j then Real.sqrt 2 else 0))) =
      2 * Real.sqrt 2 * ∑ k, B i j k * stdRead n x k from hMass] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private theorem linearSlice_dir (B : CoordinateCubic n) (i j k : Fin n) (x : Coord n) :
    HasDerivAt (fun s : ℝ => linearSlice B i j (x + s • dir k))
      ((Real.sqrt 2 : ℂ) * (B i j k : ℂ)) 0 := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (stdRead_line k a x).const_mul (B i j a)).ofReal_comp
  simpa only [linearSlice, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.ofReal_mul, mul_comm] using h

/-- A normalized derivative of the centered Wick slice is exactly the
linear slice, with its factor of two. The next derivative is the
constant tensor coefficient. -/
theorem coordinateCubicRemoval_jet (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (i j k : Fin n) (x : Coord n) :
    (Oscillator.scale 1 : ℂ) * lineDeriv ℝ (wickQuadSlice B i) x (dir j) =
        2 * linearSlice B i j x ∧
    (Oscillator.scale 1 : ℂ) * lineDeriv ℝ (linearSlice B i j) x (dir k) =
        (B i j k : ℂ) ∧
    lineDeriv ℝ (fun _ : Coord n => (B i j k : ℂ)) x (dir k) = 0 := by
  have hScale : (Oscillator.scale 1 : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    exact_mod_cast scale_one_sqrt_two
  have hQuad : HasLineDerivAt ℝ (wickQuadSlice B i)
      (2 * (Real.sqrt 2 : ℂ) * linearSlice B i j x) x (dir j) :=
    wickQuadSlice_dir B hB i j x
  have hLin : HasLineDerivAt ℝ (linearSlice B i j)
      ((Real.sqrt 2 : ℂ) * (B i j k : ℂ)) x (dir k) :=
    linearSlice_dir B i j k x
  refine ⟨?_, ?_, ?_⟩
  · rw [hQuad.lineDeriv]
    linear_combination (2 * linearSlice B i j x) * hScale
  · rw [hLin.lineDeriv, ← mul_assoc, hScale, one_mul]
  · apply HasLineDerivAt.lineDeriv
    exact hasDerivAt_const 0 _

/-- The exact shifted annihilation expression on the same Schwartz core. -/
def coordinateCubicShiftedLower (B : CoordinateCubic n) (t : ℝ)
    (i : Fin n) (f : SchwartzMap (Coord n) ℂ) : SchwartzMap (Coord n) ℂ :=
  coordinateLowerSchwartz i f +
    SchwartzMap.smulLeftCLM ℂ (fun x => (3 * Complex.I * (t : ℂ)) * wickQuadSlice B i x) f

private theorem wickQuadSlice_temperate (B : CoordinateCubic n) (i : Fin n) :
    (wickQuadSlice B i).HasTemperateGrowth := by
  have h (j : Fin n) : (fun x => ((stdRead n x j : ℝ) : ℂ)).HasTemperateGrowth :=
    ((Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp (stdRead n)))).hasTemperateGrowth
  unfold wickQuadSlice wickQuad
  push_cast
  apply Function.HasTemperateGrowth.sum
  intro j _
  apply Function.HasTemperateGrowth.sum
  intro k _
  exact (Function.HasTemperateGrowth.const ((B i j k : ℝ) : ℂ)).mul
    (((h j).mul (h k)).sub (Function.HasTemperateGrowth.const _))

private theorem coordinateCubicShiftedLower_apply (B : CoordinateCubic n) (t : ℝ)
    (i : Fin n) (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    coordinateCubicShiftedLower B t i f x =
      coordinateLowerSchwartz i f x + ((3 * Complex.I * (t : ℂ)) * wickQuadSlice B i x) * f x := by
  unfold coordinateCubicShiftedLower
  have hTemp : (fun x => (3 * Complex.I * (t : ℂ)) * wickQuadSlice B i x).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (wickQuadSlice_temperate B i)
  rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply hTemp]
  rfl

private theorem coordinateCubicShiftedLower_intertwine (B : CoordinateCubic n)
    (hB : CubicSymmetric B) (t : ℝ) (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    coordinateLowerSchwartz i (cubicPhaseSchwartz B t f) =
      cubicPhaseSchwartz B t (coordinateCubicShiftedLower B t i f) := by
  ext x
  have h := cubicLowerDifference_apply B hB t i f x
  rw [cubicLowerDifference, sub_apply, cubicPhaseSchwartz_apply] at h
  rw [cubicPhaseSchwartz_apply, coordinateCubicShiftedLower_apply]
  dsimp only [wickQuadSlice]
  calc
    _ = phaseAt B t x * coordinateLowerSchwartz i f x +
        ((3 * Complex.I * (t : ℂ)) * phaseAt B t x *
          (wickQuad (B i) (stdRead n x) : ℂ) * f x) := by
      rw [← h]
      abel
    _ = _ := by ring

/-- For every finite ordered word of ordinary removals, conjugation by
the original centered phase replaces each letter by the shifted letter,
in the original order and on every Schwartz input. -/
theorem coordinateCubicPhase_iterateLower (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (t : ℝ) (word : List (Fin n)) (f : SchwartzMap (Coord n) ℂ) :
    word.foldr coordinateLowerSchwartz (cubicPhaseSchwartz B t f) =
      cubicPhaseSchwartz B t (word.foldr (coordinateCubicShiftedLower B t) f) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldr_cons, ih, coordinateCubicShiftedLower_intertwine B hB t]

end QG.Scalar.Laboratory
