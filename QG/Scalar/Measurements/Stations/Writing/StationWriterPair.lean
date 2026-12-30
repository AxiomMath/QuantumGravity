import QG.Scalar.Measurements.Area.PairedDensity

/-! Specialize simultaneous approximation of square-summable columns to
one vector for the operator and one vector for its adjoint. -/

noncomputable section

open Set QG.ScalarModel QG.Recognition QG.Scalar.Measurements.Area

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A generated operator and its adjoint can be approximated on the
specified vectors by one element of the original star subalgebra. -/
theorem stationWriterPair_mem {H : Hilbert} (S : StarSubalgebra ℂ (Op H))
    (T : Op H) (hT : T ∈ generated (S : Set (Op H))) (x y : H.E) :
    (T x, T.adjoint y) ∈ closure ((fun A : Op H => (A x, A.adjoint y)) '' (S : Set (Op H))) := by
  let v := idleAxis H (0 : ℕ) x
  let u := idleAxis H (0 : ℕ) y
  let read := (idleAxis H (0 : ℕ)).adjoint
  let f (p : DensityPair H) : H.E × H.E := (read p.ofLp.1, read p.ofLp.2)
  have hf : Continuous f :=
    (read.continuous.comp (WithLp.continuous_fst 2 (Idle H ℕ) (Idle H ℕ))).prodMk
      (read.continuous.comp (WithLp.continuous_snd 2 (Idle H ℕ) (Idle H ℕ)))
  have hRead (A : Op H) : f (pairedColumns v u A) = (A x, A.adjoint y) := by
    change (read (amplify ℕ A v), read (amplify ℕ A.adjoint u)) = _
    simp only [read, idleAxisAdjoint, amplifyApply]
    simp only [v, u, idleAxis, lp.singleContinuousLinearMap_apply, lp.single_apply,
      Pi.single_eq_same]
  have hImage : f '' (pairedColumns v u '' (S : Set (Op H))) =
      (fun A : Op H => (A x, A.adjoint y)) '' (S : Set (Op H)) := by
    rw [Set.image_image]
    congr 1
    funext A
    exact hRead A
  rw [← hImage, ← hRead]
  exact (image_closure_subset_closure_image hf)
    ⟨_, pairedColumns_closure S v u T hT, rfl⟩

end QG.Scalar.Measurements.Stations
