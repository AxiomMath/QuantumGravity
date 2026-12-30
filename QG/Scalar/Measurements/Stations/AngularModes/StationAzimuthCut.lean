import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthBasis

/-! The joint degree and real azimuthal projection on physical read coefficients. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations.StationAzimuthBasis

set_option autoImplicit false

variable {H : Harmonics} (B : StationAzimuthBasis H)

/-- Restrict the degree and retain both axial signs in the original coordinates. -/
def cut (S : Set ℝ) (q : Finset ℕ) (f : ModeIndex → ℝ) (m : ModeIndex) : ℝ :=
  if m.degree ∈ q then B.retain S f m else 0

theorem cut_odd (S : Set ℝ) (q : Finset ℕ) {f : ModeIndex → ℝ}
    (hf : ∀ m, m.type ≠ .odd → f m = 0) (m : ModeIndex)
    (h : m.type ≠ .odd ∨ m.degree ∉ q) : B.cut S q f m = 0 := by
  by_cases hm : m.degree ∈ q
  · have he : (fun j => f {m with component := j}) = 0 :=
      funext fun _ => hf _ (h.resolve_right (not_not.mpr hm))
    simp only [cut,ite_eq_left hm,retain,he,Matrix.mulVec_zero,Pi.zero_apply]
  · exact ite_eq_right hm

theorem cut_retain (S : Set ℝ) (q : Finset ℕ) (f : ModeIndex → ℝ) :
    B.retain S (B.cut S q f) = B.cut S q f := by
  funext m
  by_cases hm : m.degree ∈ q
  · have he : (fun j => B.cut S q f {m with component := j}) =
        fun j => B.retain S f {m with component := j} := funext fun _ => ite_eq_left hm
    rw [cut,ite_eq_left hm,retain,he]
    exact congrFun (B.retain_eq S f) m
  · have he : (fun j => B.cut S q f {m with component := j}) = 0 :=
      funext fun _ => ite_eq_right hm
    rw [retain,he,Matrix.mulVec_zero,cut,ite_eq_right hm]
    rfl

end QG.Scalar.Measurements.Stations.StationAzimuthBasis
