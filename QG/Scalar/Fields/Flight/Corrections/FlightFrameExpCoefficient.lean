import QG.Scalar.Fields.Flight.Corrections.FlightFrameScalarLog
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAtInfinity

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f : E → Function3}

local notation "S" => ScalarCompletion 2
local notation "V" => ℝ × S
local notation "Op" => V →L[ℝ] V

open private flight_frame_exp_functional from QG.Scalar.Fields.Flight.Corrections.FlightFrameScalarLog in
theorem FlightFrameCoefficient.exp (hf : FlightFrameCoefficient I f) :
    FlightFrameAtInfinity I (fun t x => Real.exp (f t x)) 1 := by
  let fst := ContinuousLinearMap.fst ℝ ℝ S
  let snd := ContinuousLinearMap.snd ℝ ℝ S
  let put := ContinuousLinearMap.inr ℝ ℝ S
  let M : S →L[ℝ] S →L[ℝ] S := scalarMul
  let compose := ContinuousLinearMap.compL ℝ V S S
  let post : (S →L[ℝ] S) →L[ℝ] (V →L[ℝ] S) :=
    ContinuousLinearMap.flipₗᵢ ℝ (S →L[ℝ] S) (V →L[ℝ] S) (V →L[ℝ] S) compose snd
  let B : S →L[ℝ] V →L[ℝ] S :=
    ContinuousLinearMap.smulRightL ℝ V S fst + post.comp M
  let A : S →L[ℝ] Op := ((ContinuousLinearMap.compL ℝ V S V) put).comp B
  have hA (u : S) (z : V) : A u z = (0, z.1 • u + scalarMul u z.2) := rfl
  let e : V := (1, 0)
  let ev : Op →L[ℝ] S := snd.comp (ContinuousLinearMap.apply ℝ V e)
  let : IsTopologicalRing Op :=
    @NonUnitalSeminormedRing.toIsTopologicalRing Op
      ContinuousLinearMap.toSeminormedRing.toNonUnitalSeminormedRing
  let expOp : Op → Op := NormedSpace.exp
  let expScalar (u : S) := ev (expOp (A u))
  have hExpOp : ContDiff ℝ ∞ expOp := contDiff_iff_contDiffAt.mpr fun B =>
    (NormedSpace.exp_analytic (𝕂 := ℝ) B).contDiffAt
  have hExpScalar : ContDiff ℝ ∞ expScalar :=
    ev.contDiff.comp (hExpOp.comp A.contDiff)
  have hFirst (u : S) : (NormedSpace.exp (A u) e).1 = 1 := by
    have h := flight_frame_exp_functional (A u) fst 0 (fun z => by rw [hA]; simp [fst]) e
    rw [Real.exp_zero, one_mul] at h
    exact h
  let L (x : Space3) : V →L[ℝ] ℝ := fst + (scalarValue x).comp snd
  have hL (x : Space3) (z : V) : L x z = z.1 + scalarValue x z.2 := rfl
  have hEigen (u : S) (x : Space3) (z : V) : L x (A u z) = scalarValue x u * L x z := by
    rw [hA, hL, hL]
    change 0 + scalarValue x (z.1 • u + scalarMul u z.2) = _
    rw [zero_add, map_add, map_smul]
    change z.1 * scalarValue x u + scalarValue x (scalarMul u z.2) = _
    rw [show scalarValue x (scalarMul u z.2) = scalarValue x u * scalarValue x z.2
      from scalarMul_apply u z.2 x]
    ring
  have hEValue (u : S) (x : Space3) : 1 + scalarValue x (expScalar u) = Real.exp (scalarValue x u) := by
    have h := flight_frame_exp_functional (A u) (L x) (scalarValue x u) (hEigen u x) e
    rw [hL, hL, hFirst] at h
    change 1 + scalarValue x (expScalar u) = _ * (1 + scalarValue x 0) at h
    rwa [map_zero, add_zero, mul_one] at h
  obtain ⟨u, hu, hValue⟩ := hf
  refine ⟨expScalar ∘ u, hExpScalar.comp_contDiffOn hu, ?_⟩
  intro t ht x r
  change scalarValue r (expScalar (u (t,x))) = Real.exp (f t (r+x)) - 1
  rw [← hValue t ht x r, eq_sub_iff_add_eq, add_comm]
  exact hEValue _ _

theorem FlightFrameCoefficient.mul_parameter (hf : FlightFrameCoefficient I f) :
    FlightFrameCoefficient (I ×ˢ (univ : Set ℝ)) (fun t x => t.2 * f t.1 x) := by
  obtain ⟨u, hu, hValue⟩ := hf
  let base : (E × ℝ) × Space3 → E × Space3 := fun z => (z.1.1, z.2)
  have hBase : ContDiff ℝ ∞ base := contDiff_fst.fst.prodMk contDiff_snd
  have hParameter : ContDiff ℝ ∞ (fun z : (E × ℝ) × Space3 => z.1.2) := contDiff_fst.snd
  have hLift : ContDiffOn ℝ ∞ (u ∘ base) ((I ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set Space3)) :=
    hu.comp hBase.contDiffOn fun z hz => ⟨hz.1.1, mem_univ z.2⟩
  refine ⟨fun z => z.1.2 • u (base z), hParameter.contDiffOn.smul hLift, ?_⟩
  intro t ht x r
  change scalarValue r (t.2 • u (t.1, x)) = t.2 * f t.1 (r + x)
  simp only [map_smul, hValue t.1 ht.1 x r, smul_eq_mul]

end QG.Scalar.Fields
