import QG.Canonical.FactorBounds
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Integration.Experiments.RegisteredSquareCap

/-! Graph bounds and square-cap fixed points for both Newton placements. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private BothDirections BothDirections.trans BothDirections.symm from QG.Canonical.FactorBounds

set_option autoImplicit false

/-- The Newton placement and its inverse inherit the energy graph bounds
of the factors and fix the physical square cap in both directions. -/
theorem newton_placement_caps {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) (h : Canonical.FactorBounds f) {J₀ : ℝ} (hJ : 0 < J₀)
    (hLow : NewtonLowSquare f S J₀) :
    ∀ U ∈ [newtonPlacement f, (newtonPlacement f).symm],
      GraphControl x.F.energy U ∧ ∀ v, QG.Scalar.Integration.SquareCap x (Real.sqrt (J₀/2)) v → U v = v := by
  have hEmission : BothDirections x.F.energy f.emission := h _ (by simp)
  have hOccupied : BothDirections x.F.energy f.occupied := h _ (by simp)
  have hClock : BothDirections x.F.energy f.clockRotation := h _ (by simp)
  have hBinding : BothDirections x.F.energy f.binding := h _ (by simp)
  have hPlacement : BothDirections x.F.energy f.placement := h _ (by simp)
  have hGraph : BothDirections x.F.energy (newtonPlacement f) :=
    BothDirections.trans (BothDirections.trans (BothDirections.trans
      (BothDirections.trans hEmission hOccupied) (BothDirections.symm hClock)) hBinding) hPlacement
  have hFix (v : x.H.E) (hv : QG.Scalar.Integration.SquareCap x (Real.sqrt (J₀/2)) v) : newtonPlacement f v = v := by
    let t := (J₀/2)/c.length^2
    have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
    have hProj : (responseSquareObservable.spectral S).P (Iio t) v = v := by
      apply S.ext
      intro n
      have hCap := hv n
      rw [hF] at hCap
      filter_upwards [hCap, responseSquareObservable.spectral_event S _ (measurableSet_Iio (a := t)) n v]
        with k hCap hSpec
      rw [hSpec]
      by_cases hk : responseSquareObservable.value n k ∈ Iio t
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk]
        funext σ
        change 0 = S.wave n v k σ
        symm
        by_contra hn
        have hlt := hCap σ hn
        simp only [ScalarModel.BH.frequency, mul_pow, ← Finset.mul_sum,
          Real.sq_sqrt (half_pos hJ).le] at hlt
        exact hk ((lt_div_iff₀ (sq_pos_of_pos hLen)).mpr ((mul_comm _ _).trans_lt hlt))
    have h := hLow v
    change newtonPlacement f ((responseSquareObservable.spectral S).P (Iio t) v) =
      (responseSquareObservable.spectral S).P (Iio t) v at h
    rwa [hProj] at h
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl
  · exact ⟨hGraph.1, hFix⟩
  · exact ⟨hGraph.2, fun v hv => (newtonPlacement f).symm_apply_eq.mpr (hFix v hv).symm⟩

end QG.Scalar.Fields
