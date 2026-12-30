import QG.Canonical.BlackHoles.Composite
import QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes

/-! The continuation's order-six stationary bound controls every derivative
used by the small stationary class. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel ScalarModel.BH Canonical Canonical.SmallBranch

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

/-- Each canonical small-class coordinate occurs in the order-six norm of
the continuation, with the last spatial derivative as its inner derivative. -/
theorem derivative_eLpNorm_le_constraintsNorm (a : Aux) (p : AuxCoordinate) :
    eLpNorm (derivative a p) 2 volume ≤ constraintsNorm 6 a := by
  let k : ℕ := p.2.1.val
  let d : Fin (k + 1) → Axis := p.2.2
  let f := (auxFields a)[p.1.val]?.getD (0 : Function3)
  have hlen : (auxFields a).length = 8 := by simp [auxFields]
  have hind : p.1.val < (auxFields a).length := by rw [hlen]; exact p.1.isLt
  have hf : f ∈ auxFields a := by
    change (auxFields a).getD p.1.val 0 ∈ _
    rw [List.getD_eq_getElem _ _ hind]
    exact List.getElem_mem hind
  have hd : List.ofFn d = (List.ofFn (Fin.init d)).concat (d (Fin.last k)) :=
    List.ofFn_succ' d
  have hder : derivative a p = spatialDerivative (partialD f (d (Fin.last k)))
      (List.ofFn (Fin.init d)) := by
    change spatialDerivative f (List.ofFn d) = _
    rw [hd, List.concat_eq_append]
    simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
  let term (n : ℕ) (b : Fin n → Axis) (i : Axis) : ℝ≥0∞ :=
    ((auxFields a).map (fun u => eLpNorm
      (spatialDerivative (partialD u i) (List.ofFn b)) 2 volume)).sum
  have hk : k ∈ Finset.range 7 := Finset.mem_range.mpr (by
    have h := p.2.1.isLt
    change k < 3 at h
    omega)
  rw [hder]
  calc
    _ ≤ term k (Fin.init d) (d (Fin.last k)) := by
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    _ ≤ ∑ i, term k (Fin.init d) i :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
    _ ≤ ∑ b : Fin k → Axis, ∑ i, term k b i :=
      Finset.single_le_sum (f := fun b : Fin k → Axis => ∑ i, term k b i)
        (fun _ _ => zero_le) (Finset.mem_univ (Fin.init d))
    _ ≤ constraintsNorm 6 a :=
      Finset.single_le_sum (f := fun n => ∑ b : Fin n → Axis, ∑ i, term n b i)
        (fun _ _ => zero_le) hk

/-- A finite zeroth auxiliary jet bound supplies the strong L² membership
for every point in the continuation's order-six stationary neighborhood. -/
theorem onBranch_memLp_derivative {y u : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hu : SmoothEnergy u) (hd : xNorm 6 (u - y) < d) (p : AuxCoordinate) :
    MemLp (derivative (solve u) p) 2 volume := by
  have hbranch := h.2 u hu hd
  have hnorm := (hbranch.2.2 (0 : Amp) x_zero (by simp) 0).2
  have hjet : jetAux (fun h : ℝ => solve (u + h • (0 : Amp))) 0 = solve u := by
    simp only [jetAux, iteratedDeriv_zero, smul_zero, add_zero]
  rw [hjet] at hnorm
  exact ((derivative_eLpNorm_le_constraintsNorm (solve u) p).trans hnorm).trans_lt
    ENNReal.ofReal_lt_top

end QG.Scalar.Geometry.Dirichlet
