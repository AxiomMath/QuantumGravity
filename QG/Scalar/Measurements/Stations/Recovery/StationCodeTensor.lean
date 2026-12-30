import QG.Scalar.Measurements.Stations.Recovery.OuterCodeColumns

/-! Finite tensor products of register isometries in ket coordinates. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

private def tensorRegisterColumn {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq η] (V : Iso (Register ι) (Register κ)) (u : η → ι) : (Register (η → κ)).E :=
  WithLp.toLp 2 fun v => ∏ j, V (ket (u j)) (v j)

private theorem tensorRegisterColumn_orthonormal {ι κ η : Type}
    [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η] (V : Iso (Register ι) (Register κ)) :
    Orthonormal ℂ (tensorRegisterColumn (η := η) V) := by
  classical
  rw [orthonormal_iff_ite]
  intro u t
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  let m (j : η) (v : κ) : ℂ := V (ket (t j)) v * star (V (ket (u j)) v)
  have hGram (j : η) : (∑ v, m j v) = if u j = t j then 1 else 0 := by
    calc
      _ = ⟪V (ket (u j)), V (ket (t j))⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rfl
      _ = _ := by rw [V.inner_map_map, register_ket_inner, register_ket_apply]
  calc
    _ = ∑ v : η → κ, ∏ j, m j (v j) := by
      apply Finset.sum_congr rfl
      intro v _
      change (∏ j, V (ket (t j)) (v j)) * star (∏ j, V (ket (u j)) (v j)) = _
      rw [star_prod, ← Finset.prod_mul_distrib]
    _ = ∏ j, ∑ v, m j v := (Fintype.prod_sum m).symm
    _ = ∏ j, if u j = t j then (1:ℂ) else 0 := Finset.prod_congr rfl fun j _ => hGram j
    _ = _ := by
      by_cases h : u = t
      · simp [h]
      · have hPos : ∃ j, u j ≠ t j := by
          by_contra! hh
          exact h (funext hh)
        obtain ⟨j,hj⟩ := hPos
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), ite_eq_right h]

def tensorRegisterIso {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq η] (V : Iso (Register ι) (Register κ)) : Iso (Register (η → ι)) (Register (η → κ)) :=
  registerColumnIsometry (tensorRegisterColumn V) (tensorRegisterColumn_orthonormal V)

theorem tensorRegisterIso_ket_entry {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq η] (V : Iso (Register ι) (Register κ)) (u : η → ι) (v : η → κ) :
    tensorRegisterIso V (ket u) v = ∏ j, V (ket (u j)) (v j) := by
  have h := registerColumnIsometry_ket (tensorRegisterColumn V) (tensorRegisterColumn_orthonormal V) u
  exact congrArg (fun x : (Register (η → κ)).E => x v) h

theorem register_sum_kets {ι : Type} [Fintype ι] (v : (Register ι).E) :
    (∑ i, v i • ket i) = v := by
  simpa only [ket, EuclideanSpace.basisFun_inner] using (EuclideanSpace.basisFun ι ℂ).sum_repr' v

theorem register_isometry_entry_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (V : Iso (Register ι) (Register κ)) (v : (Register ι).E) (j : κ) :
    V v j = ∑ i, v i * V (ket i) j := by
  calc
    _ = ⟪ket j, V (∑ i, v i • ket i)⟫_ℂ := by rw [register_sum_kets, register_ket_inner]
    _ = _ := by
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => by rw [register_ket_inner]

end QG.Scalar.Measurements.Stations
