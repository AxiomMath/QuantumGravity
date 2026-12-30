import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted

/-! A projection on a full admitted level can be tested on the
low residual slices. The summands need not be orthogonal among
themselves on either side of the cutoff. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH Recognition Spectral
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted

set_option autoImplicit false
variable {c : Constants} {x : Realized c}

theorem projected_low {P : Op x.H} (hP : Body.project P) {G L : Set x.H.E}
    (range : ∀ u, P u = u ↔ u ∈ closure (Submodule.span ℂ G : Set x.H.E))
    (sub : L ⊆ G) {v : x.H.E}
    (split : ∀ u ∈ G, ∃ l ∈ L, ∃ z : x.H.E,
      u = l + z ∧ ⟪z, v⟫_ℂ = 0 ∧ ∀ w ∈ L, ⟪w, z⟫_ℂ = 0) :
    P v ∈ closure (Submodule.span ℂ L : Set x.H.E) := by
  let S := (Submodule.span ℂ L).topologicalClosure
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let y := S.starProjection v
  have hy : y ∈ closure (Submodule.span ℂ L : Set x.H.E) := S.starProjection_apply_mem v
  have hPy : P y = y := (range y).mpr (closure_mono (Submodule.span_mono sub) hy)
  have h : ⟪P (v-y), v-y⟫_ℂ = 0 := by
    apply closure_span_pairing_left ((range _).mp (DFunLike.congr_fun hP.2 (v-y)))
    intro u hu
    obtain ⟨l, hl, z, rfl, hz, ha⟩ := split u hu
    have hl' := (S.mem_orthogonal _).mp (S.sub_starProjection_mem_orthogonal v)
      l (subset_closure (Submodule.subset_span hl))
    have hyz : ⟪z, y⟫_ℂ = 0 := inner_eq_zero_symm.mp (closure_span_pairing_left hy ha)
    rw [inner_add_left, show ⟪l, v-y⟫_ℂ = 0 from hl', inner_sub_right, hz, hyz, sub_zero, add_zero]
  have hp : P (v-y) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪P.adjoint (P (v-y)), v-y⟫_ℂ := (P.adjoint_inner_left _ _).symm
      _ = 0 := by rw [hP.1.adjoint_eq, show P (P (v-y)) = P (v-y) from
        DFunLike.congr_fun hP.2 (v-y), h]
  rw [map_sub, hPy, sub_eq_zero] at hp
  rwa [hp]

theorem fixed_after_projection {G : Set x.H.E} {v : x.H.E}
    (hv : v ∈ closure (Submodule.span ℂ G : Set x.H.E)) {P T : Op x.H}
    (h : ∀ u ∈ G, P (T u) = T u) : P (T v) = T v := by
  let R := P * T - T
  have hG : Submodule.span ℂ G ≤ R.toLinearMap.ker :=
    Submodule.span_le.mpr fun u hu => sub_eq_zero.mpr (h u hu)
  exact sub_eq_zero.mp (show R v = 0 from closure_minimal hG R.isClosed_ker hv)

theorem high_orthogonal {H : Hilbert} {A : Spectrum H} {s t : ℝ}
    {u v : H.E} (hu : A.P (Ioi s) u = u) (hv : A.P (Iic t) v = v) (hst : t ≤ s) :
    ⟪u, v⟫_ℂ = 0 := by
  have h : Ioi s ∩ Iic t = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun e hx => (not_lt_of_ge
      ((show e ≤ t from hx.2).trans hst)) hx.1
  have h₀ : A.P ∅ = 0 :=
    ContinuousLinearMap.ext fun z => (lawZero A MeasurableSet.empty z).mp measure_empty
  have hz : A.P (Ioi s) v = 0 := by
    have he := A.inter (Ioi s) (Iic t) measurableSet_Ioi measurableSet_Iic
    rw [h, h₀] at he
    simpa only [mul_apply_eq_comp, hv, zero_apply] using (DFunLike.congr_fun he v).symm
  calc
    _ = ⟪(A.P (Ioi s)).adjoint u, v⟫_ℂ := by rw [(A.symm _ measurableSet_Ioi).adjoint_eq, hu]
    _ = 0 := by rw [adjoint_inner_left, hz, inner_zero_right]

end QG.Scalar.Integration.RegisteredEmission
