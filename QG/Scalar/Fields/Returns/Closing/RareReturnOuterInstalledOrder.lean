import QG.Scalar.Fields.Returns.Closing.RareReturnOuterWindowStone

/-! Low-energy fixed vectors for the diagonal slab group, its disjoint
boundary corrections and the two occupied carrier factors. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition QG.Spectral
open private reached_prefix_level_zero reached_prefix_wave_floor
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem outer_boundary_projection_zero (E : Spectrum H) {J : Set ℝ}
    (hJ : MeasurableSet J) {d l : ℝ} (h : d < l) (hFloor : J ⊆ Ici l) {v : H.E}
    (hv : E.P (Iic d) v = v) : E.P J v = 0 := by
  have hEmpty : J ∩ Iic d = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun _ he => h.not_ge ((hFloor he.1).trans he.2))
  calc
    E.P J v = (E.P J * E.P (Iic d)) v := by
      change E.P J v = E.P J (E.P (Iic d) v)
      rw [hv]
    _ = E.P ∅ v := by rw [← E.inter _ _ hJ measurableSet_Iic, hEmpty]
    _ = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty

/-- In the slab construction, the boundary correction is the identity
plus the sum of its differences supported on the original boundary
projections. Below their common floor it fixes the entire input window.
Only the diagonal generator's graph column enters the Stone argument. -/
theorem rareReturn_outer_slab_product_fixes_window (E : Spectrum H)
    {G : Spectrum H} {U : ℝ → Unitary H H} (hU : Stone G U)
    (C : Unitary H H) (J : ℕ → Set ℝ) (T : ℕ → Op H)
    {d l : ℝ} (h : d < l)
    (hJ : ∀ j, MeasurableSet (J j)) (hFloor : ∀ j, J j ⊆ Ici l)
    (hBoundary : ∀ v, HasSum (fun j => T j (E.P (J j) v)) (C v - v))
    (t : ℝ) {v : H.E} (hv : E.P (Iic d) v = v) (hKernel : Graph G.operator v 0) :
    (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  have hC : C v = v := sub_eq_zero.mp (by
    have hSum := hBoundary v
    have hTerm (j : ℕ) : T j (E.P (J j) v) = 0 := by
      rw [outer_boundary_projection_zero E (hJ j) h (hFloor j) hv, map_zero]
    simp only [hTerm] at hSum
    exact hSum.unique hasSum_zero)
  have hFix : (C.trans (U t)) v = v := by
    rw [LinearIsometryEquiv.trans_apply, hC, (rareReturn_outer_stone_fixes_kernel hU hKernel t).1]
  exact ⟨hFix, (C.trans (U t)).symm_apply_eq.mpr hFix.symm⟩

/-- For an occupied factor the manuscript support law is on the unitary
difference itself. The original carrier includes a fixed lower energy
test in body units, regardless of the other occupation and interval tests. -/
theorem rareReturn_outer_occupied_fixes_window {P : Op x.H} (hP : Body.project P)
    (U : Unitary x.H x.H) {d e : ℝ} (h : d < c.mass*e)
    (hCarrier : ∀ u n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (P u) k σ ≠ 0 → e ≤ Body.energy c k)
    (hSupport : ∀ u, U u - u = P (U (P u) - P u))
    {v : x.H.E} (hv : boundedEnergy x d v) : U v = v ∧ U.symm v = v := by
  have hZero := reached_prefix_level_zero h hv hP
    (fun u => reached_prefix_wave_floor (fun n => hCarrier u n))
  have hFix : U v = v := sub_eq_zero.mp (by rw [hSupport, hZero, map_zero, sub_zero, map_zero])
  exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩

/-- Assemble the original outer order from fixed-vector laws for the
installed factors. In particular, a product of slab operators does
not need its own Stone generator. -/
theorem rareReturn_outer_installed_product_fixes_window (E : Spectrum H) {d : ℝ}
    (U₀ Ug Sa Ss R Q : Unitary H H)
    (hQ : Q = (((U₀.symm.trans Ug).trans ((Sa.trans Ss).symm)).trans R.symm))
    (h₀ : ∀ v, E.P (Iic d) v = v → U₀ v = v)
    (hg : ∀ v, E.P (Iic d) v = v → Ug v = v)
    (ha : ∀ v, E.P (Iic d) v = v → Sa v = v)
    (hs : ∀ v, E.P (Iic d) v = v → Ss v = v)
    (hr : ∀ v, E.P (Iic d) v = v → R v = v)
    {v : H.E} (hv : E.P (Iic d) v = v) : Q v = v ∧ Q.symm v = v := by
  have hFix : Q v = v := by
    rw [hQ]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
      U₀.symm_apply_eq.mpr (h₀ v hv).symm, hg v hv, Ss.symm_apply_eq.mpr (hs v hv).symm,
      Sa.symm_apply_eq.mpr (ha v hv).symm, R.symm_apply_eq.mpr (hr v hv).symm]
  exact ⟨hFix, Q.symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Fields
