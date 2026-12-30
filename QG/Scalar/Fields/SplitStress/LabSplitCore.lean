import QG.Canonical.AppliedStress
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalWeyl

/-! Extend a coherent stress-row identity to the physical fifth domain. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Boson.Removal Recognition QG.Spectral
open QG.Canonical.AppliedStress (fifth)
open private number_power_annular_core from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionRemovalWeyl

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

/-- Symmetry on the physical domain and a bounded map on the energy
graph coordinates extend the coherent matrix identity to all fifth
inputs in the energy power domain. -/
theorem labSplitCore_ext {c : Constants} (x : Realized c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : fifth x →ₗ[ℂ] x.H.E)
    (hB : ∀ u v : fifth x, ⟪u.val, B v⟫_ℂ = ⟪B u, v.val⟫_ℂ)
    (p : ℕ) (A : Op x.H) :
    let E := x.F.energy
    (∀ (u v : fifth x) (f g : Amp), Amplitude f → Amplitude g →
      x.J.symm u.val = S.expVec f → x.J.symm v.val = S.expVec g →
      ∀ y, Graph (E.power p) (x.J.symm v.val) y → ⟪u.val, B v⟫_ℂ = ⟪S.expVec f, A y⟫_ℂ) →
    ∀ (v : fifth x) y, Graph (E.power p) (x.J.symm v.val) y → x.J.symm (B v) = A y := by
  intro E hPair
  let Z := {z : Label // BoundedLabel c.hbar z}
  let f (z : Z) := amplitude c.hbar z.val
  let e (z : Z) := S.expVec (f z)
  have hSpan : Submodule.span ℂ (Set.range e) = S.annularSpan c.hbar := by
    unfold Sectors.annularSpan
    congr 1
    ext v
    exact ⟨fun ⟨z, hz⟩ => ⟨z.val, z.property, hz⟩,
      fun ⟨z, hz, hv⟩ => ⟨⟨z, hz⟩, hv⟩⟩
  have hTotal : Total e := by
    rw [totalSpan, hSpan]
    exact S.annular_dense c.quantum
  have he (z : Z) : e z ∈ S.annularSpan c.hbar := by
    rw [← hSpan]
    exact Submodule.subset_span ⟨z, rfl⟩
  let phys (z : Z) : fifth x := ⟨x.J (e z), by
    change x.J.symm (x.J (e z)) ∈ (x.F.number.power 5).domain ⊓ (x.F.energy.power 5).domain
    rw [x.J.symm_apply_apply, hF]
    exact ⟨(number_power_annular_core S c.quantum 5).1 (he z),
      (S.energy_power_core c.quantum (by norm_num : (0 : ℝ) ≤ 5)).1 (he z)⟩⟩
  have hCarry (z : Z) : x.J.symm (phys z).val = e z := x.J.symm_apply_apply _
  have hCore : S.AnnularCore c.hbar (E.power p) := by
    change S.AnnularCore c.hbar (x.F.energy.power p)
    rw [hF]
    exact S.energy_power_core c.quantum (Nat.cast_nonneg p)
  have hE : E.nonnegative := by
    change x.F.energy.nonnegative
    rw [hF]
    exact (S.energyScale c.quantum).nonnegative
  let q (z : Z) : x.H.E := (E.power p) ⟨e z, hCore.1 (he z)⟩
  have hGraph (z : Z) : Graph (E.power p) (e z) (q z) := ⟨hCore.1 (he z), rfl⟩
  let I := graphInverse E p
  have hInv (z w : x.H.E) : Graph (E.power p) z w ↔ z = I w := graphInverse_iff hE p _ _
  have hValue (z : Z) : x.J.symm (B (phys z)) = A (q z) := by
    apply eqByTotal hTotal
    intro t
    calc
      _ = ⟪(phys t).val, B (phys z)⟫_ℂ := by rw [← hCarry t, x.J.symm.inner_map_map]
      _ = _ := hPair (phys t) (phys z) (f t) (f z)
        (amplitude_valid c.quantum _) (amplitude_valid c.quantum _) (hCarry t) (hCarry z) (q z)
        (by rw [hCarry z]; exact hGraph z)
  have hSwap (t : Z) (v : fifth x) :
      ⟪e t, x.J.symm (B v)⟫_ℂ = ⟪A (q t), x.J.symm v.val⟫_ℂ := by
    rw [← hCarry t, ← hValue t, x.J.symm.inner_map_map, x.J.symm.inner_map_map]
    exact hB (phys t) v
  have hGraphTotal : Total q := by
    rw [totalSpan]
    let V := Submodule.span ℂ (Set.range q)
    have hMap : S.annularSpan c.hbar ≤ V.map I.toLinearMap := by
      rw [← hSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      exact ⟨q z, Submodule.subset_span ⟨z, rfl⟩, ((hInv _ _).mp (hGraph z)).symm⟩
    intro y
    have hy := (hInv (I y) y).mpr rfl
    let v : (E.power p).domain := ⟨I y, hy.choose⟩
    have hv : E.power p v = y := hy.choose_spec
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw, hDist⟩ := hCore.2 v ε hε
    obtain ⟨z, hz, hIz⟩ := hMap hw
    have hwz : E.power p w = z :=
      graphUnique ⟨w.property, rfl⟩ ((hInv _ _).mpr hIz.symm)
    rw [hv, hwz] at hDist
    refine ⟨z, hz, ?_⟩
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hDist)
  intro v y hy
  apply eqByTotal hTotal
  intro t
  let left := (innerSL ℂ (A (q t))).comp I
  let right := (innerSL ℂ (e t)).comp A
  have hEq : left = right := by
    apply onTotal hGraphTotal
    intro z
    change ⟪A (q t), I (q z)⟫_ℂ = ⟪e t, A (q z)⟫_ℂ
    rw [← (hInv _ _).mp (hGraph z), ← hCarry z, ← hSwap t (phys z), hValue z]
  rw [hSwap, (hInv _ _).mp hy]
  exact DFunLike.congr_fun hEq y

end QG.Scalar.Fields
