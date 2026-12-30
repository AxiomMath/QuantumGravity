import QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
import QG.Scalar.Scattering.Products.MarkComplexMotion
import QG.Scalar.Scattering.RadialRegistration

/-! Signed radial motion on an operator that acts within a frequency band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Canonical.CellRegion (shellSetProjection shellSetProjection_wave)
open Scattering.RadialRegistration (base)
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry
open private act_expVec act_complex_smul from QG.Scalar.Scattering.Products.MarkComplexMotion

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {V : Set Space3} {v w : x.H.E}

private theorem inRegion_act (hV : MeasurableSet V)
    (hIso : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) p, R p ∈ V ↔ p ∈ V)
    (M : RadialMotion) (hv : InRegion x V v) : InRegion x V (M.act x v) := by
  let S (n : ℕ) : Set (Shell n) := {k | ∀ j, k j ∈ V}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    have hEq : S n = ⋂ j : Fin n, (fun k : Shell n => k j) ⁻¹' V := by
      ext k
      simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun j => hV.preimage (measurable_pi_apply j)
  have hPerm (n : ℕ) (π : Equiv.Perm (Fin n)) (k : Shell n) :
      k ∘ π ∈ S n ↔ k ∈ S n := by
    change (∀ j, k (π j) ∈ V) ↔ ∀ j, k j ∈ V
    exact (π.surjective.forall (p := fun j => k j ∈ V)).symm
  let P := shellSetProjection x S hS hPerm
  have hFix : P v = v := by
    apply wave_extensionality x.F
    intro n
    filter_upwards [shellSetProjection_wave x S hS hPerm n v, hv n] with k hWave hSupp
    rw [hWave]
    split
    · rfl
    · rename_i hNot
      funext σ
      by_contra hn
      exact hNot (hSupp σ (Ne.symm hn))
  have hComm : Function.Commute P (M.act x) :=
    M.op_commute (shellMask_spatiallyEquivariant x S hS hPerm
      (fun R n k => by change (∀ j, R (k j) ∈ V) ↔ ∀ j, k j ∈ V; simp only [hIso]))
  have hFixed : shellSetProjection x S hS hPerm (M.act x v) = M.act x v :=
    (hComm v).trans (congrArg (M.act x) hFix)
  intro n
  have hWave := shellSetProjection_wave x S hS hPerm n (M.act x v)
  rw [hFixed] at hWave
  filter_upwards [hWave] with k hk σ hn
  by_contra hNot
  rw [ite_eq_right (show k ∉ S n from hNot)] at hk
  exact hn (congrFun hk σ)

private theorem join_motion (hV : MeasurableSet V) (M : RadialMotion)
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w)
    (hv' : InRegion x Vᶜ (M.act x v)) (hw' : InRegion x V (M.act x w)) :
    M.act x (join hV hv hw) = join hV hv' hw' := by
  obtain ⟨z, hz⟩ := M.act_surjective x (join hV hv' hw')
  have hEq : join hV hv hw = z := by
    apply eq_of_coherent
    intro f hf
    apply (M.scalar).injective
    rw [← M.inner_act, ← M.inner_act, hz]
    calc
      _ = M.scalar ⟪x.F.expVec f, join hV hv hw⟫_ℂ := M.inner_act x _ _
      _ = M.scalar ⟪x.F.expVec f, v⟫_ℂ * M.scalar ⟪x.F.expVec f, w⟫_ℂ := by
        rw [join_coherent hV hv hw hf, map_mul]
      _ = _ := by
        rw [act_expVec M hf, join_coherent hV hv' hw' (M.label_valid hf), ← act_expVec M hf,
          M.inner_act x _ v, M.inner_act x _ w]
  exact (congrArg (M.act x) hEq).trans hz

/-- A band operator that commutes with the signed motion on the band factor
commutes with that motion on the completed Fock space. -/
theorem band_motion {c : Constants} {D : Set ℝ}
    (hV : MeasurableSet {p : Space3 | frequency c p ∈ D}) (T : Op completedHilbert)
    (hT : let x := base c
          let V := {p : Space3 | frequency c p ∈ D}
          ∀ (v w : x.H.E) (hv : InRegion x Vᶜ v) (hw : InRegion x V w),
            ∃ hz : InRegion x V (T w), T (join hV hv hw) = join hV hv hz)
    (M : RadialMotion)
    (hM : ∀ w : (base c).H.E, InRegion (base c) {p : Space3 | frequency c p ∈ D} w →
      T (M.act (base c) w) = M.act (base c) (T w)) :
    Function.Commute T (M.act (base c)) := by
  let x := base c
  let V := {p : Space3 | frequency c p ∈ D}
  have hIso (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) : R p ∈ V ↔ p ∈ V := by
    change frequency c (R p) ∈ D ↔ frequency c p ∈ D
    simp only [frequency, R.norm_map]
  have hInside {u : x.H.E} (hu : InRegion x V u) : InRegion x V (M.act x u) :=
    inRegion_act hV hIso M hu
  have hOutside {u : x.H.E} (hu : InRegion x Vᶜ u) : InRegion x Vᶜ (M.act x u) :=
    inRegion_act hV.compl (fun R p => (hIso R p).not) M hu
  let L : Op x.H := T
  have hComm : (fun u : x.H.E => L (M.act x u)) = fun u => M.act x (L u) := by
    have hAct := M.continuous_act x
    refine Continuous.ext_on (join_dense (x := x) hV)
      (L.continuous.comp hAct) (hAct.comp L.continuous) ?_
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, w, hv, hw, rfl⟩ := hu
      obtain ⟨hz, hRead⟩ := hT v w hv hw
      obtain ⟨hz', hMoved⟩ := hT _ _ (hOutside hv) (hInside hw)
      change T (M.act x (join hV hv hw)) = M.act x (T (join hV hv hw))
      rw [join_motion hV M hv hw (hOutside hv) (hInside hw), hMoved, hRead,
        join_motion hV M hv hz (hOutside hv) (hInside hz)]
      congr 1
      exact hM w hw
    | zero =>
      have hZero : M.act x 0 = 0 := (M.realAction_apply x 0).symm.trans (map_zero _)
      simp only [hZero, map_zero L]
    | add u v _ _ hu hv =>
      simp only [M.act_add, map_add L, hu, hv]
    | smul a u _ hu =>
      simp only [act_complex_smul, map_smul L, hu]
  exact congrFun hComm


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
