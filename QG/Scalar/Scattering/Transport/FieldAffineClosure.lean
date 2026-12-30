import QG.Scalar.Scattering.Transport.FieldSectorPhase
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Finite raw fibre spans survive closure in the physical Fock norm. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private fieldSectorCoordinates from QG.Scalar.Scattering.Transport.FieldSectorPhase

set_option autoImplicit false

/-- Restrict every representative to the common set of good evaluations.
The restricted finite-dimensional image is closed in the product topology. -/
private theorem fieldFibreSpan_of_ae_tendsto {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (D : Set Y) (V : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ V]
    (a : ℕ → Y → ℂ) (aLimit : Y → ℂ)
    (hA : ∀ j, ∃ b ∈ V, ∀ᵐ r ∂ν, r ∈ D → b r = a j r)
    (hLimit : ∀ᵐ r ∂ν, r ∈ D → Tendsto (fun j => a j r) atTop (𝓝 (aLimit r))) :
    ∃ b ∈ V, ∀ᵐ r ∂ν, r ∈ D → b r = aLimit r := by
  choose b hb hEq using hA
  let Good : Set Y := {r | r ∈ D ∧ (∀ j, b j r = a j r) ∧
    Tendsto (fun j => a j r) atTop (𝓝 (aLimit r))}
  have hGood : ∀ᵐ r ∂ν, r ∈ D → r ∈ Good := by
    filter_upwards [ae_all_iff.mpr hEq, hLimit] with r hr hlim hrD
    exact ⟨hrD, fun j => hr j hrD, hlim hrD⟩
  let L : V →ₗ[ℂ] (Good → ℂ) := {
    toFun := fun b' r => b'.val r.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let A (j : ℕ) (r : Good) := a j r.val
  let ALimit (r : Good) := aLimit r.val
  have hRange (j : ℕ) : A j ∈ L.range :=
    ⟨⟨b j, hb j⟩, funext fun r => r.property.2.1 j⟩
  have hConverges : Tendsto A atTop (𝓝 ALimit) := tendsto_pi_nhds.mpr fun r => r.property.2.2
  have hClosed : IsClosed (L.range : Set (Good → ℂ)) := L.range.closed_of_finiteDimensional
  have hMem : ALimit ∈ L.range := hClosed.mem_of_tendsto hConverges (Eventually.of_forall hRange)
  obtain ⟨bLimit, hbLimit⟩ := hMem
  refine ⟨bLimit.val, bLimit.property, ?_⟩
  filter_upwards [hGood] with r hr hrD
  exact congrFun hbLimit (⟨r, hr hrD⟩ : Good)

/-- A finite raw span on almost every chart fibre contains the same spin
sections from the closed complex span of the input states. -/
theorem fieldCut_span_fibre {X : Type*} [MeasurableSpace X] {c : Constants}
    (x : Realized c) {k : ℕ} (s : Spins k)
    (μ : Measure X) [SigmaFinite μ] (q : X × ℝ → Shell k) (hq : Measurable q)
    (Ω : Set (X × ℝ)) (hΩ : MeasurableSet Ω)
    (hChart : ((μ.prod volume).restrict Ω).map q ≪ volume)
    (V : X → Submodule ℂ (ℝ → ℂ)) (hV : ∀ z, FiniteDimensional ℂ (V z))
    {S : Set x.H.E}
    (hS : ∀ u ∈ S, ∀ᵐ z ∂μ, ∃ b ∈ V z, ∀ᵐ r ∂volume,
      (z,r) ∈ Ω → b r = x.F.wave k u (q (z,r)) s)
    {v : x.H.E} (hv : v ∈ closure (Submodule.span ℂ S : Set x.H.E)) :
    ∀ᵐ z ∂μ, ∃ b ∈ V z, ∀ᵐ r ∂volume, (z,r) ∈ Ω → b r = x.F.wave k v (q (z,r)) s := by
  let T := fieldSectorCoordinates x
  let P (u : x.H.E) : Prop :=
    ∀ᵐ z ∂μ, ∃ b ∈ V z, ∀ᵐ r ∂volume, (z,r) ∈ Ω → b r = x.F.wave k u (q (z,r)) s
  have hQ : QuasiMeasurePreserving q ((μ.prod volume).restrict Ω) volume := ⟨hq, hChart⟩
  have hSections {R : Shell k → Prop} (hR : ∀ᵐ p ∂volume, R p) :
      ∀ᵐ z ∂μ, ∀ᵐ r ∂volume, (z,r) ∈ Ω → R (q (z,r)) :=
    ae_ae_of_ae_prod ((ae_restrict_iff' hΩ).mp (hQ.ae hR))
  have hSpan (u : x.H.E) (hu : u ∈ Submodule.span ℂ S) : P u := by
    induction hu using Submodule.span_induction with
    | mem u hu => exact hS u hu
    | zero =>
      filter_upwards [hSections (wave_zero T k)] with z hz
      refine ⟨0, (V z).zero_mem, ?_⟩
      filter_upwards [hz] with r hr hrΩ
      exact (congrFun (hr hrΩ) s).symm
    | add u w _ _ hu hw =>
      filter_upwards [hu, hw, hSections (T.wave_add k u w)] with z hu' hw' hz
      obtain ⟨a, ha, hEqA⟩ := hu'
      obtain ⟨b, hb, hEqB⟩ := hw'
      refine ⟨a+b, (V z).add_mem ha hb, ?_⟩
      filter_upwards [hEqA, hEqB, hz] with r hrA hrB hr hrΩ
      change a r + b r = x.F.wave k (u+w) (q (z,r)) s
      rw [hrA hrΩ, hrB hrΩ]
      exact (congrFun (hr hrΩ) s).symm
    | smul a u _ hu =>
      filter_upwards [hu, hSections (T.wave_smul k a u)] with z hu' hz
      obtain ⟨b, hb, hEq⟩ := hu'
      refine ⟨a • b, (V z).smul_mem a hb, ?_⟩
      filter_upwards [hEq, hz] with r hrB hr hrΩ
      change a • b r = x.F.wave k (a • u) (q (z,r)) s
      rw [hrB hrΩ]
      exact (congrFun (hr hrΩ) s).symm
  obtain ⟨u, hu, hConverges⟩ := mem_closure_iff_seq_limit.mp hv
  have hLp := ((spinCoord T k s).continuous.tendsto v).comp hConverges
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hWave : ∀ᵐ p ∂volume,
      Tendsto (fun j => x.F.wave k (u (φ j)) p s) atTop (𝓝 (x.F.wave k v p s)) := by
    filter_upwards [hφ, spinCoord_ae T v s, ae_all_iff.mpr fun j => spinCoord_ae T (u (φ j)) s]
      with p hp hV' hU
    change Tendsto (fun j => spinCoord T k s (u (φ j)) p) atTop (𝓝 (spinCoord T k s v p)) at hp
    rw [hV'] at hp
    exact hp.congr hU
  have hMembers : ∀ᵐ z ∂μ, ∀ j, ∃ b ∈ V z, ∀ᵐ r ∂volume,
      (z,r) ∈ Ω → b r = x.F.wave k (u (φ j)) (q (z,r)) s :=
    ae_all_iff.mpr fun j => hSpan _ (hu (φ j))
  filter_upwards [hMembers, hSections hWave] with z hz hLim
  let : FiniteDimensional ℂ (V z) := hV z
  exact fieldFibreSpan_of_ae_tendsto volume {r | (z,r) ∈ Ω} (V z)
    (fun j r => x.F.wave k (u (φ j)) (q (z,r)) s) (fun r => x.F.wave k v (q (z,r)) s) hz hLim

end QG.Scalar.Scattering
