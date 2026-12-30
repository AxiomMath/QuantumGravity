import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionEarlier
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionSourceActions
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFirstCopies

/-! Complete physical chains of the fixed-radial vacancy banks. Each
depth uses the full closed recoil source and both scalar parities. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.RadialEmissionBank

open EmissionBanks (Key depthPatch radius)
open BindingPhysicalSource (SourceAtRadius)

variable {c : Constants} {x : Realized c}

/-- Physical source suppliers for the two families. The sources are
the specified closed subspaces of the original Fock Hilbert space. -/
structure PhysicalSources (x : Realized c) where
  source : ∀ i : Key, SourceAtRadius (x := x) (radius i)
  closed : ∀ i, IsClosed ((source i).space : Set x.H.E)

variable (S : PhysicalSources x)

private abbrev physicalSpace (i : Key) : Hilbert :=
  RowTableSpectrum.closedSubmoduleHilbert (S.source i).space (S.closed i)

abbrev physicalEmbed (out : Bool) (d j : ℕ) :
    (physicalSpace S (out, j)).E →ₗᵢ[ℂ] x.H.E :=
  embedSource x (out, j) d (S.source (out, j))

private theorem physicalOrthogonal (out : Bool) :
    OrthogonalFamily ℂ (fun k : ℕ × ℕ => (physicalSpace S (out, k.2)).E)
      (fun k => physicalEmbed S out k.1 k.2) := by
  rintro ⟨d, j⟩ ⟨e, k⟩ h v w
  have hne : ((out, j), d) ≠ ((out, k), e) := by
    intro he
    obtain ⟨hi, hd⟩ := Prod.mk.inj he
    have hj : j = k := congrArg Prod.snd hi
    exact h (Prod.ext hd hj)
  exact VacancyPatchBanks.inner_eq_zero_of_apart x _ _ (EmissionBanks.depthApart x hne)
    (embedSource_reads x (out, j) d (S.source (out, j)) v)
    (embedSource_reads x (out, k) e (S.source (out, k)) w)

def physicalLevels (out : Bool) : ShiftLevels x.H ℕ :=
  BindingCopyShift.levels (physicalEmbed S out) (physicalOrthogonal S out)

private theorem physicalLevel_mem (out : Bool) (d j : ℕ) (v : x.H.E) :
    ∃ u, (physicalLevels S out).level d j v = physicalEmbed S out d j u := by
  have hv : (physicalLevels S out).level d j v ∈ ((physicalLevels S out).level d j).toLinearMap.range :=
    ⟨v, rfl⟩
  rw [show ((physicalLevels S out).level d j).toLinearMap.range =
      BindingCopyShift.copyRange (physicalEmbed S out) d j from
    BindingCopyShift.rangeProjection_range (physicalEmbed S out) d j] at hv
  obtain ⟨u, hu⟩ := hv
  exact ⟨u, hu.symm⟩

theorem physicalLevel_reads (out : Bool) (d j : ℕ) (v : x.H.E) :
    (depthPatch x (out, j) d).reads ((physicalLevels S out).level d j v) := by
  obtain ⟨u, hu⟩ := physicalLevel_mem S out d j v
  rw [hu]
  exact embedSource_reads x (out, j) d (S.source (out, j)) u

theorem physicalLevel_radial (out : Bool) (d j : ℕ) (v : x.H.E) :
    (profiles (out, j)).reads x ((physicalLevels S out).level d j v) := by
  obtain ⟨u, hu⟩ := physicalLevel_mem S out d j v
  rw [hu]
  exact embedSource_radial x (out, j) d (S.source (out, j)) u

private theorem physicalActions (out : Bool) :
    BindingPhysicalLevels.SourceActions (physicalEmbed S out) where
  momentum U hU := by
    let A := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
    have hA : MeasurableSet A := (measurable_id.const_smul (c.hbar / c.length)) hU
    rw [← BindingFirstCopies.momentum_cut_eq x U]
    exact ⟨fun j u => ⟨RowMomentum.cut x A u.val, (S.source (out, j)).momentum A hA u.property⟩,
      fun d j u => embedSource_momentum x (out, j) d (S.source (out, j)) hA u⟩
  sign := ⟨fun j u => ⟨x.θ.boundary.symmetry.sign u.val, (S.source (out, j)).sign u.property⟩,
    fun d j u => embedSource_sign x (out, j) d (S.source (out, j)) u⟩
  mate := ⟨fun j u => ⟨x.θ.boundary.symmetry.mate u.val, (S.source (out, j)).mate u.property⟩,
    fun d j u => embedSource_mate x (out, j) d (S.source (out, j)) u⟩
  rotation R hR := ⟨fun j u => ⟨x.F.boost R u.val, (S.source (out, j)).rotation R hR u.property⟩,
    fun d j u => embedSource_rotation x (out, j) d (S.source (out, j)) R hR u⟩

/-- The complete radial chain carries the actual Fock momentum, sign,
mate and rest rotations and fixes the vacuum. -/
theorem physicalIntertwining (out : Bool) : (physicalLevels S out).PhysicalIntertwining :=
  BindingPhysicalLevels.physicalIntertwining (physicalEmbed S out) (physicalOrthogonal S out)
    (physicalActions S out) (fun d j u => BindingChainAssembly.vacancy_lowNumber_zero _
      (embedSource_reads x (out, j) d (S.source (out, j)) u))

def physicalChain (out : Bool) : Chain x ℕ (physicalLevels S out).shift :=
  (physicalLevels S out).chain (physicalIntertwining S out)

theorem physicalChain_across (d j e k : ℕ) :
    (physicalChain S false).level d j * (physicalChain S true).level e k = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change BindingCopyShift.rangeProjection (physicalEmbed S false) d j
    ((physicalLevels S true).level e k v) = 0
  refine (BindingCopyShift.rangeProjection_eq_zero_iff _ _ _ _).mpr fun u => ?_
  apply VacancyPatchBanks.inner_eq_zero_of_apart x _ _
    (EmissionBanks.depthApart x (i := ((false, j), d)) (j := ((true, k), e))
      (fun h => Bool.noConfusion (congrArg (fun a => a.1.1) h)))
    (embedSource_reads x (false, j) d (S.source (false, j)) u)
  exact physicalLevel_reads S true e k v

end QG.Scalar.Microscopic.RadialEmissionBank
