import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionBank
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCopyShift

/-! Closed radial vacancy levels and their unilateral shifts in the
simultaneously reserved 8r and 16r bands. -/

noncomputable section

open Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.RadialEmissionBank

open EmissionBanks (Key depthPatch radius)

/-- The physical ranges of the source enclosures are external inputs.
Each coefficient map must act on the whole designated source and use
the same recoil radius as its physical vacancy at every depth. -/
structure Sources where
  space : Key → Hilbert
  parity : Key → Bool
  mate : ∀ i, (space i).E ≃ₛₗᵢ[starRingEnd ℂ] (space i).E
  mateInvolutive : ∀ i, Function.Involutive (mate i)
  coefficients : ∀ i, (space i).E →ₗᵢ[ℂ] lp (fun _ : ℕ => VacancyMomentumFrameL2 (radius i)) 2

variable {c : Constants} (x : Realized c) (S : Sources)

abbrev embed (out : Bool) (d j : ℕ) : (S.space (out, j)).E →ₗᵢ[ℂ] x.H.E :=
  embedding x (out, j) d (S.parity (out, j)) (S.mate (out, j)) (S.coefficients (out, j))

private theorem orthogonal (out : Bool) :
    OrthogonalFamily ℂ (fun k : ℕ × ℕ => (S.space (out, k.2)).E)
      (fun k => embed x S out k.1 k.2) := by
  rintro ⟨d, j⟩ ⟨e, k⟩ h v w
  have hne : ((out, j), d) ≠ ((out, k), e) := by
    intro he
    obtain ⟨hi, hd⟩ := Prod.mk.inj he
    have hj : j = k := congrArg Prod.snd hi
    exact h (Prod.ext hd hj)
  exact VacancyPatchBanks.inner_eq_zero_of_apart x _ _ (EmissionBanks.depthApart x hne)
    (embedding_reads x (out, j) d _ _ _ v) (embedding_reads x (out, k) e _ _ _ w)

/-- The defect or target unilateral shift uses the exact range projections
of the fixed-profile, whole-source embeddings. -/
def levels (out : Bool) : ShiftLevels x.H ℕ :=
  BindingCopyShift.levels (embed x S out) (orthogonal x S out)

private theorem level_mem {out : Bool} (d j : ℕ) (v : x.H.E) :
    ∃ u, (levels x S out).level d j v = embed x S out d j u := by
  have hv : (levels x S out).level d j v ∈ ((levels x S out).level d j).toLinearMap.range :=
    ⟨v, rfl⟩
  rw [show ((levels x S out).level d j).toLinearMap.range =
      BindingCopyShift.copyRange (embed x S out) d j from
    BindingCopyShift.rangeProjection_range (embed x S out) d j] at hv
  obtain ⟨u, hu⟩ := hv
  exact ⟨u, hu.symm⟩

theorem level_reads (out : Bool) (d j : ℕ) (v : x.H.E) :
    (depthPatch x (out, j) d).reads ((levels x S out).level d j v) := by
  obtain ⟨u, hu⟩ := level_mem x S d j v
  rw [hu]
  exact embedding_reads x (out, j) d _ _ _ u

theorem level_radial (out : Bool) (d j : ℕ) (v : x.H.E) :
    (profiles (out, j)).reads x ((levels x S out).level d j v) := by
  obtain ⟨u, hu⟩ := level_mem x S d j v
  rw [hu]
  exact embedding_radial x (out, j) d _ _ _ u

theorem level_cross (d j e k : ℕ) :
    (levels x S false).level d j * (levels x S true).level e k = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change BindingCopyShift.rangeProjection (embed x S false) d j
    ((levels x S true).level e k v) = 0
  refine (BindingCopyShift.rangeProjection_eq_zero_iff _ _ _ _).mpr fun u => ?_
  apply VacancyPatchBanks.inner_eq_zero_of_apart x _ _
    (EmissionBanks.depthApart x (i := ((false, j), d)) (j := ((true, k), e))
      (fun h => Bool.noConfusion (congrArg (fun a => a.1.1) h)))
    (embedding_reads x (false, j) d _ _ _ u)
  exact level_reads x S true e k v

theorem local_mate (out : Bool) :
    (levels x S out).LocalIntertwining x.θ.boundary.symmetry.mate :=
  BindingCopyShift.localIntertwining_of_mate (embed x S out) (orthogonal x S out)
    x.θ.boundary.symmetry (fun j => S.mate (out, j)) (fun j => (S.mate (out, j)).surjective)
    (fun d j u => embedding_mate x (out, j) d _ _ _ (S.mateInvolutive (out, j)) u)

theorem shift_on_copy (out : Bool) (d j : ℕ) (u : (S.space (out, j)).E) :
    (levels x S out).shift (embed x S out d j u) = embed x S out (d + 1) j u :=
  BindingCopyShift.shift_embed (embed x S out) (orthogonal x S out) d j u

theorem adjoint_on_copy (out : Bool) (d j : ℕ) (u : (S.space (out, j)).E) :
    (levels x S out).shift.toContinuousLinearMap.adjoint (embed x S out (d + 1) j u) =
      embed x S out d j u :=
  BindingCopyShift.adjoint_embed_succ (embed x S out) (orthogonal x S out) d j u

end QG.Scalar.Microscopic.RadialEmissionBank
