import QG.Scalar.Scattering.Products.OrderedUniform

/-! Cartesian norm estimates for errors that have square-integrable
components, without imposing a polarization condition on the error. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private AmbientSector sectorRep sectorInner_rep from QG.Boson.Completion
open private ambientWave ambientWave_rep from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

variable {n : ℕ}

private theorem softBand_rep (x : AmbientSector n) {u : Sector n}
    (h : sectorRep x =ᵐ[volume] u) : normSector u = ‖x‖ := by
  rw [normSector, ← sectorInner_congr h h, sectorInner_rep]
  change Real.sqrt (RCLike.re ⟪x, x⟫_ℂ) = ‖x‖
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _)]

private theorem softBand_triangle {u v w : Sector n}
    (hu : ∀ j, MemLp (fun k => u k j) 2 volume)
    (hv : ∀ j, MemLp (fun k => v k j) 2 volume)
    (hw : ∀ j, MemLp (fun k => w k j) 2 volume) :
    normSector (u - v + w) ≤ normSector u + normSector v + normSector w := by
  let U := ambientWave u hu
  let V := ambientWave v hv
  let W := ambientWave w hw
  have hU : sectorRep U =ᵐ[volume] u := ambientWave_rep _ _
  have hV : sectorRep V =ᵐ[volume] v := ambientWave_rep _ _
  have hW : sectorRep W =ᵐ[volume] w := ambientWave_rep _ _
  have h : sectorRep (U - V + W) =ᵐ[volume] u - v + w := by
    filter_upwards [hU,hV,hW,Lp.coeFn_sub U V,Lp.coeFn_add (U - V) W] with k hu hv hw hs ha
    rw [Pi.add_apply, Pi.sub_apply, ← hu, ← hv, ← hw]
    unfold sectorRep
    rw [ha, Pi.add_apply, hs]
    rfl
  rw [softBand_rep _ h, softBand_rep _ hU, softBand_rep _ hV, softBand_rep _ hW]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le U V) _)

private theorem softBand_sub (c : Constants) (P : Set (Shell n)) (u v : Sector n) :
    cartesian c (P.indicator (u - v)) =
      cartesian c (P.indicator u) - cartesian c (P.indicator v) := by
  funext k j
  by_cases h : c.hbar • k ∈ P <;> simp [cartesian, h, sub_div]

private theorem softBand_memLp_sub (c : Constants) (P : Set (Shell n)) {u v : Sector n}
    (hu : ∀ j, MemLp (fun k => cartesian c (P.indicator u) k j) 2 volume)
    (hv : ∀ j, MemLp (fun k => cartesian c (P.indicator v) k j) 2 volume) :
    ∀ j, MemLp (fun k => cartesian c (P.indicator (u - v)) k j) 2 volume := by
  rw [softBand_sub]
  exact fun j => (hu j).sub (hv j)

end QG.Scalar.Scattering
