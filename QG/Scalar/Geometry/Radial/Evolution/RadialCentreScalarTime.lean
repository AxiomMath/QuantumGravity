import QG.Scalar.Geometry.Radial.Mesh.RadialNativePath
import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceVelocityCorrection

/-! The actual scalar centre's temporal equation in flux form. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open QG.Geometry.Hamiltonian

open private scalarConfigurationCorrection_conformal scalarMomentumCurrentCorrection_conformal
  from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceVelocityCorrection

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Both scalar temporal equations hold pointwise on the original radial
centre, with the exact reduced lapse coefficients and shift. -/
theorem radial_centre_scalar_temporal_rates (A : Canonical.BH.Continuation g J)
    (t : ℝ) (x : Space3) :
    let z := A.a t
    let y := A.y t
    let ψ (x : Space3) := conf (A.D t) ‖x‖
    let N (x : Space3) := 1 + z.2.1 x
    HasDerivAt (fun s => position (A.y s) sc x)
      (N x / ψ x ^ 6 * velocity y sc x + ∑ k, z.2.2 k x * partialD (position y sc) k x) t ∧
    HasDerivAt (fun s => velocity (A.y s) sc x)
      (divergence (fun k x => N x * ψ x ^ 2 * partialD (position y sc) k x +
        z.2.2 k x * velocity y sc x) x) t := by
  dsimp only
  obtain ⟨I, hI, _, hKI, _, _, _, d, hd, ε, hε, _, _, hSolve, hDesc, hMove⟩ :=
    A.moves {t} isCompact_singleton
  have ht : t ∈ I := hKI (Set.mem_singleton t)
  obtain ⟨hCentre, _, _, hSlab, _⟩ := hMove t (mem_singleton t)
  have hNear : admissible (A.y t) ε (A.y t) :=
    ⟨(A.lift t).2.1, by simpa only [sub_self, xNorm_zero] using hε⟩
  let f (s : ℝ) := A.flow t s (A.y t)
  have hFlow : slab I A.y d f A.solve := (hSlab _ hNear).2
  have hAux (s : ℝ) (hs : s ∈ I) : A.solve s (f s) = A.a s := by
    rw [hDesc s hs _ _ (hFlow.2 s hs).1
      ⟨(A.lift s).2.1, by simpa only [sub_self, xNorm_zero] using hd⟩ (hCentre s hs), hSolve s hs]
  have hData (s : ℝ) (hs : s ∈ I) : Energy.data (f s) = Energy.data (A.y s) := data_congr (hCentre s hs)
  let ψ (x : Space3) := conf (A.D t) ‖x‖
  let z := A.a t
  let y := A.y t
  obtain ⟨hm, hp, _, _⟩ := conformal_stationary_geometry (A.lift t).2.2.2.2.2.1
    (A.lift t).1 (u := ψ) (fun x => ((A.lift t).2.2.2.1 x).1) (fun _ => Real.sqrt_nonneg _)
  have hpEq := scalarConfigurationCorrection_conformal hm hp x
  have hPiEq (k : Axis) := funext (scalarMomentumCurrentCorrection_conformal hm hp k)
  let N (x : Space3) := 1 + z.2.1 x
  let X := generator units (Energy.data y) (Energy.potentials z) (1 + z.2.1) z.2.2 x
  have hConfig : X.phi =
      N x / ψ x ^ 6 * velocity y sc x + ∑ k, z.2.2 k x * partialD (position y sc) k x := by
    change X.phi - velocity y sc x = _ at hpEq
    dsimp only [N]
    linarith only [hpEq]
  have hCurrent : scalarFlow ((Energy.data y).metric units (Energy.potentials z)) (Energy.data y)
      (1 + z.2.1) z.2.2 =
      fun k x => N x * ψ x ^ 2 * partialD (position y sc) k x + z.2.2 k x * velocity y sc x := by
    funext k x
    have he := congrFun (hPiEq k) x
    change scalarFlow ((Energy.data y).metric units (Energy.potentials z)) (Energy.data y)
      (1 + z.2.1) z.2.2 k x - partialD (position y sc) k x = _ at he
    dsimp only [N]
    linarith only [he]
  have hMom : X.pi = divergence (fun k x => N x * ψ x ^ 2 *
      partialD (position y sc) k x + z.2.2 k x * velocity y sc x) x := by
    change divergence (scalarFlow ((Energy.data y).metric units (Energy.potentials z)) (Energy.data y)
      (1 + z.2.1) z.2.2) x = _
    rw [hCurrent]
  have hADM := ((hFlow.2 t ht).2.2.2 x).1.2
  dsimp only [Canonical.BH.RegularFlow.adm] at hADM
  rw [hData t ht, hAux t ht] at hADM
  have hphi : HasDerivAt (fun s => (Energy.data (f s)).phi x) X.phi t := hADM.1
  have hpi : HasDerivAt (fun s => (Energy.data (f s)).pi x) X.pi t := hADM.2
  rw [hConfig] at hphi
  rw [hMom] at hpi
  constructor
  · apply hphi.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with s hs
    exact congrArg (fun r : Fields => r.phi x) (hData s hs).symm
  · apply hpi.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with s hs
    exact congrArg (fun r : Fields => r.pi x) (hData s hs).symm

end QG.Scalar.Geometry
