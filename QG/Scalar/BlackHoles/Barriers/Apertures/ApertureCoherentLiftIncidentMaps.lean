import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftIncident
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftTransport

/-! Identification of the original incident Weyls, vacuum, and unused multiplicity. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private pair_smul exp_point_shift sectorWeyl_column sectorSpare_column
  from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftTransport

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {H Q P N M : Hilbert} {hbar : ℝ} (F : Fock H hbar)
  (V : Submodule ℂ OneParticle) [V.HasOrthogonalProjection]
  (J₀ : Split H Q N) (S : Split (IncidentComplement F V) Q P) (J : Split H P M)

omit [V.HasOrthogonalProjection] in
private theorem incident_shift (e : V) (p : V × Vᗮ × Q.E) :
    J₀.left.pull (unitaryOp (F.D (frameRep (e : OneParticle)))) (incidentColumn F V J₀ p) =
      Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ) • incidentColumn F V J₀ (e + p.1, p.2) := by
  have hz : ⟪(e : OneParticle), (p.2.1 : OneParticle)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal e.property p.2.1.property
  let f : OneParticle := (p.1 : OneParticle) + (p.2.1 : OneParticle)
  have hf : ⟪(e : OneParticle), f⟫_ℂ = ⟪e, p.1⟫_ℂ :=
    (inner_add_right (𝕜 := ℂ) (e : OneParticle) (p.1 : OneParticle) (p.2.1 : OneParticle)).trans
      (congrArg (fun k : ℂ => ⟪(e : OneParticle), (p.1 : OneParticle)⟫_ℂ + k) hz |>.trans (add_zero _))
  have ha : (e : OneParticle) + ((p.1 : OneParticle) + (p.2.1 : OneParticle)) =
      ((e : OneParticle) + (p.1 : OneParticle)) + (p.2.1 : OneParticle) :=
    (add_assoc (e : OneParticle) (p.1 : OneParticle) (p.2.1 : OneParticle)).symm
  simp only [incidentColumn, J₀.first, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  let k := Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ)
  have hshift := exp_point_shift F (e : OneParticle) f
  rw [hf] at hshift
  calc
    _ = J₀.pair (k • F.expVec (frameRep ((e : OneParticle) + f))) p.2.2 :=
      congrArg (fun w => J₀.pair w p.2.2) hshift
    _ = k • J₀.pair (F.expVec (frameRep ((e : OneParticle) + f))) p.2.2 := pair_smul J₀ k _ _
    _ = _ := congrArg (fun f : OneParticle => k • J₀.pair (F.expVec (frameRep f)) p.2.2) ha

/-- The original tested Weyls become the entering Weyls of the tested
coherent sector, with the full complementary factor held fixed. -/
theorem incidentEquiv_weyl (e : V) (v : N.E) :
    incidentEquiv F V J₀ S J (J₀.left.pull (unitaryOp (F.D (frameRep (e : OneParticle)))) v) =
      sectorWeyl F J e (incidentEquiv F V J₀ S J v) := by
  let A := incidentEquiv F V J₀ S J
  let U := A.toLinearIsometry.toContinuousLinearMap
  let D := J₀.left.pull (unitaryOp (F.D (frameRep (e : OneParticle))))
  have he : U.comp D = (sectorWeyl F J e).comp U := by
    apply onTotal (incidentColumn_total F V J₀)
    intro p
    change A (D (incidentColumn F V J₀ p)) = sectorWeyl F J e (A (incidentColumn F V J₀ p))
    let k := Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ)
    calc
      _ = A (k • incidentColumn F V J₀ (e + p.1, p.2)) := congrArg A (incident_shift F V J₀ e p)
      _ = k • A (incidentColumn F V J₀ (e + p.1, p.2)) := A.map_smul k _
      _ = k • regroupedColumn F V S J (e + p.1, p.2) :=
        congrArg (k • ·) (incidentEquiv_on_column F V J₀ S J (e + p.1, p.2))
      _ = sectorWeyl F J e (regroupedColumn F V S J p) :=
        (sectorWeyl_column F J e (p.1, spectatorColumn F V S p.2)).symm
      _ = _ := congrArg (sectorWeyl F J e) (incidentEquiv_on_column F V J₀ S J p).symm
  exact DFunLike.congr_fun he v

/-- The original unused algebra acts on its own factor of the enlarged spectator. -/
theorem incidentEquiv_spare (C : Op Q) (v : N.E) :
    incidentEquiv F V J₀ S J (J₀.right.pull C v) =
      sectorSpare F J (S.right.pull C) (incidentEquiv F V J₀ S J v) := by
  let A := incidentEquiv F V J₀ S J
  let U := A.toLinearIsometry.toContinuousLinearMap
  have he : U.comp (J₀.right.pull C) = (sectorSpare (V := V) F J (S.right.pull C)).comp U := by
    apply onTotal (incidentColumn_total F V J₀)
    intro p
    let q : V × Vᗮ × Q.E := (p.1, p.2.1, C p.2.2)
    change A (J₀.right.pull C (incidentColumn F V J₀ p)) =
      sectorSpare F J (S.right.pull C) (A (incidentColumn F V J₀ p))
    calc
      _ = A (incidentColumn F V J₀ q) := congrArg A (J₀.second C _ _)
      _ = regroupedColumn F V S J q := incidentEquiv_on_column F V J₀ S J q
      _ = coherentColumn F J (p.1, S.right.pull C (spectatorColumn F V S p.2)) :=
        congrArg (fun z => coherentColumn F J (p.1, z)) (S.second C _ _).symm
      _ = sectorSpare F J (S.right.pull C) (regroupedColumn F V S J p) :=
        (sectorSpare_column F J (S.right.pull C) (p.1, spectatorColumn F V S p.2)).symm
      _ = _ := congrArg (sectorSpare F J (S.right.pull C)) (incidentEquiv_on_column F V J₀ S J p).symm
  exact DFunLike.congr_fun he v

/-- Every original vacuum tensor is present in the enlarged tested-vacuum seed. -/
theorem incidentEquiv_seed (z : Q.E) :
    incidentEquiv F V J₀ S J (J₀.pair F.o z) =
      coherentColumn F J ((0 : V), spectatorColumn F V S (0, z)) :=
  (congrArg (incidentEquiv F V J₀ S J) (incidentColumn_vacuum F V J₀ z).symm).trans
    (incidentEquiv_on_column F V J₀ S J (0, 0, z))

end QG.Scalar.Barriers.ApertureCoherentLift
