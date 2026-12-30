import QG.Scalar.Integration.SlowRows.RegisteredSlowShellSupport
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeReconstruct
import QG.Scalar.Fields.Occupation.OccupiedCreationReadback

/-! The coefficient before occupation insertion on the original
three-creation plane, including its scalar and tensor creation phases. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Fields.OccupiedSandwich
open private ae_plane_injective from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
  {k : ℕ} {I : Finset (WickVertexShellCell N)}

def slowPlaneSymbol (k : ℕ) (I : Finset (WickVertexShellCell N)) (p : Shell 3) (a : Spins 3) : ℂ :=
  ∑ t : WickVertexShellIndex I, ∑' n,
    slowShellCoefficient C c cut k t n * slowShellComponent C t n p a

private theorem slow_plane_point (hk : cut.first ≤ k)
    (hF : ∀ t : WickVertexShellIndex I, Continuous (slowShellSymbol C c cut k t) ∧
      Summable fun n => ‖relativeEntry_wickShellCubeCoeff (slowShellSymbol C c cut k t) n‖)
    (q : WickVertexMomenta) (hi : Function.Injective (wickVertexMomenta q))
    (hOwn : ∀ j, wickVertexMomenta q j ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k) →
      ∃! v, v ∈ I ∧ wickVertexMomenta q j ∈ v.region) (a : Spins 3) :
    slowPlaneSymbol C c cut k I (wickVertexMomenta q) a =
      cubicLabCreation c cut k (wickVertexMomenta q) a := by
  let p := wickVertexMomenta q
  let B (z : Fin 3 → I) := ∑ b : Fin 3 → Option Bool, ∑ x : Spins 3, ∑' n,
    slowShellCoefficient C c cut k (z,b,x) n * slowShellComponent C (z,b,x) n p a
  have he : slowPlaneSymbol C c cut k I p a = ∑ z, B z := by
    simp only [slowPlaneSymbol, WickVertexShellIndex, Fintype.sum_prod_type, B]
  change slowPlaneSymbol C c cut k I p a = cubicLabCreation c cut k p a
  rw [he]
  have hB (z : Fin 3 → I) : B z =
      if ∀ j, p j ∈ (z j).val.region then cubicLabCreation c cut k p a else 0 := by
    split
    · rename_i ho
      exact slow_cube_reconstruct C c cut hk hF z q hi ho a
    · rename_i ho
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => ?_
      simp only [slow_shell_off C (z,b,x) p a ho, mul_zero, tsum_zero]
  simp_rw [hB]
  by_cases hp : cubicLabCreation c cut k p a = 0
  · simp [hp]
  · choose v hv hvUnique using fun j => hOwn j (slow_shell_support c cut hk p a hp j)
    let z : Fin 3 → I := fun j => ⟨v j, (hv j).1⟩
    rw [Finset.sum_eq_single z, ite_eq_left (show ∀ j, p j ∈ (z j).val.region from fun j => (hv j).2)]
    · intro u _ hne
      exact ite_eq_right fun hu => hne (funext fun j =>
        Subtype.ext (hvUnique j _ ⟨(u j).property, hu j⟩))
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- A single full-measure set of the two independent momenta works
for every spin triple. The projected coefficient is the one used
by the occupied anchor at this same absolute index. -/
theorem slow_shell_plane (hk : cut.first ≤ k)
    (hCover : ∀ᵐ p ∂(volume : Measure Space3),
      p ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k) →
        ∃! v, v ∈ I ∧ p ∈ v.region)
    (hF : ∀ t : WickVertexShellIndex I, Continuous (slowShellSymbol C c cut k t) ∧
      Summable fun n => ‖relativeEntry_wickShellCubeCoeff (slowShellSymbol C c cut k t) n‖) :
    ∀ᵐ p : Space3 × Space3 ∂volume, ∀ a,
      slowPlaneSymbol C c cut k I (planeTriple p) a = cubicLabCreation c cut k (planeTriple p) a := by
  have ho := ae_all_iff.mpr fun j => (plane_leg_quasiMeasurePreserving j).ae hCover
  filter_upwards [ae_plane_injective, ho] with p hi h
  exact slow_plane_point C c cut hk hF (p.1, p.2, -p.1 - p.2) hi h

/-- Against any three physical one-leg tests this gives the original
Weyl creation shift of the same laboratory white coefficient. -/
theorem slow_shell_contraction
    (hPlane : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ a,
      slowPlaneSymbol C c cut k I (planeTriple p) a = cubicLabCreation c cut k (planeTriple p) a)
    (g : Fin 3 → Amp) (hg : ∀ l, Amplitude (g l)) :
    (∫ p, cubicPlaneContraction (slowPlaneSymbol C c cut k I) (fun l x a => conj (g l x a)) p) =
      ∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut k) (fun l => cubicCreationTest (g l)) p := by
  rw [← cubicLabCreation_plane c cut k g hg]
  apply integral_congr_ae
  filter_upwards [hPlane] with p hp
  simp only [cubicPlaneContraction, hp]

end QG.Scalar.Integration.RegisteredSplitting
