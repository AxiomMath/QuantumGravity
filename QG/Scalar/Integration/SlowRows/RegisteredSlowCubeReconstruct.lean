import QG.Scalar.Integration.SlowRows.RegisteredSlowShellCoefficient
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeRead
import QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph

/-! Reconstruction of the physical three-creation coefficient on owning cells. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson TensorTests Fields Fields.OccupiedSandwich

set_option autoImplicit false

/-- On an owning triple of half-open cells, the cosine series and all three
frame sums give precisely the physical coefficient projected onto the screens. -/
theorem slow_cube_reconstruct {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (cut : ShearCut) {k : ℕ} (hk : cut.first ≤ k) {I : Finset (WickVertexShellCell N)}
    (hF : ∀ t : WickVertexShellIndex I, Continuous (slowShellSymbol C c cut k t) ∧
      Summable fun n => ‖relativeEntry_wickShellCubeCoeff (slowShellSymbol C c cut k t) n‖)
    (z : Fin 3 → I) (q : WickVertexMomenta) (hi : Function.Injective (wickVertexMomenta q))
    (h : ∀ j, wickVertexMomenta q j ∈ (z j).val.region) (a : Spins 3) :
    (∑ b : Fin 3 → Option Bool, ∑ x : Spins 3, ∑' n,
      slowShellCoefficient C c cut k (z,b,x) n *
        slowShellComponent C (z,b,x) n (wickVertexMomenta q) a) =
      cubicLabCreation c cut k (wickVertexMomenta q) a := by
  let p := wickVertexMomenta q
  let d (j : Fin 3) : ℤ := (z j).val.1
  let i (j : Fin 3) := (z j).val.2
  let s (j : Fin 3) : ℝ := (2 : ℝ)^d j
  let t (_ : Fin 3) : ℝ := 1 / (N : ℝ)
  let f (j : Fin 3) (b : Option Bool) (x : Component) : ℂ :=
    wickVertexCubePatchFibre (C.patch (i j)) b ((s j)⁻¹ • p j) x
  let K (x : Spins 3) := cubicLabCreationRaw c cut k p x
  have hw (j : Fin 3) : 0 < s j * t j := by
    have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
    dsimp [s, t]
    positivity
  have hSeries (b : Fin 3 → Option Bool) (x : Spins 3) :
      (∑' n, slowShellCoefficient C c cut k (z,b,x) n * slowShellComponent C (z,b,x) n p a) =
        K x * ((∏ j, f j (b j) (x j)) * ∏ j, f j (b j) (a j)) := by
    obtain ⟨hCont, hSummable⟩ := hF (z,b,x)
    have hSum := (wickVertexCubeMode_reconstruct (fun j => C.patch (i j)) s t (fun j => (i j).val)
      b a q (slowShellSymbol C c cut k (z,b,x)) hCont hSummable hw h).tsum_eq
    change (∑' n, slowShellCoefficient C c cut k (z,b,x) n * slowShellComponent C (z,b,x) n p a) =
      slowCubeSymbol C c cut k d i b x
        (wickVertexCubeUnitCoordinates (fun j => s j * t j) (fun j => (i j).val) q) *
          ∏ j, f j (b j) (a j) at hSum
    rw [slow_cube_read C c cut hk d i b x q hi h] at hSum
    simpa only [K, f, s, p, mul_assoc] using hSum
  have hFrame (x : Spins 3) :
      (∑ b : Fin 3 → Option Bool, (∏ j, f j (b j) (x j)) * ∏ j, f j (b j) (a j)) =
        ∏ j, screenCoordinate (x j) (p j) (a j) := by
    simp only [← Finset.prod_mul_distrib]
    calc
      _ = ∏ j, ∑ b : Option Bool, f j b (x j) * f j b (a j) :=
        (Fintype.prod_sum (κ := fun _ : Fin 3 => Option Bool)
          (fun j b => f j b (x j) * f j b (a j))).symm
      _ = _ := Finset.prod_congr rfl fun j _ =>
        rareReturn_closingSingle_owningFrameResolution C (z j).val _ (h j) _ _
  simp only [cubicLabCreation, cubicProjectSpins]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ b : Fin 3 → Option Bool, K x * ((∏ j, f j (b j) (x j)) * ∏ j, f j (b j) (a j)) :=
      Finset.sum_congr rfl fun b _ => hSeries b x
    _ = _ := by rw [← Finset.mul_sum, hFrame]

end QG.Scalar.Integration.RegisteredSplitting
