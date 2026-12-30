import QG.Scalar.Fields.Probes.Moments.ResponseMomentError
import QG.Spectral.Core
import QG.Boson.Removal.Transfer

/-! The incoming moment graph is retained under the ordinary energy cut. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral

variable {H : Hilbert}

private def responseMomentMultiplier (d : ℕ) (r : ℝ) : ℂ := (Real.sqrt ((1 + r)^d) : ℝ)

private theorem responseMomentMultiplier_measurable (d : ℕ) :
    Measurable (responseMomentMultiplier d) := by
  unfold responseMomentMultiplier
  fun_prop

private theorem response_moment_graph_spectral (S : Sectors H) (d : ℕ) (v y : H.E) :
    ResponseMomentGraph S d v y ↔
      Graph ((responseMomentObservable.spectral S).mult (responseMomentMultiplier d)) v y :=
  (responseMomentObservable.spectral_graph S (responseMomentMultiplier_measurable d) v y).symm

/-- The cut first-energy inverse supplies a bounded incoming moment value. -/
theorem response_moment_after_energy_inverse (S : Sectors H) {hbar : ℝ} (hh : 0 < hbar) :
    ∃ M : Op H, ∀ z,
      ResponseMomentGraph S 2 (Removal.graphInverse (S.fock hbar).energy 1 z) (M z) := by
  let E := (S.fock hbar).energy
  let G := Removal.graphInverse E 1
  let L := (responseMomentObservable.spectral S).mult (responseMomentMultiplier 2)
  let B := Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / hbar)) ^ (2 : ℕ))
  have hex (z : H.E) : ∃ y, Graph L (G z) y ∧ ‖y‖ ≤ B * ‖z‖ := by
    have hz : Graph (E.power ((2 : ℝ) / 2)) (G z) z := by
      rw [show (2 : ℝ) / 2 = ((1 : ℕ) : ℝ) by norm_num]
      exact (Removal.graphInverse_iff (S.energyScale hh).nonnegative 1 _ _).mpr rfl
    obtain ⟨y, hy, hb⟩ := response_momentGraph_of_energy S hh 2 hz
    exact ⟨y, (response_moment_graph_spectral S 2 _ _).mp hy, hb⟩
  choose y hy hb using hex
  let F : H.E →ₗ[ℂ] H.E :=
    { toFun := y
      map_add' := fun a b => by
        apply graphUnique (hy (a + b))
        rw [map_add]
        exact graphMem.mpr (L.graph.add_mem (graphMem.mp (hy a)) (graphMem.mp (hy b)))
      map_smul' := fun r a => by
        apply graphUnique (hy (r • a))
        rw [map_smul]
        exact graphMem.mpr (L.graph.smul_mem r (graphMem.mp (hy a))) }
  exact ⟨F.mkContinuous B hb, fun z => (response_moment_graph_spectral S 2 _ _).mpr (hy z)⟩

/-- The ordinary cut energy projection restricts both sides of the same
    clipped incoming moment graph. -/
theorem response_moment_energy_projection (S : Sectors H) {hbar : ℝ} {d : ℕ}
    {A : Set ℝ} (hA : MeasurableSet A) {v y : H.E} (hy : ResponseMomentGraph S d v y) :
    ResponseMomentGraph S d ((S.fock hbar).energy.P A v) ((S.fock hbar).energy.P A y) := by
  let E := (S.fock hbar).energy
  have hproj (u : H.E) : ∀ n, ∀ᵐ k ∂volume,
      S.wave n (E.P A u) k = ind A (freeTotal hbar k).1 • S.wave n u k := by
    rw [← boundedInd E hA]
    exact (S.energy_graph (indBB hA).1 _ _).mp (graphBounded E (indBB hA) u)
  intro n
  filter_upwards [hproj v n, hproj y n, hy n] with k hv hz h
  rw [hv, hz, h, smul_comm (ind A (freeTotal hbar k).1) _ _]

end QG.Scalar.Fields
