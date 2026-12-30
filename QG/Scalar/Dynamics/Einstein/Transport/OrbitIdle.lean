import QG.Scalar.Dynamics.Einstein.Transport.OrbitSuccessor

/-! The successor of a completed marked history repeats the preceding cut. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (energyData_zero tangentId tangentBound_id)
open private physicalWait_zero from QG.Scalar.Fields.Reconstruction.SourceFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Beyond the last wait, the kick vanishes, the particle flight is the
identity, and the previous fit, cut and reading supply the next exit. -/
theorem orbit_idle_successor {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {T : History → Tangent} {f : Factors x} {A : Shear c} {S : Sectors x.H}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {h : ℕ → History} {i : ℕ} {y p : ℕ → Amp}
    {V : ℕ → Tangent} (hL : Tendsto L atTop atTop) (hi : ∀ n, (h n).length ≤ i)
    (hy : OrbitFit c L y (fun n => Canonical.follow e ((h n).take i)))
    (hCut : RegularCut f A S hl y p V)
    (hRead : TerminalOrbit e f S L (fun n => (h n).take i) p) :
    OrbitSuccessor e T f A S hl h i
      (fun n => y n + energyData c ((h n)[i]?.getD (0, 0)).1) y := by
  have hKick : (fun n => y n + energyData c ((h n)[i]?.getD (0, 0)).1) = y := by
    funext n
    rw [List.getElem?_eq_none (hi n), Option.getD_none, energyData_zero, add_zero]
  have hWait (n : ℕ) : waitTime (h n) i = 0 := by
    simp only [waitTime, List.getElem?_eq_none (hi n), Option.getD_none]
  have hPrefix (n : ℕ) : (h n).take (i + 1) = (h n).take i := by
    rw [List.take_of_length_le ((hi n).trans (Nat.le_succ i)), List.take_of_length_le (hi n)]
  rw [hKick]
  unfold OrbitSuccessor
  simp only [hPrefix]
  refine ⟨hy, p, V, hCut, ?_, hRead⟩
  refine ⟨p, V, fun _ => tangentId, hCut, ?_, ⟨1, Eventually.of_forall fun _ => tangentBound_id⟩, ?_⟩
  · have hFlight : (fun n => particleFlight f S (L n) (waitTime (h n) i) (p n) (p n)) =
        (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
      funext n
      apply LinearIsometryEquiv.ext
      intro v
      simp only [particleFlight, hWait n, mul_zero, LinearIsometryEquiv.trans_apply, physicalWait_zero,
        LinearIsometryEquiv.symm_apply_apply]
      rfl
    rw [hFlight]
    exact CutExpansion.exact (fun _ _ _ _ _ => rfl) (fun _ hv => hv) (fun _ hv => hv) hL
  · intro g _
    simp only [tangentId, id_eq, suffixLabel, hPrefix, sub_self, normAmp_zero]
    exact tendsto_const_nhds

end QG.Scalar.Dynamics.Einstein
