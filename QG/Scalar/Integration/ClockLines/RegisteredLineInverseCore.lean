import QG.Scalar.Integration.ClockLines.RegisteredLineInverseMinimum

/-! Isometric symmetries of the first moment on a root core preserve the first
inverse power. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

set_option autoImplicit false

variable {H : Hilbert}

/-- A root-core symmetry preserving the first moment commutes with the
bounded inverse of the shifted energy. -/
theorem lineInverseCore_commute (C : Spectrum H) (hC : C.nonnegative)
    (D : Set H.E) (hD : D ⊆ C.root.domain)
    (hcore : ∀ v : C.root.domain, ∃ u : ℕ → C.root.domain,
      (∀ i, (u i : H.E) ∈ D) ∧ Tendsto (fun i => (u i : H.E)) atTop (𝓝 (v : H.E)) ∧
        Tendsto (fun i => C.root (u i)) atTop (𝓝 (C.root v)))
    (T : H.E → H.E) (hT : Isometry T) (himage : T '' D = D)
    (heq : ∀ u ∈ D, rawMean C (T u) = rawMean C u) :
    Function.Commute T (inversePower C 1) := by
  let F (v u : H.E) := ‖u - v‖ ^ 2 + rawMean C u
  let R (v : H.E) : C.root.domain := ⟨inversePower C 1 v, lineInverse_root C hC v⟩
  have hMinimum (v : H.E) (u : C.root.domain) :
      F v (R v) + ‖(u : H.E) - (R v : H.E)‖ ^ 2 ≤ F v u := by
    have h := lineInverse_minimum C hC v u
    change F v u = F v (R v) + ‖(u : H.E) - (R v : H.E)‖ ^ 2 + ‖C.root (u - R v)‖ ^ 2 at h
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hSymmetry (v u : H.E) (hu : u ∈ D) : F (T v) (T u) = F v u := by
    dsimp only [F]
    rw [← dist_eq_norm, hT.dist_eq, dist_eq_norm, heq u hu]
  have hLimit (v : H.E) {w : C.root.domain} {u : ℕ → C.root.domain}
      (hIn : Tendsto (fun i => (u i : H.E)) atTop (𝓝 (w : H.E)))
      (hRoot : Tendsto (fun i => C.root (u i)) atTop (𝓝 (C.root w))) :
      Tendsto (fun i => F v (u i)) atTop (𝓝 (F v w)) := by
    have hMean (a : C.root.domain) : rawMean C (a : H.E) = ‖C.root a‖ ^ 2 :=
      (rootMoment hC (show Graph C.root (a : H.E) (C.root a) from ⟨a.property, rfl⟩)).symm
    simp only [F, hMean]
    exact ((hIn.sub tendsto_const_nhds).norm.pow 2).add (hRoot.norm.pow 2)
  intro v
  let z := R v
  let w := R (T v)
  obtain ⟨u, hu, huIn, huRoot⟩ := hcore z
  obtain ⟨a, ha, haIn, haRoot⟩ := hcore w
  have hBackward : F v z ≤ F (T v) w := by
    apply ge_of_tendsto (hLimit (T v) haIn haRoot)
    exact Eventually.of_forall fun i => by
      have hPreimage : (a i : H.E) ∈ T '' D := himage.symm ▸ ha i
      obtain ⟨b, hb, hba⟩ := hPreimage
      calc
        F v z ≤ F v z + ‖b - (z : H.E)‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ F v b := hMinimum v ⟨b, hD hb⟩
        _ = F (T v) (a i) := (hSymmetry v b hb).symm.trans (congrArg (F (T v)) hba)
  have hForward : F (T v) w + ‖T z - (w : H.E)‖ ^ 2 ≤ F v z := by
    have hTransport := (hT.continuous.tendsto (z : H.E)).comp huIn
    have hDistance := (hTransport.sub (tendsto_const_nhds (x := (w : H.E)))).norm.pow 2
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add hDistance) (hLimit v huIn huRoot)
    exact Eventually.of_forall fun i => by
      have hMem : T (u i) ∈ D := by
        rw [← himage]
        exact ⟨u i, hu i, rfl⟩
      change F (T v) w + ‖T (u i) - (w : H.E)‖ ^ 2 ≤ F v (u i)
      rw [← hSymmetry v (u i) (hu i)]
      exact hMinimum (T v) ⟨T (u i), hD hMem⟩
  have hZero : ‖T z - (w : H.E)‖ ^ 2 ≤ 0 := by linarith only [hForward, hBackward]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hZero (sq_nonneg _))))

end QG.Scalar.Integration.RegisteredClockBlocks
