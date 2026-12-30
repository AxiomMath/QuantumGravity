import QG.Approximation.GramKernels.AxisCreation
import QG.Approximation.GramKernels.MovingSites

/-! Use one reference resolution on a rectangle. Pull each moving label back by its exact two projected coordinates. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

variable {j : ℕ}

def writeSlice (F : Resolution g s) (q : Coord (g+s)) : Slice := ∑ i, q i • F.frame i

theorem project_written (F : Resolution g s) (q : Coord (g+s)) :
    F.project (writeSlice F q) = q := by
  change projector F (∑ i, q i • F.frame i) = q
  rw [map_sum]
  simp only [map_smul,show ∀ i, projector F (F.frame i) = EuclideanSpace.single i 1
    from kick_projection F]
  ext i
  simp [Pi.single_apply]

theorem write_continuous (F : Resolution g s) : Continuous (writeSlice F) :=
  continuous_finsetSum _ fun i _ => (PiLp.continuous_apply _ _ i).smul continuous_const

def reread (F B : Resolution g s) (z : Label) : Label :=
  (writeSlice F (B.project z.1),writeSlice F (B.project z.2))

theorem project_reread (F B : Resolution g s) (z : Label) :
    F.project (reread F B z).1 = B.project z.1 ∧
    F.project (reread F B z).2 = B.project z.2 :=
  ⟨project_written ..,project_written ..⟩

theorem same_move (hh : 0 < h) (F B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (z : Label) : disp hh F U (reread F B z) = disp hh B U z := by
  rw [disp,disp,(project_reread F B z).1,(project_reread F B z).2]

theorem same_field (hh : 0 < h) (F B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (z : Label) : (fields hh F U (reread F B z)).operator = (fields hh B U z).operator := by
  apply Recognition.graphExt
  intro x y
  rw [← (fields_stone hh F U _).2 x y,← (fields_stone hh B U _).2 x y]
  simp only [disp,Prod.smul_fst,Prod.smul_snd,project_smul,(project_reread F B z).1,
    (project_reread F B z).2]

theorem projection_continuous (P : WeightedAxes) (A : Counts) (u : Slice) :
    Continuous (fun θ : Box j j => (P.frameAt A.g A.s θ).project u) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (A.g+A.s) => ℝ)).comp
    (continuous_pi (f := fun θ => (P.frameAt A.g A.s θ).project u) fun i => ?_)
  change Continuous (fun θ : Box j j => flat ((P.frameAt A.g A.s θ).frame i) u)
  simp only [WeightedAxes.frameAt,WeightedAxes.frame,ShapeAction.frame_eq]
  have hc : Continuous (fun θ : Box j j =>
      P.direction.action.change (boxParameters θ) (splitFrame P.modes A.g A.s i)) :=
    ((P.direction.action.continuous_tensor j _).comp continuous_fst).prodMk
      ((P.direction.action.continuous_scalar j _).comp continuous_snd)
  exact continuous_flat.comp (hc.prodMk continuous_const)

theorem reread_continuous (P : WeightedAxes) (A : Counts) (F : Resolution A.g A.s) (z : Label) :
    Continuous fun θ : Box j j => reread F (P.basis (A.box θ)) z :=
  ((write_continuous F).comp (projection_continuous P A z.1)).prodMk
    ((write_continuous F).comp (projection_continuous P A z.2))

end QG.Approximation
