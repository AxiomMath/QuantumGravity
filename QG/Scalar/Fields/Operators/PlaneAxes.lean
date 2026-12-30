import QG.Scalar.Fields.Operators.PlaneColumns
import QG.Scalar.Fields.Operators.ShiftPlane
import QG.Canonical.InstalledSupply

/-! Intertwining on full Stone domains, with the two signed coordinate axes. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Approximation Oscillator Recognition Boson Canonical.InstalledSupply

variable {H K : Hilbert} {g s n : ℕ} {c : Constants} {x : Realized c}

def physicalPlane (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (w : Field x) {q p : Fin n → Amp} (h : Shift q p) :
    PlaneAction x.H n where
  W z := w.W (planeAmp q p z)
  zero := planeW_zero a S b hx w q p
  cont := planeW_continuous a S b hx w h
  mul := planeW_weyl a S b hx w h

def ordinaryPlane (S : Sectors H) {q p : Fin n → Amp} (h : Shift q p) : PlaneAction H n where
  W z := S.displacement (planeAmp q p z)
  zero v := by rw [planeAmp_zero, S.displacement_zero]
  cont v := continuous_iff_continuousAt.mpr fun z =>
    S.displacement_tendsto (planeAmp_valid h) (planeAmp_valid h z)
      ((planeAmp_lp_continuous h).tendsto z) v
  mul z y v := by
    rw [S.displacement_mul (planeAmp_valid h z) (planeAmp_valid h y),
      planeAmp_phase h, planeAmp_add]

namespace PlaneAction

variable (A : PlaneAction H (g+s)) (B : Resolution g s) (U : K.E ≃ₗᵢ[ℂ] Osc (g+s))

theorem copy_graph (ht : Total (ket one_pos B U)) (v : A.spectator.E)
    (z : Label) {D : Spectrum H} (hD : Stone D fun t => A.W (point B (t • z)))
    {f y : K.E} (hg : Graph (fields one_pos B U z).operator f y) :
    Graph D.operator (A.copy B U v f) (A.copy B U v y) := by
  have hd := ((fields_stone one_pos B U z).2 f y).mpr hg
  have ht' := ((A.copy B U v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  apply (hD.2 _ _).mp
  change HasDerivAt (fun t => A.copy B U v (disp one_pos B U (t • z) f))
    (A.copy B U v (Complex.I • y)) 0 at ht'
  simp_rw [A.intertwine B U ht, map_smul] at ht'
  exact ht'

private theorem single_scale (i : Fin n) (t : ℝ) :
    t • EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single i t := by
  ext j
  simp [PiLp.single_apply]

theorem point_q_axis (i : Fin (g+s)) (t : ℝ) :
    point B (t • axisKick B i) = WithLp.toLp 2 (EuclideanSpace.single i t, 0) := by
  simp [point, axisKick, kick_projection, single_scale]

theorem point_p_axis (i : Fin (g+s)) (t : ℝ) :
    point B (t • phaseTurn (axisKick B i)) = WithLp.toLp 2 (0, EuclideanSpace.single i t) := by
  simp [point, phaseTurn, axisKick, kick_projection, single_scale]

end PlaneAction

end QG.Scalar.Fields
