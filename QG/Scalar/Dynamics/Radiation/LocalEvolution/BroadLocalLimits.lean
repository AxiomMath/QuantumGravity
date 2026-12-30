import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalTail
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCountCore
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGatePath

/-! Identification of both partial physical local flows on the finite-count core. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open scoped InnerProductSpace

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- Uniqueness of each partial local flow on the finite-count core. -/
private theorem broad_local_unique (F : NewtonLocalGroup c)
    {G : Spectrum completedHilbert} {V : ℝ → Unitary completedHilbert completedHilbert}
    (stone : Stone G V)
    (row : ∀ n v, finiteCount (base c) n v → Graph G.operator v (F.row n v)) (t : ℝ) :
    V t = F.flow t := by
  obtain ⟨E,hE,core⟩ := broad_count_graph_core c F.generator F.row F.nonneg fun n v hv =>
    ⟨(F.step n v hv).1,F.raises n v hv,(F.step n v hv).2⟩
  have agree {x y} (hxy : Graph F.generator.operator x y) :
      ∃ z, Graph G.operator x z ∧ ‖y-z‖ ≤ 0 := by
    have h := broad_gate_graph G F.generator core 1 1 (C := 0) le_rfl
      (fun u hu w hw => by
        obtain ⟨n,hn⟩ := (hE u).mp hu
        obtain rfl := graphUnique hw (F.step n u hn).1
        refine ⟨_,row n u hn,?_⟩
        simp) hxy
    simpa using h
  apply LinearIsometryEquiv.ext
  intro v
  have eq := broad_gate_exact G F.generator stone F.stone 1 v t
    (C := 0) (M := 0) (ε := 0) (fun _ _ _ _ h => by simpa using agree h)
    (by simp) (by simp)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using eq))).symm

/-- The rotation selected for the slab realizes the very same prefix
limits at all partial times, including the intermediate colour. -/
theorem broad_local_limits {F : Bool → NewtonLocalGroup c} (rot : NewtonLocalRotation Z F) :
    BroadLocalLimits Z F := by
  obtain ⟨U,Y,V,hU,hY,hV,_⟩ := Z.rotation
  obtain ⟨_,_,U',hU',limit⟩ := rot
  have eq : U' = U := by
    funext i j n
    exact ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u =>
      (hU' i j n u v).trans (hU i j n u v).symm
  subst U'
  obtain ⟨B,hB,step⟩ := newton_local_prefix Z U hU
  let w := Z.window
  let T := newtonLocalPrefix w U
  have hc := c.quantum
  have hWidth : 0 < 2*w.C₁+1 := by linarith [w.energy]
  refine ⟨U,Y,hU,hY,?_⟩
  intro b v
  let i : Fin 2 := if b then 1 else 0
  obtain ⟨G,hWave,hGraph⟩ := poleColour_windowGraph C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 completedSectors Z.start
    w.J w.stage w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
    (U i) (hU i) (Y i) (V i) (hY i) (hV i)
  have closed := newton_local_closure c w.d w.J i hWidth (T i)
    G hB hGraph (fun M j => (step i M j).2)
  have stone : Stone G (fun t => V i (-t*c.hbar)) := stoneOfGroup G fun t u => by
    rw [hWave,neg_mul,neg_neg,mul_div_cancel_right₀ _ hc.ne']
  have same := broad_local_unique (F b) stone fun n u hu => by
    obtain ⟨y,hy,hl,_⟩ := closed n u hu
    rwa [tendsto_nhds_unique (limit b n u hu) hl]
  have htime (t : ℝ) : (F b).flow (-t/c.hbar) = V i t := by
    rw [← same,neg_div,neg_neg,div_mul_cancel₀ _ hc.ne']
  simp_rw [htime]
  exact hV i v

end QG.Scalar.Dynamics.Radiation
