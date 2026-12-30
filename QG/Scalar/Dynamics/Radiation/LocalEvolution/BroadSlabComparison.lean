import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInstalledRestore
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadSlabRestore
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadGateForm
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGateEvolution

/-! Comparison on overlapping installed intervals without an exterior occupation bound. -/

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

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open scoped InnerProductSpace
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

/-- A uniform core estimate on the two graph outputs. Testing the
commutator at one count above the input includes both outputs. -/
private theorem broad_slab_core
    {s : Schedule} {first : ℕ} {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert}
    {near T : ℕ → Op completedHilbert} {M d : ℝ} {A B : Set ℝ}
    (D : Interval c s visible first stage K near T M A)
    (F : Interval c s visible first stage K near T M B) (hd : 0 < d)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (agree : newtonColourBand d 4 ∩ A = newtonColourBand d 4 ∩ B)
    (H : ℕ → completedHilbert.E → completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := broadGate c d (13/4) (15/4)
    let P := E.P (newtonColourBand d 3)
    let X := fun n v => E.P A (H n (E.P A v))
    let Y := fun n v => E.P B (H n (E.P B v))
    (∀ n v, v ∈ collisionCore (base c) → finiteCount (base c) n v →
      Graph D.generator.operator v (X n v) ∧ Graph F.generator.operator v (Y n v)) →
    (∀ n p, p ∈ Icc (0:ℝ) 10 → ∀ v, finiteCount (base c) n v →
      E.P (newtonColourBand d p) v = v →
      E.P (newtonColourBand d (p+3/16)) (H n v) = H n v) →
    (∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
      ‖⟪x,G (X n y) - X n (G y)⟫_ℂ‖ ≤ d^32*‖x‖*‖y‖) →
    ∀ v : completedHilbert.E, v ∈ collisionCore (base c) → ∀ y, Graph D.generator.operator v y →
      ∃ z, Graph F.generator.operator (G v) z ∧ ‖G y-z‖ ≤ d^32*‖v-P v‖ := by
  intro E G P X Y read transfer form
  obtain ⟨_,_,comm,count,_,_⟩ := broad_gate c (α := 13/4) (β := 15/4) hd
    (by norm_num) (by norm_num) (by norm_num)
  have step (u : completedHilbert.E) (hu : u ∈ collisionCore (base c))
      (y : completedHilbert.E) (hy : Graph D.generator.operator u y) :
      ∃ z, Graph F.generator.operator (G u) z ∧ ‖G y-z‖ ≤ d^32*‖u‖ ∧
        (P u = u → G y = z) := by
    obtain ⟨n,e,huE,huN⟩ := id hu
    have hG : G u ∈ collisionCore (base c) := by
      refine ⟨n,e,?_,count n u huN⟩
      exact (DFunLike.congr_fun (comm (Iic e) measurableSet_Iic).eq.symm u).trans
        (congrArg G huE)
    obtain ⟨y',hy',hyN,_⟩ := D.step n u hu huN
    obtain ⟨z,hz,hzN,_⟩ := F.step n (G u) hG (count n u huN)
    rw [← graphUnique hy hy'] at hyN
    let w := G y - z
    have hw : finiteCount (base c) (n+1) w := by
      let cut : Op completedHilbert := (base c).F.number.P (Iic ((n+1:ℕ):ℝ))
      have hgy : cut (G y) = G y := count (n+1) y hyN
      change cut (G y-z) = G y-z
      rw [map_sub,hgy,show cut z = z from hzN]
    have hn := finiteCount_mono (Nat.le_succ n) huN
    have hx : X (n+1) u = y := graphUnique (read _ _ hu hn).1 hy
    have hY : Y (n+1) (G u) = z := graphUnique (read _ _ hG (count _ _ hn)).2 hz
    obtain ⟨same,onBand⟩ := broad_gate_agreement c hd hA hB agree (H (n+1)) (n+1)
      (transfer (n+1)) u hn
    have hs : X (n+1) (G u) = z := same.symm.trans hY
    refine ⟨z,hz,?_,fun h => (congrArg G hx.symm).trans ((onBand h).trans hY)⟩
    have h := form (n+1) w u hw hn
    rw [hx,hs] at h
    change ‖⟪w,w⟫_ℂ‖ ≤ _ at h
    rw [inner_self_eq_norm_sq_to_K,mul_right_comm] at h
    change ‖w‖ ≤ _
    rcases (norm_nonneg w).eq_or_lt with h₀ | h₀
    · exact h₀.symm.trans_le (by positivity)
    · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) h₀
  intro v hv y hy
  obtain ⟨n,_,_,hn⟩ := id hv
  have hI : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hpN : finiteCount (base c) n (P v) := outer_energy_project_finiteCount hI hn
  have hp : P v ∈ collisionCore (base c) :=
    ⟨n,d+3*(d/1000),outer_projection_of_subset E hI measurableSet_Iic Icc_subset_Iic_self v,hpN⟩
  obtain ⟨a,ha,_⟩ := D.step n (P v) hp hpN
  obtain ⟨b,hb,_,hFix⟩ := step (P v) hp a ha
  obtain ⟨z,hz,hPrice,_⟩ := step (v-P v) ((collisionCoreSubmodule (base c)).sub_mem hv hp)
    (y-a) (graphSub hy ha)
  have eq := hFix (outer_projection_of_subset E hI hI Subset.rfl v)
  refine ⟨z+b,?_,?_⟩
  · have hsum : Graph F.generator.operator (G (v-P v) + G (P v)) (z+b) :=
      graphMem.mpr (F.generator.operator.graph.add_mem (graphMem.mp hz) (graphMem.mp hb))
    rwa [map_sub,sub_add_cancel] at hsum
  · rw [map_sub,eq] at hPrice
    rwa [add_comm z b,← sub_sub]

/-- The shell cutoff, both colours and both interval choices are
uniform after the physical data and requested power are fixed. -/
theorem broad_slab_comparison (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
      (∀ j, NewtonPositionTransfer c j (near j) 1) →
    let stage := fun i => W.stage (r i)
    ∀ p : ℕ, ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool)
      {T : Bool → ℕ → Op completedHilbert} {B M : ℝ}
      {V : Unitary completedHilbert completedHilbert},
      FromRows c s visible first stage Y.K (Y.A t) near T B M V →
      NewtonColourRows c s visible first stage (Y.K b) near (T b) d →
      BroadSlabComparison c s visible first stage (Y.K b) near (T b) (2*B) d (d^p)⁻¹ := by
  filter_upwards [broad_gate_form c C] with j₀ comm
  intro W η Z visible Ec δ a Y hδ ha hW s first near pos hWidth stage p
  filter_upwards [comm Z Y hδ ha hW s pos,broad_series_transfer Y s pos hWidth,
    broad_gate_evolution c p,eventually_gt_atTop (0:ℝ)]
    with d form transfer evolve hd t b T B M V install rows A A' D F hA hA' hSub agree
  apply evolve D F.generator F.stone (rows.form hd D hA hSub)
  intro v y hv
  let G := broadGate c d (13/4) (15/4)
  let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 3)
  refine broad_gate_graph F.generator D.generator (E := collisionCoreSubmodule (base c))
    D.core G P (by positivity : 0 ≤ d^32) ?_ hv
  refine broad_slab_core D F hd hA hA' agree
    (newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near)
    ?_ (transfer t b stage) (fun n => form t b n hA hSub)
  rintro n x ⟨_,e,he,_⟩ hn
  exact ⟨broad_series_graph install pos b hA D he hn,broad_series_graph install pos b hA' F he hn⟩

end QG.Scalar.Dynamics.Radiation
