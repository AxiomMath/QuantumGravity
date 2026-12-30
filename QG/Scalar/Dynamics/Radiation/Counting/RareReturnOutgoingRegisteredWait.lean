import QG.Scalar.Dynamics.Radiation.Counting.SharpMarkedHighWait
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowWait
import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix

/-! The full installed first wait on the bounded-count radiation frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {collision : CollisionData}

private theorem outgoing_signed_wait_sum {x : Realized c}
    (E : Spectrum x.H) (U D : Unitary x.H x.H)
    (t : ℝ) (m : ℕ) {u u₀ u₁ : x.H.E} (hs : u₀+u₁ = u)
    {f₀ f₁ : ℝ → x.H.E} (h₀ : Continuous f₀) (h₁ : Continuous f₁)
    {C₀ C₁ : ℝ}
    (hLow : E.graphBound m
      (D (x.F.free t (U u₀) - U (x.F.free t u₀)) -
        ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • f₀ σ)) C₀)
    (hHigh : E.graphBound m
      (D (x.F.free t (U u₁) - U (x.F.free t u₁)) -
        ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • f₁ σ)) C₁) :
    E.graphBound m (D (x.F.free t (U u) - U (x.F.free t u)) -
      ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • (f₀ σ + f₁ σ))) (C₀+C₁) := by
  let gap (v : x.H.E) := D (x.F.free t (U v) - U (x.F.free t v))
  have hGap : gap u = gap u₀ + gap u₁ := by
    calc
      _ = gap (u₀+u₁) := congrArg gap hs.symm
      _ = _ := by simp only [gap,map_add,map_sub]; abel
  change E.graphBound m (gap u -
    ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • (f₀ σ + f₁ σ))) _
  have hI₀ : IntervalIntegrable (fun σ => (-t/c.hbar) • (Complex.I • f₀ σ)) volume 0 1 :=
    ((h₀.const_smul Complex.I).const_smul (-t/c.hbar)).intervalIntegrable 0 1
  have hI₁ : IntervalIntegrable (fun σ => (-t/c.hbar) • (Complex.I • f₁ σ)) volume 0 1 :=
    ((h₁.const_smul Complex.I).const_smul (-t/c.hbar)).intervalIntegrable 0 1
  let a := ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • f₀ σ)
  let b := ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • f₁ σ)
  have hIntegral : (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • (f₀ σ + f₁ σ))) = a+b := by
    simpa only [smul_add] using intervalIntegral.integral_add hI₀ hI₁
  rw [hGap, hIntegral]
  change E.graphBound m (gap u₀ + gap u₁ - (a+b)) _
  rw [show gap u₀ + gap u₁ - (a+b) = (gap u₀-a)+(gap u₁-b) by abel]
  exact outgoing_graph_add E hLow hHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The installed first wait has the two inner-colour commutators and
the strict lower radial defect as its signed source. The outer action
appears on the fixed low branch. The error after inverse dilation is
rapid in every fixed nonnegative integer ordinary energy graph. -/
theorem rareReturn_outgoing_registered_wait
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c))
    (hRadial : F.radial = factor selection.core rb)
    (hOrders : QG.Scalar.Integration.RegisteredProductOrders F)
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hStart : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : F.regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {η loss J₀ : ℝ}
    (hη : 0 < η) (hη₁ : η < 1/2) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hJ : 0 < J₀) (hSquare : RareReturnPrefixSquareFixation F J₀)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let E := x.F.energy
    let U := x.J.trans x.energyMap
    let Z₀ : Unitary x.H x.H := Z.map
    let Q₀ : Unitary x.H x.H := Uo
    let radial := rareReturnRegisteredRadial selection rb F hRadial plan o
    ∃ d > (0 : ℝ), ∃ b₀ > (0 : ℝ), b₀ < c.mass*radial.M.B ∧
      (∀ v, boundedEnergy x d v → factors.placement (factors.binding
        (factors.clockRotation.symm (factors.occupied (factors.emission v)))) = v) ∧
      (∀ v, boundedEnergy x b₀ v → Q₀ v = v) ∧
      ∀ m₀ j : ℕ, ∃ K₀ ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
        E.P (Iic (R*(L n)^η)) w = w → ∀ T : ℝ,
        let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
        let u₀ := E.P (Iic d) u
        let u₁ := E.P (Ioi d) u
        let t := L n*T
        let D := (x.F.scaling (L n)).symm
        let G := coarseFreeEnergy x (c.mass*radial.M.B/32)
        let Y := radial.low.apply
        ∃ y₀ y₁ : x.H.E, Graph E.operator u₀ y₀ ∧ Graph E.operator u₁ y₁ ∧
          ∃ z₀ z₁ : ℝ → x.H.E, Continuous z₀ ∧ Continuous z₁ ∧
            (∀ σ, Graph E.operator (Z₀ (x.F.free (t*σ) u₀)) (z₀ σ)) ∧
            (∀ σ, Graph E.operator (Z₀ (x.F.free (t*σ) u₁)) (z₁ σ)) ∧
            let v₀ (σ : ℝ) := E.P (Iic b₀) (Z₀ (x.F.free (t*σ) u₀))
            let k (σ : ℝ) := Y.symm (G (Y (v₀ σ))) - G (v₀ σ)
            let source (σ : ℝ) := D (x.F.free (t-t*σ) (factors.radial
              (Q₀ (z₀ σ - Z₀ (x.F.free (t*σ) y₀)) +
                k σ + (z₁ σ - Z₀ (x.F.free (t*σ) y₁)))))
            Continuous source ∧ E.graphBound m₀
              (D (x.F.free t (U u) - U (x.F.free t u)) -
                ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ))
              ((|T|/c.hbar)*(K₀/(L n)^j*‖w‖)) := by
  intro ops x factors E U Z₀ Q₀ radial
  have hMass : 0 < c.mass := planck_pos c
  have hEdge : 0 < c.mass*radial.M.B := radial.low.shifts.small.1
  let b₀ := min (c.mass/2) (c.mass*radial.M.B/2)
  have hb₀ : 0 < b₀ := lt_min (half_pos hMass) (half_pos hEdge)
  have hbEdge : b₀ < c.mass*radial.M.B := (min_le_right _ _).trans_lt (half_lt_self hEdge)
  have hbMass : b₀ < c.mass := (min_le_left _ _).trans_lt (half_lt_self hMass)
  obtain ⟨dMax,hMax,hPrefix⟩ := rareReturn_outgoing_selected_prefix_low_energy F hJ hSquare
  have hOuterLow : ∀ v, boundedEnergy x b₀ v → Q₀ v = v :=
    rareReturn_outgoing_outer_fixes_low_energy (x := x) completedSectors rfl Uo hOuter hbMass
  have hAssigned : Assigned x factors := (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  have hReg' : factors.regular = Z₀.trans Q₀ := hReg
  have hR : GraphControl E factors.radial := F.radial.forward
  have hPrefix' : ∀ v, boundedEnergy x dMax v →
      factors.placement (factors.binding (factors.clockRotation.symm
        (factors.occupied (factors.emission v)))) = v := hPrefix
  have hO : GraphControl E Q₀ := by
    have hEq : Z.map.symm.trans F.regular.map = Uo := by
      rw [hReg]
      ext v
      change Uo (Z.map (Z.map.symm v)) = Uo v
      rw [Z.map.apply_symm_apply]
    change GraphControl E Uo
    rw [← hEq]
    exact graphControl_trans Z.backward F.regular.forward
  obtain ⟨d,hd,_,hdMax,hLow⟩ := rareReturn_outgoing_low_wait (x := x) (factors := factors)
    K ramp hρ hρ₀ hρ₁ windows hStart hCap completedSectors rfl Z₀ Q₀ hZ hReg' hAssigned hO hR radial
    hb₀ hMax hbEdge hPrefix' hOuterLow A hf hη hη₁
  refine ⟨d,hd,b₀,hb₀,hbEdge,fun v hv => hPrefix' v (boundedEnergy_mono hdMax hv),hOuterLow,?_⟩
  intro m₀ j
  obtain ⟨K₁,hK₁,hLow⟩ := hLow m₀ j
  obtain ⟨K₂,hK₂,hHigh⟩ := rareReturn_outgoing_marked_high_wait selection rb F
    hRadial hOrders plan o K ramp windows hStart Z Uo hZ hReg hOuter
    A hf hd hη hη₁ hLoss hLoss₁ hJ hSquare L β hL hβ m₀ j
  refine ⟨K₁+K₂,add_nonneg hK₁ hK₂,?_⟩
  filter_upwards [hL.eventually hLow,hHigh] with n hLow hHigh
  intro R hR hRup w hw T u u₀ u₁ t D G Y
  obtain ⟨y₀,hy₀,z₀,hz₀,hz₀G,hLowCont,hLowG⟩ := hLow R hR hRup (β n) T w hw
  obtain ⟨y₁,hy₁,z₁,hz₁,hz₁G,hHighCont,hHighG⟩ := hHigh R hR hRup w hw T
  refine ⟨y₀,y₁,hy₀,hy₁,z₀,z₁,hz₀,hz₁,hz₀G,hz₁G,?_⟩
  intro v₀ k source
  let f₀ (σ : ℝ) := D (x.F.free (t-t*σ) (factors.radial
    (Q₀ (z₀ σ - Z₀ (x.F.free (t*σ) y₀)) + k σ)))
  let f₁ (σ : ℝ) := D (x.F.free (t-t*σ) (factors.radial (z₁ σ - Z₀ (x.F.free (t*σ) y₁))))
  have hSource : ∀ σ, source σ = f₀ σ + f₁ σ := by
    intro σ
    dsimp only [source, f₀, f₁]
    simp only [map_add]
  have hSum : u₀ + u₁ = u := by
    change x.F.energy.P (Iic d) u + x.F.energy.P (Ioi d) u = u
    simpa only [compl_Iic] using response_projection_complement (x := x) (Iic d) measurableSet_Iic u
  have hf₀ : Continuous f₀ := hLowCont
  have hf₁ : Continuous f₁ := hHighCont
  change Continuous source ∧ E.graphBound m₀
    (D (x.F.free t (U u) - U (x.F.free t u)) -
      ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)) _
  rw [funext hSource]
  refine ⟨hf₀.add hf₁, ?_⟩
  have hPrice : (|T|/c.hbar)*((K₁+K₂)/(L n)^j*‖w‖) =
      (|T|/c.hbar)*(K₁/(L n)^j*‖w‖) + (|T|/c.hbar)*(K₂/(L n)^j*‖w‖) := by ring
  rw [hPrice]
  exact outgoing_signed_wait_sum E U D t m₀ hSum hf₀ hf₁ hLowG hHighG

end QG.Scalar.Dynamics.Radiation
