import QG.Scalar.Fields.Probes.Moments.ResponseAssignedWait
import QG.Scalar.Scattering.LowerClock.LowerClockEnergySupport
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import QG.Scalar.Scattering.Radial.RadialProductEnds

/-! Free and lower-clock transport along the exact assigned wait. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral QG.Scalar.Scattering
open QG.Canonical.LowerClock (low gate)
open private boundedAdd from QG.Spectral.Continuous
open private power_graph_of_projection bandSymbol_bound from QG.Scalar.Scattering.Delay.DelayGraphLimits
open private norm_le_energyPower from QG.Scalar.Scattering.LowerClock.LowerClockEnergySupport
open private graph_add free_cancel times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c}

private theorem response_projection_complement (S : Set ℝ) (hS : MeasurableSet S) (v : x.H.E) :
    x.F.energy.P S v + x.F.energy.P Sᶜ v = v := by
  have h : ind S + ind Sᶜ = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ∈ S <;> simp [ind, he]
  rw [← boundedInd x.F.energy hS, ← boundedInd x.F.energy hS.compl,
    ← boundedAdd _ (indBB hS) (indBB hS.compl), h, boundedOne]

private theorem response_lower_displacement_of_fixes (B : ℝ) (U : Unitary x.H x.H)
    (hU : ∀ v, U (x.F.energy.P (Ioo 0 B)ᶜ v) = x.F.energy.P (Ioo 0 B)ᶜ v)
    (v : x.H.E) :
    low x B (U v - v) = U v - v := by
  let S := Ioo (0 : ℝ) B
  let P := x.F.energy.P Sᶜ
  let d := U v - v
  have hP : P.adjoint = P := x.F.energy.symm _ measurableSet_Ioo.compl
  have hQ : P * P = P := by
    rw [← x.F.energy.inter _ _ measurableSet_Ioo.compl measurableSet_Ioo.compl, inter_self]
  have hinner : ⟪P d, d⟫_ℂ = 0 := by
    change ⟪P d, U v - v⟫_ℂ = 0
    rw [inner_sub_right, ← hU d, U.inner_map_map, hU d, sub_self]
  have hPd : P (P d) = P d := DFunLike.congr_fun hQ d
  have hp : P d = 0 := by
    have he : ⟪P d, P d⟫_ℂ = 0 := by
      rw [← P.adjoint_inner_left, hP, hPd, hinner]
    exact inner_self_eq_zero.mp he
  have hs := response_projection_complement (x := x) S measurableSet_Ioo d
  change x.F.energy.P S d = d
  simpa only [show x.F.energy.P Sᶜ d = P d from rfl, hp, add_zero] using hs

/-- A lower clock displacement supported in `(0,B)` transports the
physical free-energy cap `R` to `max R B`. -/
theorem response_lower_boundedEnergy (B : ℝ) (U : Unitary x.H x.H)
    (hU : ∀ v, low x B (U v - v) = U v - v)
    {R : ℝ} {v : x.H.E} (hv : boundedEnergy x R v) :
    boundedEnergy x (max R B) (U v) := by
  let P := x.F.energy.P (Iic (max R B))
  let d := U v - v
  have hv' : P v = v := boundedEnergy_mono (le_max_left R B) hv
  have hd : P d = d := by
    have hsubset : Ioo 0 B ⊆ Iic (max R B) :=
      fun _ he => he.2.le.trans (le_max_right R B)
    have he : P * low x B = low x B := by
      change x.F.energy.P (Iic (max R B)) * x.F.energy.P (Ioo 0 B) = _
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Ioo,
        inter_eq_right.mpr hsubset]
      rfl
    have hlow : low x B d = d := hU v
    calc
      P d = P (low x B d) := congrArg P hlow.symm
      _ = low x B d := DFunLike.congr_fun he d
      _ = d := hlow
  change P (U v) = U v
  have hsum : d + v = U v := sub_add_cancel _ _
  rw [← hsum, map_add, hd, hv']

/-- Free flight keeps the exact band and the exact shifted energy-power
graph norm, for all signed times. -/
theorem response_free_boundedEnergy (t : ℝ) {R : ℝ} {v : x.H.E}
    (hv : boundedEnergy x R v) : boundedEnergy x R (x.F.free t v) := by
  change x.F.energy.P (Iic R) (x.F.energy.bounded (forward c.hbar t) v) = _
  rw [← boundedInd _ measurableSet_Iic, boundedMul _ (indBB measurableSet_Iic) (forwardBB _ _),
    mul_comm, ← boundedMul _ (forwardBB _ _) (indBB measurableSet_Iic), boundedInd _ measurableSet_Iic]
  exact congrArg (x.F.free t) hv

theorem response_free_energyGraph (a t : ℝ) {v y : x.H.E}
    (hy : Graph (x.F.energy.power a) v y) :
    Graph (x.F.energy.power a) (x.F.free t v) (x.F.free t y) ∧ ‖x.F.free t y‖ = ‖y‖ := by
  exact ⟨boundedPreserves (powerMeas a) (forwardBB _ _) hy,
    (lowerClock_freeUnitary x t).norm_map y⟩

/-- The physical insertion on the signed realization keeps the enlarged cap and controls
the change of the primary response graph. The bounds are uniform over real times, including
the inverse. -/
theorem response_signed_lower_transport {p : Packets x} {A : CollisionData}
    (h : FullCollisionCoreBounds p A)
    {ϑ : QG.Canonical.LogMass.Cutoff} {w : ℕ → Option ℝ}
    (T : QG.Canonical.LogMass.Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) {B : ℝ} (hB : 0 ≤ B)
    (V : Op h.fullSignedRealization.H) (hV : V.adjoint = -V)
    (hgate : gate h.fullSignedRealization B * V * gate h.fullSignedRealization B = V)
    (t : ℝ) {R : ℝ} {v y : h.fullSignedRealization.H.E}
    (hv : boundedEnergy h.fullSignedRealization R v)
    (hy : Graph (h.fullSignedRealization.F.energy.power (46 / 15)) v y) :
    let q := (h.lowerClockInsertion T hT B V hV).run t v
    boundedEnergy h.fullSignedRealization (max R B) q ∧
      ∃ z, Graph (h.fullSignedRealization.F.energy.power (46 / 15)) q z ∧
        ‖z - y‖ ≤ 2 * (1 + B) ^ (46 / 15 : ℝ) * ‖v‖ := by
  refine ⟨response_lower_boundedEnergy B _ (h.lowerClockInsertion_difference_in_low T hT B V hV hgate t) hv, ?_⟩
  simpa only [max_eq_left (by norm_num : (0 : ℝ) ≤ 46 / 15)] using
    h.lowerClockInsertion_energyGraph T hT hB V hV hgate (46 / 15) t hy

/-- Band and graph bounds for one installed orientation. The band may
    enlarge at successive factors, while the graph order stays fixed. -/
structure ResponseWaitTransfer (x : Realized c) (U : Unitary x.H x.H) where
  cap : ℝ → ℝ
  gain : ℝ
  gain_nonnegative : 0 ≤ gain
  band : ∀ {R v}, boundedEnergy x R v → boundedEnergy x (cap R) (U v)
  graph : ∀ {v y}, Graph (x.F.energy.power (46 / 15)) v y →
    ∃ z, Graph (x.F.energy.power (46 / 15)) (U v) z ∧ ‖z‖ ≤ gain * ‖y‖

def ResponseWaitTransfer.trans {U V : Unitary x.H x.H}
    (hU : ResponseWaitTransfer x U) (hV : ResponseWaitTransfer x V) :
    ResponseWaitTransfer x (U.trans V) where
  cap := hV.cap ∘ hU.cap
  gain := hV.gain * hU.gain
  gain_nonnegative := mul_nonneg hV.gain_nonnegative hU.gain_nonnegative
  band := fun hv => hV.band (hU.band hv)
  graph := by
    intro v y hy
    obtain ⟨z, hz, hzn⟩ := hU.graph hy
    obtain ⟨w, hw, hwn⟩ := hV.graph hz
    exact ⟨w, hw, hwn.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hzn hV.gain_nonnegative)⟩

/-- Forward and inverse bounds can have different caps and constants. -/
structure ResponseWaitTransfers (x : Realized c) (U : Unitary x.H x.H) where
  forward : ResponseWaitTransfer x U
  inverse : ResponseWaitTransfer x U.symm

def ResponseWaitTransfers.trans {U V : Unitary x.H x.H}
    (hU : ResponseWaitTransfers x U) (hV : ResponseWaitTransfers x V) :
    ResponseWaitTransfers x (U.trans V) :=
  ⟨hU.forward.trans hV.forward, hV.inverse.trans hU.inverse⟩

private def responseFreeTransfer (t : ℝ) : ResponseWaitTransfer x (lowerClock_freeUnitary x t) where
  cap := id
  gain := 1
  gain_nonnegative := zero_le_one
  band := response_free_boundedEnergy t
  graph := fun {v y} hy =>
    let h := response_free_energyGraph (x := x) (46 / 15) t (v := v) (y := y) hy
    ⟨x.F.free t y, h.1, by rw [h.2, one_mul]⟩

private def responseLowerTransfer {B : ℝ} (hB : 0 ≤ B) (U : Unitary x.H x.H)
    (hU : ∀ v, low x B (U v - v) = U v - v) : ResponseWaitTransfer x U where
  cap := fun R => max R B
  gain := 1 + 2 * (1 + B) ^ (46 / 15 : ℝ)
  gain_nonnegative := by positivity
  band := response_lower_boundedEnergy B U hU
  graph := by
    intro v y hy
    let C := (1+B) ^ (46 / 15 : ℝ)
    have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
    obtain ⟨J, hJ, hgraph⟩ := power_graph_of_projection x.F.energy
      (S := Ioo 0 B) measurableSet_Ioo (p := (46 / 15)) hC (fun e he => by
        simpa only [max_eq_left (by norm_num : (0 : ℝ) ≤ 46 / 15)] using
          (bandSymbol_bound (p := (46 / 15)) (show e ∈ Icc 0 B from ⟨he.1.le, he.2.le⟩)))
    let d := U v - v
    have hd := hgraph d
    change Graph (x.F.energy.power (46 / 15)) (low x B d) (J d) at hd
    have hlow : low x B d = d := hU v
    rw [hlow] at hd
    have hv := norm_le_energyPower (by norm_num : (0 : ℝ) ≤ 46 / 15) hy
    refine ⟨J d + y, ?_, ?_⟩
    · simpa only [d, sub_add_cancel] using graph_add hd hy
    · calc
        _ ≤ ‖J d‖ + ‖y‖ := norm_add_le _ _
        _ ≤ C * ‖d‖ + ‖y‖ := add_le_add (J.le_of_opNorm_le hJ _) le_rfl
        _ ≤ C * (‖U v‖ + ‖v‖) + ‖y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC) le_rfl
        _ ≤ C * (‖y‖ + ‖y‖) + ‖y‖ := by
          rw [U.norm_map]
          exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hv hv) hC) le_rfl
        _ = _ := by change _ = (1 + 2 * C) * ‖y‖; ring

private def responseLowerTransfers {B : ℝ} (hB : 0 ≤ B) (U : Unitary x.H x.H)
    (hU : ∀ v, U (x.F.energy.P (Ioo 0 B)ᶜ v) = x.F.energy.P (Ioo 0 B)ᶜ v) :
    ResponseWaitTransfers x U :=
  have hD := response_lower_displacement_of_fixes B U hU
  ⟨responseLowerTransfer hB U hD,
    responseLowerTransfer hB U.symm (lowerClock_displacement_symm U hD)⟩

/-- The exact radial factor in the forward assigned order. -/
theorem response_radial_product_eq {p : Packets x} {A : CollisionData} {f : Factors x}
    (D : QG.Canonical.RadialProduct.Data p A f) :
    f.radial = (((((D.pulse.apply.trans D.upper.fit.map).trans (D.low.shift.run 1)).trans
      (D.low.insert.run 1)).trans D.upper.frame.swap).trans (D.upper.insert.run 1)) := by
  ext v
  exact D.product v

/-- The installed factors whose band and order-`46/15` bounds enter
    the exact wait as premises. -/
structure ResponseAssignedWaitTransfers {p : Packets x} {A : CollisionData} {f : Factors x}
    (D : QG.Canonical.RadialProduct.Data p A f) where
  emission : ResponseWaitTransfers x f.emission
  occupied : ResponseWaitTransfers x f.occupied
  clockRotation : ResponseWaitTransfers x f.clockRotation.symm
  binding : ResponseWaitTransfers x f.binding
  placement : ResponseWaitTransfers x f.placement
  regular : ResponseWaitTransfers x f.regular
  pulse : ResponseWaitTransfers x D.pulse.apply
  upperFit : ResponseWaitTransfers x D.upper.fit.map
  upperSwap : ResponseWaitTransfers x D.upper.frame.swap
  upperInsertion : ResponseWaitTransfers x (D.upper.insert.run 1)

/-- Compose bounds in the assigned order, then apply free flight and the
    inverse of the assigned chain. -/
def response_assigned_wait_transfer_of_radial {f : Factors x} (h : Assigned x f)
    (emission : ResponseWaitTransfers x f.emission)
    (occupied : ResponseWaitTransfers x f.occupied)
    (clockRotation : ResponseWaitTransfers x f.clockRotation.symm)
    (binding : ResponseWaitTransfers x f.binding)
    (placement : ResponseWaitTransfers x f.placement)
    (regular : ResponseWaitTransfers x f.regular)
    (radial : ResponseWaitTransfers x f.radial) (t : ℝ) :
    ResponseWaitTransfer x ((x.J.trans (x.wait t)).trans x.J.symm) := by
  let U := ((((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans
    f.placement).trans f.regular).trans f.radial)
  have he : (x.J.trans (x.wait t)).trans x.J.symm =
      (U.trans (lowerClock_freeUnitary x t)).trans U.symm := by
    ext v
    exact response_assigned_cut_wait f h t v
  rw [he]
  let hU : ResponseWaitTransfers x U :=
    (((((emission.trans occupied).trans clockRotation).trans binding).trans
      placement).trans regular).trans radial
  exact (hU.forward.trans (responseFreeTransfer t)).trans hU.inverse

/-- The transport for the actual signed wait. Both lower factors use
    the physical interval from the installed radial product. -/
def response_assigned_wait_transfer {p : Packets x} {A : CollisionData} {f : Factors x}
    (h : Assigned x f) (D : QG.Canonical.RadialProduct.Data p A f)
    (H : ResponseAssignedWaitTransfers D) (t : ℝ) :
    ResponseWaitTransfer x ((x.J.trans (x.wait t)).trans x.J.symm) := by
  have hB : 0 ≤ c.mass * D.M.B := mul_nonneg (Real.sqrt_nonneg _) D.M.low.le
  have hShift := responseLowerTransfers hB (D.low.shift.run 1) (fun v => (D.lowOutside v).1)
  have hInsert := responseLowerTransfers hB (D.low.insert.run 1) (fun v => (D.lowOutside v).2)
  have hRadial : ResponseWaitTransfers x f.radial := by
    rw [response_radial_product_eq D]
    exact ((((H.pulse.trans H.upperFit).trans hShift).trans hInsert).trans
      H.upperSwap).trans H.upperInsertion
  exact response_assigned_wait_transfer_of_radial h H.emission H.occupied H.clockRotation
    H.binding H.placement H.regular hRadial t

/-- A scattering end-graph bound gives the stationary response graph bound with the
identical constant. The energy cap is a separate input. -/
noncomputable def response_waitTransfer_of_endGraph {U : Unitary x.H x.H} {out : Bool}
    (hU : QG.Canonical.RadialGroup.UniformTranslateGraphBound x U out)
    (cap : ℝ → ℝ)
    (hBand : ∀ {R v}, boundedEnergy x R v → boundedEnergy x (cap R) (U v)) :
    ResponseWaitTransfer x U := by
  let _ := times_neBot out
  have h := hU (46 / 15) (by norm_num)
  let C := h.choose
  have hC := h.choose_spec
  refine ⟨cap, C, hC.1, hBand, ?_⟩
  intro v y hy
  obtain ⟨t, ht⟩ := hC.2.exists
  have hf := (response_free_energyGraph (46 / 15) (-t) hy)
  obtain ⟨z, hz, hzn⟩ := ht _ _ hf.1
  rw [QG.Canonical.RadialGroup.freeTranslate_apply, free_cancel] at hz
  have hz' := response_free_energyGraph (46 / 15) t hz
  rw [free_cancel] at hz'
  refine ⟨_, hz'.1, ?_⟩
  simpa only [hz'.2, hf.2] using hzn

/-- Once the end bounds have been installed for the six factors, only the band estimates
for pulse, upper fit, frame exchange, and upper insertion enter the radial transport. -/
noncomputable def response_radial_transport_of_endGraphs
    {p : Packets x} {A : CollisionData} {f : Factors x}
    (D : QG.Canonical.RadialProduct.Data p A f) {out : Bool} (hGraph : D.EndGraphBounds out)
    (hBand : ∀ U ∈ [D.pulse.apply, D.upper.fit.map, D.upper.frame.swap, D.upper.insert.run 1],
      ∃ cap capInv : ℝ → ℝ, (∀ {R v}, boundedEnergy x R v → boundedEnergy x (cap R) (U v)) ∧
        (∀ {R v}, boundedEnergy x R v → boundedEnergy x (capInv R) (U.symm v))) :
    ResponseWaitTransfers x f.radial := by
  have hB : 0 ≤ c.mass * D.M.B := mul_nonneg (Real.sqrt_nonneg _) D.M.low.le
  have hShift := responseLowerTransfers hB (D.low.shift.run 1) (fun v => (D.lowOutside v).1)
  have hInsert := responseLowerTransfers hB (D.low.insert.run 1) (fun v => (D.lowOutside v).2)
  let transfer (U : Unitary x.H x.H)
      (h : U ∈ [D.pulse.apply, D.upper.fit.map, D.upper.frame.swap, D.upper.insert.run 1]) :
      ResponseWaitTransfers x U := by
    have hMember : U ∈ [D.pulse.apply, D.upper.fit.map, D.low.shift.run 1, D.low.insert.run 1,
      D.upper.frame.swap, D.upper.insert.run 1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto
    have hg := hGraph U hMember
    let F := hBand U h
    exact ⟨response_waitTransfer_of_endGraph hg.1 F.choose F.choose_spec.choose_spec.1,
      response_waitTransfer_of_endGraph hg.2 F.choose_spec.choose F.choose_spec.choose_spec.2⟩
  rw [response_radial_product_eq D]
  exact (((((transfer D.pulse.apply (by simp)).trans (transfer D.upper.fit.map (by simp))).trans
    hShift).trans hInsert).trans (transfer D.upper.frame.swap (by simp))).trans
    (transfer (D.upper.insert.run 1) (by simp))

end QG.Scalar.Fields
