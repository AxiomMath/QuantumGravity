import QG.Scalar.BlackHoles.Records.Histories.PlacedEnergy
import QG.Scalar.BlackHoles.Records.Outgoing.EntranceFactorPrices
import QG.Scalar.BlackHoles.Records.Histories.PoweredBlankEntrance
import QG.Scalar.BlackHoles.Records.Histories.PoweredEngineTransport
import QG.Oscillator.Dynamics
import QG.Spectral.Continuous

/-! Exact reduction of the loaded entrance graph on the physical engine. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open Canonical.BH.Driven

open private liftLeft liftLeft_pair from QG.Scalar.BlackHoles.Records.Histories.BareCarrier
open private pair_hasDerivAt from QG.Scalar.BlackHoles.Records.Histories.PoweredBlankEntrance

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The rotor waits on its actual laboratory leg, after physical placement. -/
def placedRotorWait (E : Base x d R) (t : ℝ) : Unitary E.kit.H E.kit.H :=
  liftLeft (swapLegs E.kit.split)
    (liftLeft (swapLegs E.extras) (QG.Oscillator.waitUnitary 1 E.frame.price t))

theorem placedRotorWait_pair (E : Base x d R) (t : ℝ) (v : x.H.E)
    (u : E.internal.E) (y : E.frame.body.E) :
    placedRotorWait E t (E.kit.split.pair v (E.extras.pair u y)) =
      E.kit.split.pair v (E.extras.pair u (E.frame.price.bounded (forward 1 t) y)) := by
  change liftLeft (swapLegs E.kit.split) _ ((swapLegs E.kit.split).pair
    ((swapLegs E.extras).pair y u) v) = _
  rw [liftLeft_pair, liftLeft_pair]
  rfl

private theorem forward_zero_apply {K : Hilbert} (S : Spectrum K) (v : K.E) :
    S.bounded (forward 1 0) v = v := by
  rw [forwardWave, neg_zero, zero_div, waveZero, boundedOne]

private theorem placedRotorWait_zero (E : Base x d R) (v : E.kit.H.E) :
    placedRotorWait E 0 v = v := by
  have he : unitaryOp (placedRotorWait E 0) = 1 := by
    apply onTotal (splitTriple_total E.extras (swapLegs E.kit.split))
    rintro ⟨⟨u, y⟩, v⟩
    change placedRotorWait E 0 (E.kit.split.pair v (E.extras.pair u y)) = _
    rw [placedRotorWait_pair, forward_zero_apply, one_apply_eq_self]
    rfl
  exact DFunLike.congr_fun he v

private theorem placedRotorWait_tendsto (E : Base x d R) (v : E.kit.H.E) :
    Tendsto (fun t : ℝ => placedRotorWait E t v) (𝓝 0) (𝓝 v) := by
  apply contractionsOnTotal (splitTriple_total E.extras (swapLegs E.kit.split))
    (fun t => unitaryOp (placedRotorWait E t)) 1
    (fun t z => ((placedRotorWait E t).norm_map z).le) (fun z => by simp) _ v
  rintro ⟨⟨u, y⟩, v⟩
  have hc : Continuous (fun t : ℝ => E.frame.price.bounded (forward 1 t) y) :=
    QG.Spectral.continuousBoundedOrbit E.frame.price y
      (by unfold Function.uncurry forward; fun_prop) zero_le_one
      (fun t e => (forwardNorm 1 t e).le)
  let P := (pairWith (swapLegs E.kit.split) v).comp (pairWith (swapLegs E.extras) u)
  have ht := (P.continuous.tendsto _).comp (hc.tendsto 0)
  rw [forward_zero_apply] at ht
  change Tendsto (fun t => placedRotorWait E t (E.kit.split.pair v (E.extras.pair u y))) _
    (𝓝 (E.kit.split.pair v (E.extras.pair u y)))
  simp only [placedRotorWait_pair]
  exact ht

private theorem rotorWait_path_deriv_iff (E : Base x d R) {f : ℝ → E.kit.H.E}
    {u w : E.kit.H.E} (hf : HasDerivAt f u 0) :
    HasDerivAt (fun t => placedRotorWait E t (f t)) (u + w) 0 ↔
      HasDerivAt (fun t => placedRotorWait E t (f 0)) w 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, placedRotorWait_zero] at hf ⊢
  have hm : Tendsto (fun t : ℝ => placedRotorWait E t (t⁻¹ • (f t - f 0)))
      (𝓝[≠] (0 : ℝ)) (𝓝 u) := by
    have hh := movingInput (A := fun t => unitaryOp (placedRotorWait E t)) (B := 1) (c := 1)
      (fun t => (placedRotorWait E t).toLinearIsometry.norm_toContinuousLinearMap_le)
      (fun v => by
        change Tendsto (fun t => placedRotorWait E t v) _ (𝓝 v)
        exact (placedRotorWait_tendsto E v).mono_left nhdsWithin_le_nhds) hf
    exact hh
  have he (t : ℝ) :
      t⁻¹ • (placedRotorWait E t (f t) - f 0) =
        placedRotorWait E t (t⁻¹ • (f t - f 0)) +
          t⁻¹ • (placedRotorWait E t (f 0) - f 0) := by
    simp only [← Complex.coe_smul, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]
  simp_rw [he]
  refine ⟨fun h => ?_, hm.add⟩
  simpa only [add_sub_cancel_left] using h.sub hm

private def placedProduct (E : Base x d R) (v : x.H.E) (u : E.internal.E) : E.kit.H.E :=
  E.placed (E.kit.split.pair v (E.extras.pair u E.frame.initial))

private theorem placedProduct_add_field_stock (E : Base x d R) (v a : x.H.E)
    (u b : E.internal.E) (k : ℝ) :
    ‖(k : ℂ) • placedProduct E a u + placedProduct E v b‖ ≤
      |k| * (‖a‖ * ‖u‖) + ‖v‖ * ‖b‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  simp only [placedProduct, E.placed.norm_map, pairNorm, E.frame.prepared.1, mul_one,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]

private theorem field_wait_deriv_zero {v w : x.H.E} (h : Graph x.D.energy.operator v w) :
    HasDerivAt (fun t : ℝ => x.wait (c.length * t) v)
      (-Complex.I • ((c.length / c.hbar : ℝ) : ℂ) • w) 0 := by
  let k : ℝ := c.length / c.hbar
  have ht : HasDerivAt (fun t : ℝ => k * t) k 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul k
  have hd := (spectral_forward_hasDerivAt_zero_iff x.D.energy v w).mpr h
  have hd' : HasDerivAt (fun t => x.D.energy.bounded (forward 1 t) v) (-Complex.I • w)
      (k * 0) := by simpa only [mul_zero] using hd
  have hh := hd'.scomp 0 ht
  have he (t : ℝ) : forward c.hbar (c.length * t) = forward 1 (k * t) := by
    rw [forwardWave, forwardWave, div_one]
    congr 1
    dsimp only [k]
    ring
  simpa only [Function.comp_def, Realized.wait, x.D.wait, he, ← Complex.coe_smul,
    smul_comm (k : ℂ) (-Complex.I)] using hh

private theorem placedProduct_hasDerivAt {v a : x.H.E} {b : E.internal.E}
    (hv : Graph x.D.energy.operator v a) (hu : Graph E.charges.operator E.vacuum b) :
    HasDerivAt
      (fun t => placedProduct E (x.wait (c.length * t) v)
        (E.charges.bounded (forward 1 t) E.vacuum))
      (-Complex.I • (((c.length / c.hbar : ℝ) : ℂ) • placedProduct E a E.vacuum +
        placedProduct E v b)) 0 := by
  have hd := pair_hasDerivAt E.kit.split (field_wait_deriv_zero hv)
    (((pairWith E.extras E.frame.initial).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 ((spectral_forward_hasDerivAt_zero_iff E.charges E.vacuum b).mpr hu))
  have hh := (E.placed.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hzero : x.wait (c.length * 0) v = v := by
    simp only [Realized.wait, x.D.wait, mul_zero, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  let k : ℂ := ((c.length / c.hbar : ℝ) : ℂ)
  let a₁ := E.extras.pair E.vacuum E.frame.initial
  let L := pairWith (swapLegs E.kit.split) v
  let M := pairWith E.kit.split a₁
  let N := pairWith E.extras E.frame.initial
  simp only [hzero, Function.comp_def, forward_zero_apply] at hh
  change HasDerivAt
    (fun t => placedProduct E (x.wait (c.length * t) v)
      (E.charges.bounded (forward 1 t) E.vacuum))
    (E.placed (L (N (-Complex.I • b)) + M (-Complex.I • k • a))) 0 at hh
  simp only [map_add, map_smul] at hh
  rw [← smul_add, add_comm (E.placed (L (N b)))] at hh
  exact hh

private theorem kit_free_factor (t : ℝ) (z : E.kit.H.E) :
    E.kit.free (c.length * t) z =
      placedRotorWait E t
        (E.kit.split.left.pull (unitaryOp (x.wait (c.length * t)))
          (E.kit.split.right.pull (E.extras.left.pull (E.charges.bounded (forward 1 t))) z)) := by
  have he : unitaryOp (E.kit.free (c.length * t)) =
      (unitaryOp (placedRotorWait E t)).comp
        ((E.kit.split.left.pull (unitaryOp (x.wait (c.length * t)))).comp
          (E.kit.split.right.pull (E.extras.left.pull (E.charges.bounded (forward 1 t))))) := by
    apply onTotal (splitTriple_total E.extras (swapLegs E.kit.split))
    rintro ⟨⟨u, y⟩, v⟩
    change E.kit.free (c.length * t) (E.kit.split.pair v (E.extras.pair u y)) =
      placedRotorWait E t
        (E.kit.split.left.pull (unitaryOp (x.wait (c.length * t)))
          (E.kit.split.right.pull (E.extras.left.pull (E.charges.bounded (forward 1 t)))
            (E.kit.split.pair v (E.extras.pair u y))))
    rw [E.kit.action, E.all, E.kit.split.second, E.extras.first, E.kit.split.first, placedRotorWait_pair]
    rfl
  exact DFunLike.congr_fun he z

private theorem placedEntrance_free (P : Canonical.AppliedControls.Frame E)
    (t : ℝ) (v : x.H.E) :
    E.kit.free (c.length * t) (E.install v) =
      placedRotorWait E t (placedProduct E (x.wait (c.length * t) v)
        (E.charges.bounded (forward 1 t) E.vacuum)) := by
  let : IsProbabilityMeasure E.frame.μ := E.frame.uniform.1
  have hpose : ∀ᵐ a ∂(volume.prod E.frame.μ), ∀ v,
      Canonical.AppliedControls.poseOp x a (P.rotation a.2) (x.wait (c.length * t) v) =
        x.wait (c.length * t) (Canonical.AppliedControls.poseOp x a (P.rotation a.2) v) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae P.rotations] with a ha
    exact pose_wait_commutes a (P.rotation a.2) ha (c.length * t)
  rw [kit_free_factor, E.supply, placed_fieldStock_pair P _ _ hpose]
  rfl

/-- The loaded field and stock part is the same placed preparation, with the
generator inserted into the respective factor. The field coefficient is the
physical conversion from the engine's date to field phase. -/
def placedFieldStockImage (E : Base x d R) (v a : x.H.E) (b : E.internal.E) : E.kit.H.E :=
  ((c.length / c.hbar : ℝ) : ℂ) • placedProduct E a E.vacuum + placedProduct E v b

theorem placedFieldStockImage_norm_le (E : Base x d R) (v a : x.H.E) (b : E.internal.E) :
    ‖placedFieldStockImage E v a b‖ ≤ (c.length / c.hbar) * ‖a‖ + ‖v‖ * ‖b‖ := by
  have hk : 0 ≤ c.length / c.hbar := div_nonneg (Real.sqrt_nonneg _) c.quantum.le
  simpa only [placedFieldStockImage, E.norm, mul_one, abs_of_nonneg hk] using
    placedProduct_add_field_stock E v a E.vacuum b (c.length / c.hbar)

/-- With the true field and stock graphs supplied, the actual bare graph is
equivalent to differentiability of the rotor orbit of the placed column,
with the indicated rotor derivative. The additional dial stays fixed. -/
theorem loadedBareGraph_iff_placedRotor (Y : Engine E) (P : Canonical.AppliedControls.Frame E)
    {v a : x.H.E} {b : E.internal.E} (z : E.kit.H.E)
    (hv : Graph x.D.energy.operator v a) (hu : Graph E.charges.operator E.vacuum b) :
    Graph Y.base.operator (Y.parts.pair (E.install v) Y.dial.state)
      (Y.parts.pair (placedFieldStockImage E v a b + z) Y.dial.state) ↔
      HasDerivAt (fun t => placedRotorWait E t (E.install v)) (-Complex.I • z) 0 := by
  rw [← spectral_forward_hasDerivAt_zero_iff]
  simp_rw [Y.sum, placedEntrance_free P]
  let f (t : ℝ) := placedProduct E (x.wait (c.length * t) v)
    (E.charges.bounded (forward 1 t) E.vacuum)
  let L := pairWith Y.parts Y.dial.state
  have hL (w : E.kit.H.E) : L.adjoint (L w) = w := by
    change (pairWith Y.parts Y.dial.state).adjoint (Y.parts.pair w Y.dial.state) = w
    rw [pairWith_adjoint, inner_self_eq_norm_sq_to_K, Y.dial.initial.1]
    simp
  have hpack {g : ℝ → E.kit.H.E} {w : E.kit.H.E} :
      HasDerivAt (fun t => L (g t)) (L w) 0 ↔ HasDerivAt g w 0 := by
    refine ⟨fun h => ?_, fun h => (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h⟩
    have hc := (L.adjoint.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t => L.adjoint (L (g t))) (L.adjoint (L w)) 0 at hc
    simpa only [hL] using hc
  have hf : HasDerivAt f (-Complex.I • placedFieldStockImage E v a b) 0 :=
    placedProduct_hasDerivAt hv hu
  have hf0 : f 0 = E.install v := by
    simp only [f, placedProduct, Realized.wait, x.D.wait, mul_zero, forwardWave, neg_zero, zero_div,
      waveZero, boundedOne]
    exact (E.supply v).symm
  change HasDerivAt (fun t => L (placedRotorWait E t (f t)))
    (-Complex.I • L (placedFieldStockImage E v a b + z)) 0 ↔ _
  rw [← map_smul, hpack, smul_add, rotorWait_path_deriv_iff E hf, hf0]

/-- A rotor image bound contributes additively to the actual bare entrance
graph norm. In particular all quantities are for the installed column. -/
theorem loadedBareGraph_of_placedRotor (Y : Engine E) (P : Canonical.AppliedControls.Frame E)
    {v a : x.H.E} {b : E.internal.E} {z : E.kit.H.E}
    (hv : Graph x.D.energy.operator v a) (hu : Graph E.charges.operator E.vacuum b)
    (hz : HasDerivAt (fun t => placedRotorWait E t (E.install v)) (-Complex.I • z) 0) :
    ∃ w, Graph Y.base.operator (Y.parts.pair (E.install v) Y.dial.state) w ∧
      ‖w‖ ≤ (c.length / c.hbar) * ‖a‖ + ‖v‖ * ‖b‖ + ‖z‖ := by
  refine ⟨_, (loadedBareGraph_iff_placedRotor Y P z hv hu).mpr hz, ?_⟩
  rw [pairNorm, Y.dial.initial.1, mul_one]
  exact (norm_add_le _ _).trans (add_le_add_left (placedFieldStockImage_norm_le E v a b) _)

section Run

variable {c : Constants} {x : Realized c} {w : Field x}
  {J : ℝ} {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
  {i : Bool} {R : ℝ} {d : Mesh} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {O : Canonical.BH.Occupation B} {h : R ≥ O.first}
  {ε C δ : ℝ} {Q : Plan M O i h d ε C δ} {r : Q.Settings}

/-- The original run's transport record follows from precisely the actual
loaded field and placed rotor tests and the unplaced prepared rotor graph
of the armed blank. The registered port bank supplies the stock graph. -/
theorem engineTransport_of_entrance_factors (V : Run Q r)
    {blankRotor : Q.base.frame.body.E}
    (hblank : Graph Q.base.frame.price.operator Q.base.frame.initial blankRotor)
    (hfield : ∀ j : Fin 3, ∃ a, Graph x.D.energy.operator (Q.incoming (ket j)) a)
    (hplaced : ∀ j : Fin 3, ∃ z,
      HasDerivAt (fun t => placedRotorWait Q.base t (Q.base.install (Q.incoming (ket j))))
        (-Complex.I • z) 0) :
    EngineTransport V := by
  have hstock := armedStock_graph V.commands.portBank
  apply engineTransport_of_bare_entrances V
  · intro j
    obtain ⟨a, ha⟩ := hfield j
    obtain ⟨z, hz⟩ := hplaced j
    obtain ⟨w, hw, _⟩ := loadedBareGraph_of_placedRotor V.engine Q.bank.pose ha hstock hz
    exact ⟨w, hw⟩
  · exact ⟨_, blank_bare_graph_of_factors V.engine Q.bank.pose hstock hblank⟩

end Run

end QG.Scalar.Records
