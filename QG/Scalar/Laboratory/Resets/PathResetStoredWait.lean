import QG.Scalar.Laboratory.Resets.PathResetCoreWait
import QG.Scalar.Integration.Calibration.RegisteredSelectedReset

/-! Compactness and the conditional short-wait comparison for an already
chosen physical stored family. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Recognition Witness Records Oscillator Approximation
open Geometry.PriorGaussian
open private pathCoordinates pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket
open private joinCoord_onto from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private pathRot pathPhysicalRotation_endpoint_vector from QG.Scalar.Laboratory.Paths.PathPhysicalRotation
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor
open private pathResetFieldUnitary_cancel from QG.Scalar.Laboratory.Resets.PathResetLoadedBlank
open private resetFieldUnitary_trans from QG.Scalar.Laboratory.Resets.PathResetSandwich
open private pathSwapVector from QG.Scalar.Laboratory.Paths.PathStored
open private lift_unitaryOp_eq from QG.Scalar.Integration.Calibration.RegisteredSelectedReset

private theorem pathPhysicalRotation_eq_fieldWeyls {c : Constants} {x : Realized c}
    {K K' Y : Hilbert} (F : Split pathMemory K x.H) (F' : Split pathMemory K' x.H)
    (J : Split x.H pathMemory Y)
    (D D' : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (hW : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      F'.left.pull (unitaryOp (pathMemoryWeyl a b)))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hD' : ∀ q p u v : Coord 4,
      D'.left.pull (unitaryOp (weylCoord 1 q p)) * D'.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (θ : Paths.Slot → ℝ) : pathPhysicalRotation F J D θ = pathPhysicalRotation F' J D' θ := by
  unfold pathPhysicalRotation
  apply QG.Scalar.Integration.pathLiftRotation_eq_of_same_weyls
  intro q p
  have hc : Function.Surjective pathCoordinates := by
    intro a
    refine ⟨fun i => a (pathSlotIndex.symm i), ?_⟩
    ext i
    change a (pathSlotIndex.symm (pathSlotIndex i)) = a i
    rw [Equiv.symm_apply_apply]
  obtain ⟨q,u,rfl⟩ := joinCoord_onto q
  obtain ⟨p,v,rfl⟩ := joinCoord_onto p
  obtain ⟨b,rfl⟩ := hc q
  obtain ⟨a,rfl⟩ := hc p
  let A := unitaryOp (pathMemoryWeyl a b)
  let B := unitaryOp (H := pathMemory) (weylCoord 1 u v)
  have h := pathRebracket_product F J D A B 1
  have h' := pathRebracket_product F' J D' A B 1
  rw [(pathRebracket F J D).right.total, F.right.total, mul_one, mul_one] at h
  rw [(pathRebracket F' J D').right.total, F'.right.total, mul_one, mul_one] at h'
  have hJoined := hD (pathCoordinates b) (pathCoordinates a) u v
  have hJoined' := hD' (pathCoordinates b) (pathCoordinates a) u v
  change D.left.pull A * D.right.pull B = _ at hJoined
  change D'.left.pull A * D'.right.pull B = _ at hJoined'
  rw [hJoined] at h
  rw [hJoined'] at h'
  rw [h, h']
  rw [show F.left.pull A = F'.left.pull A from hW a b]

set_option maxHeartbeats 800000 in
/-- The original reached reset vectors have a common norm limit in the cut
chart. The field splits can be the existing priced stored splits, with
their given physical Weyls. -/
theorem pathReset_comovingStored_tendsto {c : Constants} {x : Realized c}
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r : ℝ}
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    {L : ℕ → ℝ} (hL : ∀ j, 0 < L j) (hGrow : Tendsto L atTop atTop)
    {K Y : Hilbert} (F : ℕ → Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (he : ∀ j a b, (F j).left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R (L j) a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))) :
    let z (j : ℕ) :=
      pathResetFieldUnitary J ((S.scaling (L j)).trans x.J).symm
        (pathPhysicalRotation (F j) J D Canonical.Gate.resetEndpoint
          (J.pair x.o (pathPacketVector R)))
    ∃ y : Y.E, Tendsto z atTop (𝓝 y) ∧ IsCompact (insert y (Set.range z)) := by
  intro z
  obtain ⟨b,m,_,B,_,hspan,_,_,_,_,_,hMass⟩ := pathReset_uniformPhysicalMasses R
  obtain ⟨K₀,K₁,F₀,v,e₀,M,i,C,D',Q₀,hPhys⟩ :=
    pathReset_physicalHead w R A S e b m hc J hspan
  dsimp only at hPhys
  obtain ⟨_,_,_,_,_,_,_,hD',_,hPhys⟩ := hPhys
  let V : Unitary (oscillatorSpace m) (oscillatorSpace m) :=
    ((quadraticPhase (-1) M).symm.trans (linearChange e₀)).trans
      (resetCoordinateExchange m (one_ne_zero : (1 : ℝ) ≠ 0))
  let U : Unitary Y Y := pathLiftRotation Q₀
    (resetSelectedHead C V (pathSlotIndex.toEmbedding.trans i)
      (Canonical.Gate.resetEndpoint ∘ pathSlotIndex))
  have hRot (j : ℕ) :
      let T := (S.scaling (L j)).trans ((pathSelectedGauge S A (hL j) b m (-1 / c.hbar)).trans x.J)
      pathPhysicalRotation (transportSplit (F j) T) J D Canonical.Gate.resetEndpoint = U := by
    intro T
    obtain ⟨E,hE,hR⟩ := hPhys (L j) (hL j)
    have hW (a d : Paths.Slot → ℝ) :
        (transportSplit (F j) T).left.pull (unitaryOp (pathMemoryWeyl a d)) =
          (transportSplit E T).left.pull (unitaryOp (pathMemoryWeyl a d)) := by
      ext u
      rw [transportSplit, transported_apply, he j, transportSplit, transported_apply, hE]
    exact (pathPhysicalRotation_eq_fieldWeyls _ _ J D D' hW hD hD' _).trans
      (hR Canonical.Gate.resetEndpoint)
  have hMass' : ∀ᶠ j in atTop, ∀ n, cubicCoefficientSq (fun i k d : Fin n =>
      resetMask (comovingResetCoeff A (hL j) b) m i.val k.val d.val) ≤ B / L j := by
    filter_upwards [(tendsto_atTop.mp hGrow) 1] with j hj n
    exact (hMass A (hL j) hj (-1 / c.hbar) n).1
  exact ⟨_, pathReset_comovingBlank_tendsto hf R S hS A b m hL hGrow hMass' F J D U hRot⟩

open private left_mul from QG.Scalar.Laboratory.Paths.PathComparison

set_option maxHeartbeats 800000 in
/-- The uniform coherent-core comparison supplies the canonical noiseless
wait residual on the same stored family, with the exact signed wait. -/
theorem pathReset_storedWaitResidual_of_core {c : Constants} {x : Realized c}
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r : ℝ}
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    {L : ℕ → ℝ} (hL : ∀ j, 0 < L j) (hGrow : Tendsto L atTop atTop)
    {K Y : Hilbert} (F : ℕ → Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (he : ∀ j a b, (F j).left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R (L j) a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hDv : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4 + 4))
    (T : ℝ)
    (hCore : ∀ a : Label, BoundedLabel c.hbar a → ∀ ε > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ (i : Path) (τ : ℝ), |τ| ≤ T →
        ‖pathResetComovingWait S w l r (L j) i τ (S.expVec (amplitude c.hbar a)) -
          forward c.hbar τ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (i : Path) (τ : ℝ), |τ| ≤ T →
      let s := pathStored_of_field_split w R (F j) J (he j)
      (∑' n, ‖PathComparison.waitResidual s 0 (τ / L j) τ i (s.blank.vec n)‖ ^ 2) ≤ ε ^ 2 := by
  let P (j : ℕ) := (S.scaling (L j)).trans x.J
  let reach (j : ℕ) := pathPhysicalRotation (F j) J D Canonical.Gate.resetEndpoint
    (J.pair x.o (pathPacketVector R))
  let z (j : ℕ) := pathResetFieldUnitary J (P j).symm (reach j)
  obtain ⟨y,hz,_⟩ := pathReset_comovingStored_tendsto hf w R S hS A e hc hL hGrow F J D he hD
  intro ε hε
  filter_upwards [pathReset_shortWait_of_core S w l r T J L z hz hCore ε hε] with j hj
  intro i τ hτ s
  let W := pathResetFieldUnitary J
  let load₀ := load w l r (L j) 0 i
  let wait := x.wait (τ / L j)
  let a := forward c.hbar τ (energy x l r i)
  have hv : W (pathResetLoadChart S w l r (L j) i) (z j) = W load₀ (reach j) := by
    change pathResetFieldUnitary J ((P j).trans load₀) (z j) = _
    rw [resetFieldUnitary_trans, LinearIsometryEquiv.trans_apply]
    exact congrArg (W load₀) (pathResetFieldUnitary_cancel J (P j) (reach j))
  have h := hj i τ hτ
  change ‖W wait (W (pathResetLoadChart S w l r (L j) i) (z j)) -
    a • W (pathResetLoadChart S w l r (L j) i) (z j)‖ < ε at h
  rw [hv] at h
  have heq : PathComparison.waitResidual s 0 (τ / L j) τ i (reach j) =
      W wait (W load₀ (reach j)) - a • W load₀ (reach j) := by
    simp only [PathComparison.waitResidual, left_mul]
    change J.left.pull (unitaryOp wait) (J.left.pull (unitaryOp load₀) (reach j)) -
      a • J.left.pull (unitaryOp load₀) (reach j) = _
    rw [lift_unitaryOp_eq, lift_unitaryOp_eq]
    rfl
  rw [tsum_eq_single 0]
  · change ‖PathComparison.waitResidual s 0 (τ / L j) τ i
      (if (0 : ℕ) = 0 then pathSwapVector R (F j) J else 0)‖ ^ 2 ≤ ε ^ 2
    rw [ite_eq_left rfl]
    have hSwap : pathSwapVector R (F j) J = reach j :=
      (pathPhysicalRotation_endpoint_vector R (F j) J D hD hDv x.o).symm
    calc
      _ = ‖PathComparison.waitResidual s 0 (τ / L j) τ i (reach j)‖ ^ 2 :=
        congrArg (fun v : Y.E => ‖PathComparison.waitResidual s 0 (τ / L j) τ i v‖ ^ 2) hSwap
      _ = ‖W wait (W load₀ (reach j)) - a • W load₀ (reach j)‖ ^ 2 :=
        congrArg (fun v : Y.E => ‖v‖ ^ 2) heq
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
  · intro n hn
    change ‖PathComparison.waitResidual s 0 (τ / L j) τ i
      (if n = 0 then pathSwapVector R (F j) J else 0)‖ ^ 2 = 0
    simp only [ite_eq_right hn, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end QG.Scalar.Laboratory
