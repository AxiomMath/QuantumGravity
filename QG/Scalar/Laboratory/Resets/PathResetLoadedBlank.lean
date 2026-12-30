import QG.Scalar.Laboratory.Paths.PathEnergyGraph
import QG.Scalar.Laboratory.Resets.PathResetCutSandwich
import QG.Scalar.Geometry.Normalization.PriorGaussianLoadedEnergy

/-! The noiseless loaded marginal on the original joined reset carrier. -/

noncomputable section

open Filter
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness Records Spectral
open private pathLabel pathLabel_add from QG.Scalar.Laboratory.Paths.PathCCR
open private scaling_displacement from QG.Scalar.Laboratory.Paths.PathGaugeSplit
open private resetScaling_vacuum from QG.Scalar.Laboratory.Resets.PathResetCutSandwich
open private resetFieldUnitary_trans from QG.Scalar.Laboratory.Resets.PathResetSandwich
open private fieldTransport_pull from QG.Scalar.Laboratory.Resets.PathResetTransport
open private realized_energy_transport from QG.Scalar.Geometry.Normalization.PriorGaussianLoadedEnergy

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}

private theorem pathNoiselessLoad_label (R : Reset l r c) (i : Path) :
    pathLabel R 0 (Pi.single (false, i.1) L + Pi.single (true, i.2) L) =
      L • jointLoad l r i := by
  have hSingle (j : Paths.Slot) : pathLabel R 0 (Pi.single j L) = L • legLoad l r j := by
    simp [pathLabel, Pi.single_apply, ite_smul]
  rw [show (0 : Paths.Slot → ℝ) = 0 + 0 from (zero_add _).symm, pathLabel_add, hSingle, hSingle]
  simp [jointLoad, legLoad, momentumPulse, smul_add]

/-- The exact noiseless load translates the two selected slots of the
four-slot physical reset plane by the load scale. -/
theorem pathNoiselessLoad_displacement (w : Field x) (R : Reset l r c) (i : Path) :
    load w l r L 0 i =
      displacement w R L 0 (Pi.single (false, i.1) L + Pi.single (true, i.2) L) := by
  change w.W (dilate L (amplitude c.hbar (L • jointLoad l r i + momentumPulse 0))) =
    w.W (dilate L (amplitude c.hbar (pathLabel R 0 _)))
  rw [pathNoiselessLoad_label, show momentumPulse 0 = 0 by simp [momentumPulse], add_zero]

/-- With the selected reset chart, the full zero-error path load is
ordinary displacement by the original two-slot load. -/
theorem pathNoiselessLoad_comoving (w : Field x) (R : Reset l r c) (hL : 0 < L)
    (S : Sectors x.H) (A : Shear c) (e b : WhiteBasis) (m : ℕ)
    (hc : x.θ.boundary = A.boundary S e)
    (hspan : ∀ j : Paths.Slot, shift (amplitude c.hbar (R.q j)) ∈
      Submodule.span ℝ (b '' Set.Iio m)) (i : Path) :
    let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m (-1 / c.hbar)).trans x.J)
    let V := S.displacement (amplitude c.hbar (L • jointLoad l r i))
    ∀ u : x.H.E, load w l r L 0 i (T u) = T (V u) := by
  let g := pathSelectedGauge S A hL b m (-1 / c.hbar)
  let d : Paths.Slot → ℝ := Pi.single (false, i.1) L + Pi.single (true, i.2) L
  have hLabel : pathLabel R 0 d = L • jointLoad l r i := pathNoiselessLoad_label R i
  have hg := pathSelectedGauge_cut w R hL A S e b m hc hspan 0 d
  intro T V u
  change load w l r L 0 i (x.J (g (S.scaling L u))) =
    x.J (g (S.scaling L (S.displacement (amplitude c.hbar (L • jointLoad l r i)) u)))
  rw [pathNoiselessLoad_displacement w R i, hg, hLabel, g.symm_apply_apply,
    scaling_displacement S hL (amplitude_valid c.quantum _)]

/-- Insert the ordinary noiseless load immediately after the fixed
ordinary rotation. All finite columns keep the original packet and spectator. -/
def pathResetLoadedSandwichFinite {H Y : Hilbert} (l : Layout) (r : ℝ) (S : Sectors H)
    (A : Shear c) (hL : 0 < L) (b : WhiteBasis) (m : ℕ)
    (J : Split H pathMemory Y) (U : Unitary Y Y) (v : Y.E) (i : Path) (n : ℕ) : Y.E :=
  let V := S.displacement (amplitude c.hbar (L • jointLoad l r i))
  pathResetSandwichFinite S A hL b m (-1 / c.hbar) J
    (U.trans (pathResetFieldUnitary J V)) v n

private theorem pathResetFieldUnitary_inverse {H Y : Hilbert}
    (J : Split H pathMemory Y) (P : Unitary H H) :
    pathResetFieldUnitary J P.symm = (pathResetFieldUnitary J P).symm := by
  have h : pathResetFieldUnitary J P.symm =
      (pathLiftRotation J P).symm := by
    apply unitaryOnTotal (pairTotal J)
    rintro ⟨a,u⟩
    change pathLiftRotation J P.symm (J.pair a u) = (pathLiftRotation J P).symm (J.pair a u)
    rw [pathLiftRotation_pair, LinearIsometryEquiv.eq_symm_apply, pathLiftRotation_pair,
      P.apply_symm_apply]
  exact h

private theorem pathResetFieldUnitary_cancel {H Y : Hilbert}
    (J : Split H pathMemory Y) (P : Unitary H H) (v : Y.E) :
    pathResetFieldUnitary J P (pathResetFieldUnitary J P.symm v) = v := by
  rw [pathResetFieldUnitary_inverse, LinearIsometryEquiv.apply_symm_apply]

/-- The finite loaded circuit converges on the original joined carrier.
The limit is the exact physical endpoint and noiseless load, expressed
in the comoving cut chart. -/
theorem pathReset_loadedCutLimit {f : Factors x} (hf : Assigned x f)
    (w : Field x) (R : Reset l r c) (hL : 0 < L)
    (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (A : Shear c) (e b : WhiteBasis) (m : ℕ)
    (hc : x.θ.boundary = A.boundary S e)
    (hspan : ∀ j : Paths.Slot, shift (amplitude c.hbar (R.q j)) ∈
      Submodule.span ℝ (b '' Set.Iio m))
    {K Y : Hilbert} (F : Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4))) (i : Path) :
    let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m (-1 / c.hbar)).trans x.J)
    let U := pathPhysicalRotation (transportSplit F T) J D Canonical.Gate.resetEndpoint
    let P := (S.scaling L).trans x.J
    let y := pathPhysicalRotation F J D Canonical.Gate.resetEndpoint (J.pair x.o (pathPacketVector R))
    Tendsto (pathResetLoadedSandwichFinite l r S A hL b m J U (J.pair S.vac (pathPacketVector R)) i)
      atTop (𝓝 (pathResetFieldUnitary J P.symm (pathResetFieldUnitary J (load w l r L 0 i) y))) := by
  intro T U P y
  let G := pathResetComovingPhase S A hL b m (-1 / c.hbar)
  let V := S.displacement (amplitude c.hbar (L • jointLoad l r i))
  let v := J.pair S.vac (pathPacketVector R)
  let B := pathResetFieldUnitary J
  let z := U (B G.symm v)
  have hground : x.J.symm x.o = S.vac := by
    rw [Canonical.BH.assignedCutGround hf, hS]
    rfl
  have hT : G.trans P = T := by
    ext a
    change x.J (S.scaling L ((S.scaling L).symm
      (pathSelectedGauge S A hL b m (-1 / c.hbar) (S.scaling L a)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hV : V.trans T = T.trans (load w l r L 0 i) := by
    ext a
    exact (pathNoiselessLoad_comoving w R hL S A e b m hc hspan i a).symm
  have hPG : (V.trans G).trans P = T.trans (load w l r L 0 i) := by
    rw [← LinearIsometryEquiv.trans_assoc V G P, hT, hV]
  have hv : B G.symm v = J.pair (T.symm x.o) (pathPacketVector R) := by
    change pathResetFieldUnitary J G.symm (J.pair S.vac (pathPacketVector R)) = _
    rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
    congr 1
    change (S.scaling L).symm ((pathSelectedGauge S A hL b m (-1 / c.hbar)).symm
      (S.scaling L S.vac)) =
      (S.scaling L).symm ((pathSelectedGauge S A hL b m (-1 / c.hbar)).symm (x.J.symm x.o))
    rw [hground, resetScaling_vacuum S hL]
  have hy : B T z = y := by
    change B T (U (B G.symm v)) = _
    rw [hv]
    symm
    rw [show y = pathPhysicalRotation F J D Canonical.Gate.resetEndpoint
      (B T (J.pair (T.symm x.o) (pathPacketVector R))) by
      change _ = pathPhysicalRotation F J D Canonical.Gate.resetEndpoint
        (pathResetFieldUnitary J T (J.pair (T.symm x.o) (pathPacketVector R)))
      rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair, T.apply_symm_apply]
      rfl]
    exact pathResetTransport_rotation F J D T Canonical.Gate.resetEndpoint _
  have hLimit : B G (B V z) = B P.symm (B (load w l r L 0 i) y) := by
    apply (B P).injective
    calc
      B P (B G (B V z)) = B ((V.trans G).trans P) z := by
        simp only [B, resetFieldUnitary_trans, LinearIsometryEquiv.trans_apply]
      _ = B (load w l r L 0 i) y := by
        rw [hPG]
        change pathResetFieldUnitary J (T.trans (load w l r L 0 i)) z = _
        rw [resetFieldUnitary_trans, LinearIsometryEquiv.trans_apply]
        exact congrArg (B (load w l r L 0 i)) hy
      _ = B P (B P.symm (B (load w l r L 0 i) y)) :=
        (pathResetFieldUnitary_cancel J P _).symm
  have h := pathReset_sandwichLimit S A hL b m (-1 / c.hbar) J (U.trans (B V)) v
  change Tendsto _ atTop (𝓝 (B G (B V z))) at h
  rw [hLimit] at h
  exact h

private theorem ev_unitary_pull {Y : Hilbert} (U : Unitary Y Y) (z : Y.E) (A : Op Y) :
    ev z (pullOp U A) = ev (U z) A := by
  change ⟪z, U.symm (A (U z))⟫_ℂ = _
  rw [← U.inner_map_map z, U.apply_symm_apply]
  rfl

/-- The strong centered graph of the actual noiseless marginal can be
supplied in the original fitted energy representation. The frame acts
on every density column of the loaded state. -/
theorem pathNoiselessGraph_iff_fittedGraph (w : Field x) (l : Layout) (r L : ℝ)
    (ρ : State x.H) (i : Path) (δ : ℝ) :
    PathResidual.NoiselessGraph w l r L ρ i δ ↔
      appliesRms (inFrame x.energyMap (PathResidual.loaded w l r L ρ i))
        x.F.energy.operator (L * energy x l r i) (L * δ) := by
  let σ := PathResidual.loaded w l r L ρ i
  have hLaw : stateLaw σ x.D.energy = stateLaw (inFrame x.energyMap σ) x.F.energy :=
    priceLaw (realized_energy_transport x) (pushed x.energyMap σ)
  change appliesRms σ x.D.energy.operator _ _ ↔ appliesRms (inFrame x.energyMap σ) x.F.energy.operator _ _
  simp only [PathEnergyGraph.appliesRms_iff_secondMoment, hLaw]

/-- For the original stored blank, a single bound over all fixed
truncations of the centered square on the exact finite loaded circuit
passes to its physical energy graph. The budget is in the assigned
spectral frame and retains the full original joined carrier. -/
theorem pathReset_noiselessGraph_of_loadedSandwich {f : Factors x} (hf : Assigned x f)
    (w : Field x) (R : Reset l r c) (hL : 0 < L)
    (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (A : Shear c) (e b : WhiteBasis) (m : ℕ)
    (hc : x.θ.boundary = A.boundary S e)
    (hspan : ∀ j : Paths.Slot, shift (amplitude c.hbar (R.q j)) ∈
      Submodule.span ℝ (b '' Set.Iio m))
    {K Y : Hilbert} (F : Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hDv : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4 + 4))
    {ρ : State x.H}
    (hρ : Reduced J.left.pull (pathStored_of_field_split w R F J he).blank ρ)
    (δ : ℝ)
    (budget :
      let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m (-1 / c.hbar)).trans x.J)
      let U := pathPhysicalRotation (transportSplit F T) J D Canonical.Gate.resetEndpoint
      let P := ((S.scaling L).trans x.J).trans x.energyMap
      ∀ (i : Path) (k : ℕ), ∀ᶠ n in atTop,
        let z := pathResetLoadedSandwichFinite l r S A hL b m J U (J.pair S.vac (pathPacketVector R)) i n
        let q := cost (k : ℝ) ∘ fun energy₀ : ℝ => (energy₀ / L - energy x l r i) ^ 2
        (ev (pathResetFieldUnitary J P z) (J.left.pull (x.F.energy.bounded q))).re ≤ δ ^ 2) :
    ∀ i : Path, PathResidual.NoiselessGraph w l r L ρ i δ := by
  let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m (-1 / c.hbar)).trans x.J)
  let U := pathPhysicalRotation (transportSplit F T) J D Canonical.Gate.resetEndpoint
  let P := (S.scaling L).trans x.J
  let B := pathResetFieldUnitary J
  let W := pathPhysicalRotation F J D Canonical.Gate.resetEndpoint
  let y := W (J.pair x.o (pathPacketVector R))
  let s := pathStored_of_field_split w R F J he
  intro i
  apply (PathEnergyGraph.noiselessGraph_iff_reset_reads s hρ hL i δ).mpr
  intro k
  let q := cost (k : ℝ) ∘ fun energy₀ : ℝ => (energy₀ / L - energy x l r i) ^ 2
  let Aₚ := x.D.energy.bounded q
  let A𝒻 := x.F.energy.bounded q
  let Uload := load w l r L 0 i
  have hA : pullOp x.energyMap A𝒻 = Aₚ := by
    apply ContinuousLinearMap.ext
    intro u
    have hb : IsBoundedBorel q := QG.Boson.bb_comp (costBB (Nat.cast_nonneg k)) (by fun_prop)
    change x.energyMap.symm (A𝒻 (x.energyMap u)) = Aₚ u
    rw [← transportBounded (realized_energy_transport x) hb u, x.energyMap.symm_apply_apply]
  have hread : s.blank.read (J.left.pull (pullOp Uload Aₚ)) =
      ev (B x.energyMap (B Uload y)) (J.left.pull A𝒻) := calc
    _ = ev y (J.left.pull (pullOp Uload Aₚ)) := by
      let Q := J.left.pull (pullOp Uload Aₚ)
      exact (pathPhysicalRotation_endpoint w R F J D he hD hDv Q).trans
        ((pathResetStart_read R J (pullOp W Q)).trans (ev_unitary_pull W _ Q))
    _ = ev (B Uload y) (J.left.pull Aₚ) := by
      rw [← fieldTransport_pull J Uload Aₚ, ev_unitary_pull]
    _ = _ := by rw [← hA, ← fieldTransport_pull J x.energyMap A𝒻, ev_unitary_pull]
  let f := pathResetLoadedSandwichFinite l r S A hL b m J U (J.pair S.vac (pathPacketVector R)) i
  have hlim := ((B (P.trans x.energyMap)).continuous.tendsto _).comp
    (pathReset_loadedCutLimit hf w R hL S hS A e b m hc hspan F J D i)
  have heval : B (P.trans x.energyMap) (B P.symm (B Uload y)) = B x.energyMap (B Uload y) := by
    change pathResetFieldUnitary J (P.trans x.energyMap) (B P.symm (B Uload y)) = _
    rw [resetFieldUnitary_trans, LinearIsometryEquiv.trans_apply]
    change B x.energyMap (B P (B P.symm (B Uload y))) = _
    exact congrArg (B x.energyMap) (pathResetFieldUnitary_cancel J P _)
  change Tendsto (fun n => B (P.trans x.energyMap) (f n)) atTop
    (𝓝 (B (P.trans x.energyMap) (B P.symm (B Uload y)))) at hlim
  rw [heval] at hlim
  change (s.blank.read (J.left.pull (pullOp Uload Aₚ))).re ≤ δ ^ 2
  rw [hread]
  let Q := J.left.pull A𝒻
  exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (hlim.inner ((Q.continuous.tendsto _).comp hlim))) (budget i k)

end QG.Scalar.Laboratory
