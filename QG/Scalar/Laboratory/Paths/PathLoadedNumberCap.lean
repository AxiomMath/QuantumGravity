
import QG.Scalar.Laboratory.Paths.PathFractionalCut
import QG.Scalar.Laboratory.Resets.PathResetReads
import QG.Scalar.Laboratory.Resets.PathResetLoadedBlank
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! Capped cut number on the exact finite loaded reset and its stored limit. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness Records Spectral
open private splitLeft_mul from QG.Scalar.Laboratory.Resets.PathResetReads
open private fieldTransport_pull from QG.Scalar.Laboratory.Resets.PathResetTransport
open private ev_unitary_pull from QG.Scalar.Laboratory.Resets.PathResetLoadedBlank

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}

private theorem pathCap_scaling (F : Fock x.H c.hbar) (hL : 0 < L) {k : ℝ} (hk : 0 ≤ k) :
    pullOp (F.scaling L).symm (F.number.bounded (cost k)) = F.number.bounded (cost k) := by
  apply ContinuousLinearMap.ext
  intro v
  let P := F.scaling L
  let A := F.number.bounded (cost k)
  have ht : Transported F.number F.number P :=
    fun s hs z => (QG.Scalar.Integration.fock_number_scaling F hL hs z).symm
  change P (A (P.symm v)) = A v
  rw [transportBounded ht (costBB hk), P.apply_symm_apply]

/-- A capwise uniform bound on the finite loaded reset circuits passes to
the original stored blank, including dilation back from the comoving chart.
The blank, memory and spectator are those of the exact physical reset. -/
theorem pathReset_loadedNumberCap_of_sandwich {f : Factors x} (hf : Assigned x f)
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
    {B : ℝ}
    (budget : let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m (-1 / c.hbar)).trans x.J)
      let U := pathPhysicalRotation (transportSplit F T) J D Canonical.Gate.resetEndpoint
      ∀ (i : Path) (k : ℝ), 0 < k → ∀ᶠ n in atTop,
        (ev (pathResetLoadedSandwichFinite l r S A hL b m J U (J.pair S.vac (pathPacketVector R)) i n)
          (J.left.pull (x.F.number.bounded (cost k)))).re ≤ B * L ^ 2) :
    let s := pathStored_of_field_split w R F J he
    ∀ (i : Path) (k : ℝ), 0 < k →
      let U := s.J.left.pull (unitaryOp (load w l r L 0 i))
      let T := pullOp x.J.symm (x.F.number.bounded (cost k))
      (s.blank.read (U.adjoint * s.J.left.pull T * U)).re ≤ B * L ^ 2 := by
  let s := pathStored_of_field_split w R F J he
  let P := (S.scaling L).trans x.J
  let W := pathPhysicalRotation F J D Canonical.Gate.resetEndpoint
  let y := W (J.pair x.o (pathPacketVector R))
  let V := pathResetFieldUnitary J
  intro _ i k hk U T
  let Q := x.F.number.bounded (cost k)
  let Lᵢ := load w l r L 0 i
  have hscale : x.F.scaling L = S.scaling L := by rw [hS]; rfl
  have hp : pullOp P.symm Q = T := by
    let C := (S.scaling L).symm
    have hC : pullOp C Q = Q := by
      simpa only [C, hscale] using pathCap_scaling x.F hL hk.le
    have hs : pullOp P.symm Q = pullOp x.J.symm (pullOp C Q) := by
      ext v
      rfl
    rw [hs, hC]
  change (s.blank.read ((J.left.pull (unitaryOp Lᵢ)).adjoint * J.left.pull T *
    J.left.pull (unitaryOp Lᵢ))).re ≤ _
  rw [← pullAdjoint J.left.toOperation, ← splitLeft_mul, ← splitLeft_mul, show (unitaryOp Lᵢ).adjoint = unitaryOp Lᵢ.symm from Lᵢ.adjoint_eq_symm]
  change (s.blank.read (J.left.pull (pullOp Lᵢ T))).re ≤ _
  let Z := J.left.pull (pullOp Lᵢ T)
  have hRead : s.blank.read Z = ev (V P.symm (V Lᵢ y)) (J.left.pull Q) := calc
    _ = ev y Z :=
      (pathPhysicalRotation_endpoint w R F J D he hD hDv Z).trans
        ((pathResetStart_read R J (pullOp W Z)).trans (ev_unitary_pull W _ Z))
    _ = _ := by
      change ev y (J.left.pull (pullOp Lᵢ T)) = _
      rw [← fieldTransport_pull J Lᵢ T, ev_unitary_pull, ← hp, ← fieldTransport_pull J P.symm Q,
        ev_unitary_pull]
  change (s.blank.read Z).re ≤ _
  rw [hRead]
  have hlim := pathReset_loadedCutLimit hf w R hL S hS A e b m hc hspan F J D i
  change Tendsto _ atTop (𝓝 (V P.symm (V Lᵢ y))) at hlim
  let E := J.left.pull Q
  exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (hlim.inner ((E.continuous.tendsto _).comp hlim))) (budget i k hk)

end QG.Scalar.Laboratory
