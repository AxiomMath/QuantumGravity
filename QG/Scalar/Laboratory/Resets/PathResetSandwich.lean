import QG.Scalar.Laboratory.Paths.PathComovingGauge
import QG.Scalar.Laboratory.Resets.PathResetTransport

/-! Strong convergence of the two actual finite phases around a fixed
ordinary reset rotation, on the same joint field and memory carrier. -/

noncomputable section
open Filter
open scoped ENNReal InnerProductSpace Topology
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition Witness Records

/-- The dilation-conjugated unitary used for both signs of the cut phase. -/
def pathResetComovingPhase {c : Constants} {H : Hilbert} (S : Sectors H)
    (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (m : ℕ) (t : ℝ) :
    Unitary H H :=
  ((S.scaling L).trans (pathSelectedGauge S A hL b m t)).trans (S.scaling L).symm

private theorem pathResetComovingPhase_inverse {c : Constants} {H : Hilbert}
    (S : Sectors H) (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (m : ℕ) (t : ℝ) :
    (pathResetComovingPhase S A hL b m t).symm =
      pathResetComovingPhase S A hL b m (-t) := by
  have hi := resetGauge_inverse A (resetPhysicalBasis hL b) m S
    (finiteResetCubic_convergence A (resetPhysicalBasis hL b) m) t
  ext v
  change (S.scaling L).symm ((pathSelectedGauge S A hL b m t).symm (S.scaling L v)) =
    (S.scaling L).symm (pathSelectedGauge S A hL b m (-t) (S.scaling L v))
  rw [pathSelectedGauge, pathSelectedGauge, hi]

private theorem resetAmplify_tendsto {H Y : Hilbert} (J : Split H pathMemory Y)
    {A : ℕ → Unitary H H} {B : Unitary H H}
    (h : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (B v))) (v : Y.E) :
    Tendsto (fun n => pathResetFieldUnitary J (A n) v) atTop
      (𝓝 (pathResetFieldUnitary J B v)) := by
  apply strongOnTotal (pairTotal J) (fun n => pathResetFieldUnitary J (A n))
    (pathResetFieldUnitary J B) _ v
  rintro ⟨a,y⟩
  simp only [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
  exact ((pairWith J y).continuous.tendsto (B a)).comp (h a)

/-- The finite reset with the masked coefficient tensor at dimension `n`.
The same ordinary rotation is used for every prefix and the same spectator
is carried through both phases. -/
def pathResetSandwichFinite {c : Constants} {H Y : Hilbert} (S : Sectors H)
    (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (m : ℕ) (t : ℝ)
    (J : Split H pathMemory Y) (U : Unitary Y Y) (v : Y.E) (n : ℕ) : Y.E :=
  let B (i j k : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val j.val k.val
  pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) t)
    (U (pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) (-t)) v))

/-- The actual amplified two-sided finite phases converge strongly after
insertion of a fixed intervening rotation, for every starting vector. -/
theorem pathReset_sandwichLimit {c : Constants} {H Y : Hilbert} (S : Sectors H)
    (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (m : ℕ) (t : ℝ)
    (J : Split H pathMemory Y) (U : Unitary Y Y) (v : Y.E) :
    let G := pathResetComovingPhase S A hL b m t
    Tendsto (pathResetSandwichFinite S A hL b m t J U v) atTop
      (𝓝 (pathResetFieldUnitary J G (U (pathResetFieldUnitary J G.symm v)))) := by
  intro G
  rw [show G.symm = pathResetComovingPhase S A hL b m (-t) from
    pathResetComovingPhase_inverse S A hL b m t]
  exact unitary_tendsto_apply
    (resetAmplify_tendsto J (pathSelectedGauge_comoving S A hL b m t))
    ((U.continuous.tendsto _).comp
      (resetAmplify_tendsto J (pathSelectedGauge_comoving S A hL b m (-t)) v))

private theorem resetFieldUnitary_trans {H Y : Hilbert} (J : Split H pathMemory Y)
    (A B : Unitary H H) :
    pathResetFieldUnitary J (A.trans B) = (pathResetFieldUnitary J A).trans
      (pathResetFieldUnitary J B) := by
  apply unitaryOnTotal (pairTotal J)
  rintro ⟨a,y⟩
  simp only [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair,
    LinearIsometryEquiv.trans_apply]
  rfl

/-- For the same physical reset at an arbitrary angle, it suffices to
bound the truncated free energy of the two-sided finite-prefix circuit
in the actual energy frame. The bound can hold eventually at each fixed
truncation. The physical inverse-scale price follows by lower semicontinuity. -/
theorem pathReset_physicalMean_of_sandwich {c : Constants} {x : Realized c}
    {l : Layout} {r L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    (S : Sectors x.H) (hs : x.F = S.fock c.hbar) (A : Shear c)
    (b : WhiteBasis) (m : ℕ) (R : Reset l r c) {K Y : Hilbert}
    (F : Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (Approximation.oscillatorSpace (4+4)))
    (θ : Paths.Slot → ℝ) (ρ : State x.H)
    (hρ : Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull)
      (pathResetStart R J) ρ)
    (budget :
      let t := -1 / c.hbar
      let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m t).trans x.J)
      let E := (S.scaling L).trans (x.J.trans (x.energyMap.trans (x.F.scaling L).symm))
      let U := pathPhysicalRotation (transportSplit F T) J D θ
      let v := J.pair ((S.scaling L).symm (x.J.symm x.o)) (pathPacketVector R)
      ∀ d > (0 : ℝ), ∀ᶠ n in atTop,
        (ev (pathResetFieldUnitary J E (pathResetSandwichFinite S A hL b m t J U v n))
          (J.left.pull (x.F.energy.bounded (cost d)))).re ≤ B) :
    MeanBound ρ x.D.energy (B/L) := by
  let t := -1 / c.hbar
  let G := pathResetComovingPhase S A hL b m t
  let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m t).trans x.J)
  let P := x.energyMap.trans (x.F.scaling L).symm
  let E := (S.scaling L).trans (x.J.trans P)
  let U := pathPhysicalRotation (transportSplit F T) J D θ
  let v := J.pair ((S.scaling L).symm (x.J.symm x.o)) (pathPacketVector R)
  have hE : G.trans E = T.trans P := by
    apply LinearIsometryEquiv.ext
    intro a
    change P (x.J (S.scaling L ((S.scaling L).symm
      (pathSelectedGauge S A hL b m t (S.scaling L a))))) =
      P (x.J (pathSelectedGauge S A hL b m t (S.scaling L a)))
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hv : pathResetFieldUnitary J G.symm v =
      J.pair (T.symm x.o) (pathPacketVector R) := by
    rw [show v = J.pair ((S.scaling L).symm (x.J.symm x.o)) (pathPacketVector R) from rfl]
    rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
    congr 1
    change (S.scaling L).symm ((pathSelectedGauge S A hL b m t).symm
      (S.scaling L ((S.scaling L).symm (x.J.symm x.o)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have ht := ((pathResetFieldUnitary J E).continuous.tendsto _).comp
    (pathReset_sandwichLimit S A hL b m t J U v)
  have hl : Tendsto (fun n => pathResetFieldUnitary J E
      (pathResetSandwichFinite S A hL b m t J U v n)) atTop
      (𝓝 (pathResetFieldUnitary J (T.trans P) (U (J.pair (T.symm x.o) (pathPacketVector R)))) ) := by
    rw [← hE, resetFieldUnitary_trans J G E, ← hv]
    exact ht
  apply pathResetTransport_physicalMeanBound D hL hB S hs R F J T θ ρ hρ
  dsimp only
  intro d hd
  apply ENNReal.ofReal_le_ofReal
  let Q := J.left.pull (x.F.energy.bounded (cost d))
  exact le_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp
      (hl.inner ((Q.continuous.tendsto _).comp hl))) (budget d hd)

end QG.Scalar.Laboratory
