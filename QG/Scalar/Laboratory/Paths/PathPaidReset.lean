import QG.Scalar.Laboratory.Paths.PathExportPrices
import QG.Scalar.Laboratory.Paths.PathKickCore
import QG.Scalar.Laboratory.Paths.PathGateLimit
import QG.Scalar.Laboratory.NewtonOpening

/-! A single physical reset, including its field stock, fixed before all error sequences. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition Witness Oscillator Approximation
open private PathTrials.mean_mono PathTrials.memory_mono PathTrials.reading_cost_mono
  from QG.Scalar.Laboratory.Paths.PathTrials

variable {c : Constants} {x : Realized c} {l : Layout} {r : ℝ}
  {w : Field x} {R : Reset l r c}

/-- The original field and memory splits, endpoint reduction and the
actual bills on that family. The loaded cut price here precedes the wait. -/
structure PathPaidReset (w : Field x) (R : Reset l r c) where
  carrier : Hilbert
  spectator : Hilbert
  J₀ : Split x.H pathMemory carrier
  D : Split pathMemory pathMemory (oscillatorSpace (4+4))
  joinWeyl : ∀ q p u v : Coord 4,
    D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
      unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))
  joinVacuum : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4)
  F : ∀ L > (8 : ℝ), Split pathMemory spectator x.H
  fieldWeyl : ∀ L p a b, (F L p).left.pull (unitaryOp (pathMemoryWeyl a b)) =
    unitaryOp (displacement w R L a b)
  stock : ∀ L > (8 : ℝ), State x.H
  reduced : ∀ L p, Reduced J₀.left.pull
    (pathStored_of_field_split w R (F L p) J₀ (fieldWeyl L p)).blank (stock L p)
  prices : ∀ sizes h b, ErrorClass sizes h b → ∃ B > (0 : ℝ),
    ∀ᶠ n in atTop, ∀ p : 8 < sizes n,
      Canonical.Gate.PrefixCost
        (pathStored_of_field_split w R (F (sizes n) p) J₀ (fieldWeyl (sizes n) p)) (h n) B ∧
      ∀ i : Path, let ρ := inFrame (load w l r (sizes n) (h n) i) (stock (sizes n) p)
        (inFrame x.J.symm ρ).mean x.F.energy ≤ ENNReal.ofReal (B * sizes n) ∧
        ρ.mean x.D.energy ≤ ENNReal.ofReal (B * sizes n)

def PathPaidReset.stored (P : PathPaidReset w R) (L : ℝ) (p : 8 < L) :
    Canonical.Paths.Stored w R L :=
  pathStored_of_field_split w R (P.F L p) P.J₀ (P.fieldWeyl L p)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The assigned boundary and true/free upper form supply the complete
prefix price, including both ordinary and true means of the perturbed load. -/
def pathPaidReset {f : Factors x} (hf : Assigned x f)
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v)) :
    PathPaidReset w R := by
  apply Classical.choice
  obtain ⟨Y, K, J₀, D, E₀, B₀, F, he, hE₀, hB₀, hD, hDv, stock, hprice⟩ :=
    pathReset_memory_family hf w R S A e hc hs hC₀ form
  obtain ⟨energy, number⟩ := pathHalfMeanShift_of_fock S hs
  refine ⟨⟨Y, K, J₀, D, hD, hDv, F, he, stock, fun L p => (hprice L p).2.1,
    pathReset_prefixCost_family hf w R S A e hc hs J₀ F he stock
      hC₀ hE₀ hB₀.le form ?_ energy number⟩⟩
  intro L p
  obtain ⟨memory, reduced, paid, angles⟩ := hprice L p
  exact ⟨memory, reduced, paid, pathReset_endpointCutMean w R (F L p) J₀ D
    (he L p) hD hDv (stock L p) reduced (fun θ _ ρ hρ => (angles θ ρ hρ).1)⟩

/-- The only additional energy price needed by the physical gate.
It concerns four field reductions immediately before the first meter. -/
def PathPaidReset.waitPrice (P : PathPaidReset w R) : Prop :=
  ∀ sizes h b, ErrorClass sizes h b → ∀ T > (0 : ℝ), ∃ B ≥ (0 : ℝ),
    ∀ᶠ n in atTop, ∀ (p : 8 < sizes n) (τ : ℝ), |τ| ≤ T → ∀ i : Path,
      (inFrame x.J.symm (inFrame ((load w l r (sizes n) (h n) i).trans
        (x.wait (τ / sizes n + b n))) (P.stock (sizes n) p))).mean x.F.energy ≤
        ENNReal.ofReal (B * sizes n)

private theorem prefix_mono {L B C : ℝ} {s : Canonical.Paths.Stored w R L}
    {h : Path → Test} (paid : Canonical.Gate.PrefixCost s h B)
    (hL : 0 < L) (hC : B ≤ C) : Canonical.Gate.PrefixCost s h C := by
  obtain ⟨reset, ⟨gates, full, encoding⟩, ⟨stock, law, price⟩, loads⟩ := paid
  have henergy := mul_le_mul_of_nonneg_right hC hL.le
  have hnumber := mul_le_mul_of_nonneg_right hC (sq_nonneg L)
  refine ⟨PathTrials.memory_mono reset hC hL, ⟨gates, full, fun t ht v hv k hk => ?_⟩,
    ⟨stock, law, PathTrials.mean_mono price (div_le_div_of_nonneg_right hC hL.le)⟩, ?_⟩
  · exact ⟨(encoding t ht v hv k hk).1.trans henergy,
      (encoding t ht v hv k hk).2.trans hnumber⟩
  · intro i t ht e he
    obtain ⟨ρ, hρ, energy, ρ₀, law₀, number⟩ := loads i t ht e he
    exact ⟨ρ, hρ, PathTrials.mean_mono energy henergy, ρ₀, law₀, PathTrials.mean_mono number hnumber⟩

set_option maxHeartbeats 800000 in
/-- All physical prices use one bound chosen before accuracy. Both the
comparison and the export operate on the field stock of the original blank. -/
theorem PathPaidReset.gateLimit_of_core {f : Factors x} (hf : Assigned x f)
    (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (P : PathPaidReset w R)
    (hphase : delta x l r ≠ 0)
    (core : ∀ (T : ℝ) (sizes : ℕ → ℝ), Tendsto sizes atTop atTop →
      ∀ a : Label, BoundedLabel c.hbar a → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ (i : Path) (σ : ℝ), |σ| ≤ T →
          ‖pathResetComovingWait S w l r (sizes n) i σ (S.expVec (amplitude c.hbar a)) -
            forward c.hbar σ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε)
    (paid : P.waitPrice) : Canonical.Gate.GateLimit w R := by
  refine gateLimit_of_comparison_and_prices P.stored hphase ?_ ?_
  · intro sizes h d herr T hT
    obtain ⟨B, hB, hpre⟩ := P.prices sizes h d herr
    obtain ⟨M, hM, hwait⟩ := paid sizes h d herr T hT
    obtain ⟨D, _, hread⟩ := pathExport_readingCost w R S A b hc hs hC₀ hM form
    refine ⟨max B D, hB.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hpre, hwait] with n hn hw p
    have hL : 1 ≤ sizes n := by linarith
    have hL₀ := zero_lt_one.trans_le hL
    refine ⟨prefix_mono (hn p).1 hL₀ (le_max_left _ _), fun τ hτ => ?_⟩
    exact PathTrials.reading_cost_mono
      (hread hL (P.stored (sizes n) p) (P.stock (sizes n) p) (P.reduced _ p) (h n)
        (τ / sizes n + d n) (hw p τ hτ)) hL₀.le (le_max_right _ _)
  · intro sizes h d herr T _
    exact pathReset_eventually_comparison_of_core hf w R S hs A b hc herr
      P.F P.J₀ P.D P.fieldWeyl P.joinWeyl P.joinVacuum T (core (T+1) sizes herr.1)
      (fun n p => P.stock (sizes n) p) (Eventually.of_forall fun n p => P.reduced _ p)

/-- The moving Newton kick at strength 1/L supplies the coherent core
for this same paid family. -/
theorem PathPaidReset.gateLimit {f : Factors x} (hf : Assigned x f)
    (e : Canonical.Background x) (kicks : NewtonKicks w e)
    (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (P : PathPaidReset w R)
    (hphase : delta x l r ≠ 0)
    (hsmall : ∀ i : Path, smallData x.Q.cutoff.chart.radius (jointLoad l r i) ∧
      xNorm 6 (energyData c (jointLoad l r i)) < e.small)
    (paid : P.waitPrice) : Canonical.Gate.GateLimit w R :=
  P.gateLimit_of_core hf S A b hc hs hC₀ form hphase
    (pathReset_comovingWait_core_of_opening hf w e kicks S A b hc l r hsmall) paid

/-- The frozen entanglement conclusion at the measured Newton constant,
using the two calibration tests and the pre-meter energy of the same
explicitly constructed physical resets on every small layout. -/
theorem entanglement_of_opening_and_waitPrice {f : Factors x} (hf : Assigned x f)
    (w : Field x) (e : Canonical.Background x) (kicks : NewtonKicks w e)
    (rays : ∀ p q a E, calibrationData p q a E → NewtonCalibrationTerminalRMS w e p q a E)
    (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (wait : ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c,
      (pathPaidReset hf w R S A b hc hs hC₀ form).waitPrice) :
    Canonical.Entanglement w c.G := by
  apply entanglement_of_gateLimits (newton_calibration_of_kicks_and_terminal_rms w e kicks rays)
  intro l
  filter_upwards [wait l, eventually_pathReset_opening_small e l,
    path_delta_eventually_neg x l c.gravity (path_cross_pos l)
      (path_delta_quartic_expansion x l)] with r hw hsmall hneg R
  exact (pathPaidReset hf w R S A b hc hs hC₀ form).gateLimit hf e kicks S A b hc hs hC₀
    form hneg.ne hsmall (hw R)

end QG.Scalar.Laboratory
