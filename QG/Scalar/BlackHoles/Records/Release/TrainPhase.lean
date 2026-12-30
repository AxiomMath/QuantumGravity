import QG.Scalar.BlackHoles.Records.Release.TrainProjection
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase

/-! Wick polynomial and ordered phase of the original retained train reset. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Canonical.TrainTransfer

namespace QG.Scalar.Records.RetainedTrain

open QG.Scalar.Binding.ReceiptCubicSquare (difference difference_swap₁ difference_swap₂
  summable_projectedDifference)
open private center center_eq_wick trace_difference from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase
open private wickCubic_sub from QG.Scalar.Laboratory.Resets.FiniteResetPolynomial
open QG.Recognition (wave)

set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {m n : ℕ} {packet : Fin m → Amp}

/-- Original-basis coefficients of the projected polarization. The phase
multiplies this Wick cubic by the parameter `-1 / c.hbar`. -/
def trainCubicCoeff (A : Shear c) (packet : Fin m → Amp) (b : WhiteBasis)
    (i j k : ℕ) : ℝ :=
  difference A (trainProjection packet) (b i) (b j) (b k)

/-- The train tensor in the dimensionless phase convention. -/
def trainPhaseTensor (A : Shear c) (packet : Fin m → Amp)
    (u v w : realFrameSpace) : ℝ :=
  (6 / c.hbar) * difference A (trainProjection packet) u v w

/-- Scaling the original white third differential by `R / hbar` before
subtracting the complement gives the stated `R⁻¹` tensor identity. -/
theorem trainPhaseTensor_eq_inv_scale (A : Shear c) (packet : Fin m → Amp)
    {R : ℝ} (hR : R ≠ 0) (u v w : realFrameSpace) :
    let T := fun a b d => (6 * R / c.hbar) * A.A a b d
    let Q := fun a => a - trainProjection packet a
    trainPhaseTensor A packet u v w = R⁻¹ * (T u v w - T (Q u) (Q v) (Q w)) := by
  dsimp [trainPhaseTensor, difference]
  field_simp [hR, c.quantum.ne']

private theorem contracted_diagonal (A : Shear c) (hv : ∀ i, Amplitude (packet i))
    (reset : Reset x packet) (u : realFrameSpace) (f : Amp) (he : frameRep u =ᵐ[volume] f) :
    contracted c A.cut reset.project f =
      difference A (trainProjection packet) u u u := by
  have ha : Amplitude f := by
    refine ⟨fun i => (memLp_congr_ae (he.fun_comp fun a => a i)).mp ((frameRep_real u).1.1 i), ?_⟩
    filter_upwards [(frameRep_real u).1.2, he] with k hk heq
    exact heq ▸ hk
  have hf : RealSection f :=
    ⟨ha, ((realMate_congr he).symm.trans (frameRep_real u).2).trans he⟩
  have hp := resetProject_rep hv reset u he hf
  have hw := white_congr c.hbar he
  have hproj := white_congr c.hbar hp
  change primitive c A.cut (white c.hbar f) -
    primitive c A.cut (white c.hbar (f - reset.project f)) = _
  rw [white_sub, A.diag_of_ae hw, A.diag_sub hw hproj]
  rfl

/-- In the actual boundary basis the frozen finite-difference Wick trace
equals the finite prefix of the train tensor. -/
theorem resetWickAction_eq_prefix (A : Shear c) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (hv : ∀ i, Amplitude (packet i)) (reset : Reset x packet) (z : Fin n → ℝ) :
    wickAction x reset.project z = wickCubicPrefix (trainCubicCoeff A packet b) n z := by
  let P := trainProjection packet
  let Q := fun u : realFrameSpace => u - P u
  let v := QG.Boson.assemble b z
  have hAdd (u w : realFrameSpace) : Q (u + w) = Q u + Q w := by
    simp only [Q, map_add]
    abel
  have hSub (u w : realFrameSpace) : Q (u - w) = Q u - Q w := by
    simp only [Q, map_sub]
    abel
  have hSum : Q v = ∑ j : Fin n, z j • Q (b j.val) := by
    have hScalar (j : Fin n) : P (z j • b j.val) = z j • P (b j.val) := P.map_smulₛₗ _ _
    simp only [v, Q, QG.Boson.assemble, map_sum, hScalar, ← Finset.sum_sub_distrib, smul_sub]
  have h := contracted_diagonal A hv reset v _ (frameRep_assemble b z)
  have hp (j : Fin n) := contracted_diagonal A hv reset (v + b j.val)
    (combination (QG.Boson.frame b) z + QG.Boson.frame b j.val)
    ((frameRep_add v (b j.val)).trans ((frameRep_assemble b z).add EventuallyEq.rfl))
  have hm (j : Fin n) := contracted_diagonal A hv reset (v - b j.val)
    (combination (QG.Boson.frame b) z - QG.Boson.frame b j.val)
    ((frameRep_sub v (b j.val)).trans ((frameRep_assemble b z).sub EventuallyEq.rfl))
  have hc (u : realFrameSpace) : difference A P u u u = A.A u u u - A.A (Q u) (Q u) (Q u) := rfl
  dsimp only [wickAction]
  rw [hCut, hBasis, h]
  simp_rw [hp, hm]
  change difference A P v v v - ∑ j : Fin n, (difference A P (v + b j.val) (v + b j.val)
    (v + b j.val) + difference A P (v - b j.val) (v - b j.val) (v - b j.val) -
    2 * difference A P v v v) / 2 = _
  calc
    _ = center A (fun j : Fin n => b j.val) z - center A (fun j : Fin n => Q (b j.val)) z := by
      simp only [hc, hAdd, hSub, center, ← hSum, ← show v = ∑ j : Fin n, z j • b j.val from rfl]
      apply trace_difference
    _ = _ := by
      rw [center_eq_wick A (fun j : Fin n => b j.val) z,
        center_eq_wick A (fun j : Fin n => Q (b j.val)) z, wickCubic_sub]
      rfl

/-- The phase action in the fixed prefix is one sixth of the Wick
polynomial of the dimensionless tensor. -/
theorem resetWickAction_div_hbar (A : Shear c) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (hv : ∀ i, Amplitude (packet i)) (reset : Reset x packet) (z : Fin n → ℝ) :
    wickAction x reset.project z / c.hbar =
      wickCubicPrefix (fun i j k => trainPhaseTensor A packet (b i) (b j) (b k)) n z / 6 := by
  rw [resetWickAction_eq_prefix A b hCut hBasis hv reset]
  simp only [wickCubicPrefix, wickCubic, trainPhaseTensor, mul_assoc, ← Finset.mul_sum,
    trainCubicCoeff]
  ring

/-- The square summability holds in the original boundary basis. -/
theorem trainCubicCoeff_summable (A : Shear c) (packet : Fin m → Amp) (b : WhiteBasis) :
    Summable (fun p : ℕ × ℕ × ℕ => (trainCubicCoeff A packet b p.1 p.2.1 p.2.2) ^ 2) :=
  summable_projectedDifference A b (trainWhiteSpan packet)

/-- Strong convergence identifies the installed phase with the original
boundary-basis cylinders once the spectral charts agree. -/
theorem resetPhase_prefix_tendsto (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    (hv : ∀ i, Amplitude (packet i)) (reset : Reset x packet) (v : x.H.E) :
    Tendsto (fun n : ℕ => x.J (S.cylinder b
      (wickCubic_measurable (fun i j k : Fin n => trainCubicCoeff A packet b i.val j.val k.val))
      (-1 / c.hbar) (x.J.symm v))) atTop (𝓝 (reset.phase v)) := by
  apply (reset.wick v).congr
  intro n
  rw [S.cylinder_apply, hJoint n]
  have hFun : wave (-1 / c.hbar) ∘ wickCubicPrefix (trainCubicCoeff A packet b) n =
      (fun z => forward c.hbar 1 (wickAction x reset.project z)) := by
    funext z
    rw [resetWickAction_eq_prefix A b hCut hBasis hv reset]
    change wave (-1 / c.hbar) (wickCubicPrefix (trainCubicCoeff A packet b) n z) =
      forward c.hbar 1 (wickCubicPrefix (trainCubicCoeff A packet b) n z)
    simp only [wave, forward, one_mul]
    congr 1
    push_cast
    ring
  exact congrArg (fun f => x.J ((S.joint b n).bounded f (x.J.symm v))) hFun.symm

/-- Any unitary obtained from the same strong cylinder limit is the
ordinary-coordinate representative of the reset's installed phase. -/
theorem resetPhase_eq_of_prefix_limit (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    (hv : ∀ i, Amplitude (packet i)) (reset : Reset x packet) (V : Unitary x.H x.H)
    (hV : ∀ w, Tendsto (fun n : ℕ => S.cylinder b
      (wickCubic_measurable (fun i j k : Fin n => trainCubicCoeff A packet b i.val j.val k.val))
      (-1 / c.hbar) w) atTop (𝓝 (V w))) :
    reset.phase = (x.J.symm.trans V).trans x.J := by
  ext v
  exact tendsto_nhds_unique (resetPhase_prefix_tendsto A S b hCut hBasis hJoint hv reset v)
    ((x.J.continuous.tendsto _).comp (hV (x.J.symm v)))

/-- The physical branch phases the incoming field by the inverse, exchanges
with the frozen blank, then phases the reset field. -/
theorem resetFinish_true_ordered (reset : Reset x packet) (v : x.H.E) :
    reset.finish true v = reset.split.left.pull (unitaryOp reset.phase)
      (reset.exchange (reset.split.pair (reset.phase.symm v) (reset.basis 0))) := by
  simp only [Reset.finish, ite_true]
  rw [← QG.Witness.pullAdjoint reset.split.left.toOperation,
    show (unitaryOp reset.phase).adjoint = unitaryOp reset.phase.symm from reset.phase.adjoint_eq_symm,
    reset.split.first]
  rfl

end QG.Scalar.Records.RetainedTrain
