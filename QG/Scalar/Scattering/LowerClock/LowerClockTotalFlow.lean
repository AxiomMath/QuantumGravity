import QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal
import QG.Scalar.Scattering.Collision.Generators.FullBandCompression

/-! Realization of the physical total lower anticommutator by the count group
and the bounded ordinary perturbation on the same lab-energy band. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass
open Canonical.LowerClock (low low_boundedEnergy low_finiteCount
  totalRadial totalRadial_core totalRadial_skew totalAction)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {full : Bool}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution
open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private lowerClock_coreK from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal

private def lowerClock_radialCore (T : Carrier x ϑ w) (B : ℝ)
    (u : collisionCoreSubmodule x) : collisionCoreSubmodule x :=
  ⟨totalRadial T B u, totalRadial_core T B u.property⟩

private theorem lowerClock_radial_count (T : Carrier x ϑ w) (B : ℝ)
    {n : ℕ} {u : x.H.E} (hu : finiteCount x n u) : finiteCount x n (totalRadial T B u) :=
  low_finiteCount B (UpperClock.carrier_finiteCount T n (low_finiteCount B hu))

private theorem lowerClock_radial_right_cut (T : Carrier x ϑ w) (B : ℝ) (u : x.H.E) :
    totalRadial T B (x.F.energy.P (Iic B) u) = totalRadial T B u := by
  have h : low x B * x.F.energy.P (Iic B) = low x B := by
    rw [low, ← x.F.energy.inter _ _ measurableSet_Ioo measurableSet_Iic,
      inter_eq_left.mpr (fun _ h => h.2.le)]
  change low x B (T.op ((low x B * x.F.energy.P (Iic B)) u)) =
    low x B (T.op (low x B u))
  rw [h]

private def lowerClock_anti (D K : Op x.H) : Op x.H :=
  (-(1/4 : ℂ)) • (D * K + K * D)

private theorem lowerClock_anti_skew {D K : Op x.H} (hD : star D = -D)
    (hK : IsSelfAdjoint K) : star (lowerClock_anti D K) = -lowerClock_anti D K := by
  simp only [lowerClock_anti, star_smul, star_neg, star_div₀, star_one, star_ofNat, star_add,
    star_mul, hK.star_eq, hD, mul_neg, neg_mul]
  rw [← neg_add, add_comm (K * D), smul_neg]

private theorem lowerClock_selfAdjoint_of_skew {D : Op x.H} (hD : star D = -D) :
    IsSelfAdjoint ((-Complex.I) • D) := by
  change star ((-Complex.I) • D) = (-Complex.I) • D
  rw [star_smul, hD, star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_neg, neg_smul]

private theorem lowerClock_anti_norm (D K : Op x.H) :
    ‖lowerClock_anti D K‖ ≤ ‖D‖ * ‖K‖ := by
  rw [lowerClock_anti, norm_smul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  calc
    _ ≤ (1 / 4) * (‖D * K‖ + ‖K * D‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 4) * (‖D‖ * ‖K‖ + ‖K‖ * ‖D‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (by norm_num)
    _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg D) (norm_nonneg K)]

private def lowerClock_baseCompression (L : OneStepCollisionLift x) (T : Carrier x ϑ w)
    (B : ℝ) (N : ℕ) : Op x.H :=
  (-Complex.I) • lowerClock_anti (totalRadial T B) (L.compression B N)

private def lowerClock_baseAction (L : OneStepCollisionLift x) (T : Carrier x ϑ w)
    (B : ℝ) (u : collisionCoreSubmodule x) : x.H.E :=
  (-(1/4 : ℂ)) • (totalRadial T B (L.operator (energyCutCore B u)) +
    L.operator (lowerClock_radialCore T B u))

private theorem lowerClock_energyCut_count (B : ℝ) (u : collisionCoreSubmodule x) {n : ℕ}
    (hu : finiteCount x n u) : finiteCount x n (energyCutCore B u) := by
  rw [energyCutCore_coe, x.F.totalEnergy _ measurableSet_Iic]
  exact charge_cut_count (measurable_fst measurableSet_Iic) hu

private theorem lowerClock_baseCompression_eq (L : OneStepCollisionLift x) (T : Carrier x ϑ w)
    (B : ℝ) (u : collisionCoreSubmodule x) {N n : ℕ} (hu : finiteCount x n u) (hN : n+1 ≤ N) :
    lowerClock_baseCompression L T B N u = (-Complex.I) • lowerClock_baseAction L T B u := by
  let D := totalRadial T B
  let r := lowerClock_radialCore T B u
  have hrE : boundedEnergy x B r := low_boundedEnergy B _
  have hrN : finiteCount x n r := lowerClock_radial_count T B hu
  have hr := L.compression_eq_core r hrE hrN hN
  have hu' := L.compression_eq_core (energyCutCore B u) (energyCutCore_mem B u)
    (lowerClock_energyCut_count B u hu) hN
  rw [energyCutCore_coe, L.compression_apply_energyCut] at hu'
  change (-Complex.I) • ((-(1/4 : ℂ)) • (D (L.compression B N u) + L.compression B N r)) = _
  rw [hr, hu']
  rfl

private theorem lowerClock_baseAction_count (L : OneStepCollisionLift x) (T : Carrier x ϑ w)
    (B : ℝ) (u : collisionCoreSubmodule x) {n : ℕ} (hu : finiteCount x n u) :
    finiteCount x (n+1) (lowerClock_baseAction L T B u) := by
  let r := lowerClock_radialCore T B u
  have h₁ := lowerClock_radial_count T B (L.count (energyCutCore B u) (lowerClock_energyCut_count B u hu))
  have h₂ := L.count r (lowerClock_radial_count T B hu : finiteCount x n r)
  unfold finiteCount at *
  rw [lowerClock_baseAction, map_smul, map_add, h₁, h₂]

private theorem lowerClock_baseCompression_cut (L : OneStepCollisionLift x)
    (T : Carrier x ϑ w) (B : ℝ) (N : ℕ) (u : x.H.E) :
    lowerClock_baseCompression L T B N (x.F.energy.P (Iic B) u) =
      lowerClock_baseCompression L T B N u := by
  simp only [lowerClock_baseCompression, lowerClock_anti, smul_apply, add_apply, mul_apply_eq_comp,
    L.compression_apply_energyCut, lowerClock_radial_right_cut]

private def lowerClock_countInput (B : ℝ) {n : ℕ} (u : x.H.E) (hu : finiteCount x n u) :
    collisionCoreSubmodule x :=
  ⟨x.F.energy.P (Iic B) u, by
    have h := collisionCore_project_mem x n B u
    change x.F.energy.P (Iic B) (x.F.number.P (Iic (n : ℝ)) u) ∈ collisionCore x at h
    rw [show x.F.number.P (Iic (n : ℝ)) u = u from hu] at h
    exact h⟩

private theorem lowerClock_countInput_count (B : ℝ) {n : ℕ} (u : x.H.E)
    (hu : finiteCount x n u) : finiteCount x n (lowerClock_countInput B u hu) := by
  change finiteCount x n (x.F.energy.P (Iic B) u)
  rw [x.F.totalEnergy _ measurableSet_Iic]
  exact charge_cut_count (measurable_fst measurableSet_Iic) hu

private def lowerClock_baseCountAction (L : OneStepCollisionLift x) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) : FiniteCount.Action x.H where
  core := occupationBelow x
  mono := fun _ _ h v hv => (mem_occupationBelow _ _).mpr
    (finiteCount_mono h ((mem_occupationBelow _ _).mp hv))
  dense := (dense_collisionCore x).mono (by
    rintro u ⟨n, _, _, hn⟩
    exact mem_iUnion.mpr ⟨n, (mem_occupationBelow n u).mpr hn⟩)
  compression := lowerClock_baseCompression L T B
  selfAdjoint := fun N => lowerClock_selfAdjoint_of_skew
    (lowerClock_anti_skew (totalRadial_skew T B hT) (L.compression_selfAdjoint B N))
  C := 1 + ‖totalRadial T B‖ * L.compressionConstant B
  C_pos := by positivity [L.compressionConstant_pos B]
  norm_le := fun N => by
    rw [lowerClock_baseCompression, norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc
      _ ≤ ‖totalRadial T B‖ * ‖L.compression B N‖ := lowerClock_anti_norm _ _
      _ ≤ ‖totalRadial T B‖ * (L.compressionConstant B * ((N : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (L.compression_norm_le B N) (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith
  propagate := by
    intro N n u hN hu
    let hn := (mem_occupationBelow n u).mp hu
    let v := lowerClock_countInput B u hn
    have hv := lowerClock_countInput_count B u hn
    rw [← lowerClock_baseCompression_cut L T B N u]
    change lowerClock_baseCompression L T B N v ∈ occupationBelow x (n+1)
    rw [lowerClock_baseCompression_eq L T B v hv hN]
    apply (mem_occupationBelow (n+1) _).mpr
    have h := lowerClock_baseAction_count L T B v hv
    unfold finiteCount at *
    rw [map_smul, h]
  consistent := by
    intro N n u hN hu
    let hn := (mem_occupationBelow n u).mp hu
    let v := lowerClock_countInput B u hn
    have hv := lowerClock_countInput_count B u hn
    rw [← lowerClock_baseCompression_cut L T B N u, ← lowerClock_baseCompression_cut L T B (n+1) u]
    change lowerClock_baseCompression L T B N v = lowerClock_baseCompression L T B (n+1) v
    rw [lowerClock_baseCompression_eq L T B v hv hN, lowerClock_baseCompression_eq L T B v hv le_rfl]

private theorem lowerClock_baseGroup_derivative (L : OneStepCollisionLift x) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => (lowerClock_baseCountAction L T hT B).unitaryGroup t u)
      (lowerClock_baseAction L T B u) 0 := by
  obtain ⟨n, _, _, hn⟩ := u.property
  have h := (lowerClock_baseCountAction L T hT B).unitaryGroup_hasDerivAt_zero
    ((mem_occupationBelow n u).mpr hn)
  change HasDerivAt _ (Complex.I • lowerClock_baseCompression L T B (n+1) u) 0 at h
  rw [lowerClock_baseCompression_eq L T B u hn le_rfl, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul] at h
  exact h

private theorem lowerClock_installedBounds (h : FullCollisionCoreBounds p A) :
    FullCollisionCoreBounds h.fullSignedPackets A :=
  ⟨h.ratio_eq, h.mark_radius, h.integrable_ordinary, h.ordinary_bound⟩

namespace FullCollisionCoreBounds

set_option maxHeartbeats 750000

variable (h : FullCollisionCoreBounds p A)

private theorem lowerClock_coreK_full_eq (u : collisionCoreSubmodule h.fullSignedRealization) :
    lowerClock_coreK h.fullSignedRealization_generator u = (lowerClock_installedBounds h).fullCoreOperator u := by
  let P := (lowerClock_installedBounds h).fullCoreOperator
  have he : Graph h.fullSignedRealization.K.operator (u : h.fullSignedRealization.H.E) (P u) := by
    change Graph h.fullSignedSpectrum.operator _ _
    rw [h.fullSignedSpectrum_operator]
    exact graphMem.mpr (LinearPMap.le_graph_of_le P.le_closure (P.mem_graph u))
  exact QG.Spectral.graphUnique (lowerClock_coreK_graph h.fullSignedRealization_generator u) he

private theorem lowerClock_totalAction_full_eq (T : Carrier h.fullSignedRealization ϑ w)
    (B : ℝ) (u : collisionCoreSubmodule h.fullSignedRealization) :
    totalAction h.fullSignedRealization_generator T B u =
      lowerClock_baseAction (lowerClock_installedBounds h).baseOneStepLift T B u +
        lowerClock_anti (totalRadial T B) ((lowerClock_installedBounds h).ordinaryBandOperator B) u := by
  let D := totalRadial T B
  let g := h.fullSignedRealization_generator
  let r := lowerClock_radialCore T B u
  let K₂ := collisionColumn g D (fun _ h => totalRadial_core T B h)
  let H := (lowerClock_installedBounds h)
  have hK₂ : K₂ u = H.fullCoreOperator r := by
    exact (QG.Spectral.graphUnique (collisionColumn_graph g D _ u)
      (lowerClock_coreK_graph g r)).trans (h.lowerClock_coreK_full_eq r)
  have hQ : H.fullCoreOperator (energyCutCore B u) =
      h.fullSignedRealization.F.energy.P (Iic B) (H.fullCoreOperator u) :=
    collisionLiftCoreOperator_cut_commute _ _ _ B u
  have h₁ : D (H.fullCoreOperator u) = D (H.fullCoreOperator (energyCutCore B u)) := by
    rw [hQ]
    exact (lowerClock_radial_right_cut T B (H.fullCoreOperator u)).symm
  have hr : boundedEnergy h.fullSignedRealization B r := low_boundedEnergy B _
  have hQr : energyCutCore B r = r := Subtype.ext ((energyCutCore_coe B r).trans hr)
  have hOr : H.ordinaryBandOperator B r = H.ordinaryCoreOperator r := by
    rw [H.ordinaryBandOperator_core, hQr]
  change (-(1/4 : ℂ)) • (D (lowerClock_coreK g u) + K₂ u) =
    (-(1/4 : ℂ)) • (D (H.baseCoreOperator (energyCutCore B u)) + H.baseCoreOperator r) +
    (-(1/4 : ℂ)) • (D (H.ordinaryBandOperator B u) + H.ordinaryBandOperator B r)
  rw [h.lowerClock_coreK_full_eq, hK₂, h₁, H.fullCoreOperator_eq_add,
    H.fullCoreOperator_eq_add, H.ordinaryBandOperator_core B u, hOr, map_add, ← smul_add]
  congr 1
  abel

def lowerClockBaseGroup (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) : BoundedInteraction.Group h.fullSignedRealization.H where
  U := (lowerClock_baseCountAction (lowerClock_installedBounds h).baseOneStepLift T hT B).unitaryGroup
  add := (lowerClock_baseCountAction (lowerClock_installedBounds h).baseOneStepLift T hT B).unitaryGroup_add
  continuous := (lowerClock_baseCountAction (lowerClock_installedBounds h).baseOneStepLift T hT B).unitaryGroup_continuous

/-- The exact total lower group. The unbounded base is the adjusted pair and both
marked families. The entire ordinary lift on this energy interval enters as a
bounded anticommutator. -/
def lowerClockTotalGroup (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) : BoundedInteraction.Group h.fullSignedRealization.H :=
  let H := lowerClock_anti (totalRadial T B) ((lowerClock_installedBounds h).ordinaryBandOperator B)
  (h.lowerClockBaseGroup T hT B).perturb ((-Complex.I) • H)
    (lowerClock_selfAdjoint_of_skew (lowerClock_anti_skew (totalRadial_skew T B hT)
      ((lowerClock_installedBounds h).ordinaryBandOperator_selfAdjoint B)))

theorem lowerClockTotalGroup_derivative (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (u : collisionCoreSubmodule h.fullSignedRealization) :
    HasDerivAt (fun t => (h.lowerClockTotalGroup T hT B).U t u)
      (totalAction h.fullSignedRealization_generator T B u) 0 := by
  let G := h.lowerClockBaseGroup T hT B
  let H := lowerClock_anti (totalRadial T B) ((lowerClock_installedBounds h).ordinaryBandOperator B)
  have hs (v : h.fullSignedRealization.H.E) : Complex.I • ((-Complex.I) • v) = v := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [h.lowerClock_totalAction_full_eq]
  change HasDerivAt (fun t => G.orbit ((-Complex.I) • H) t u)
    (lowerClock_baseAction (lowerClock_installedBounds h).baseOneStepLift T B u + H u) 0
  rw [← hs (lowerClock_baseAction _ _ _ _ + H u)]
  apply (G.orbit_hasDerivAt_zero_iff ((-Complex.I) • H) _ _).mpr
  rw [smul_apply, ← smul_sub, add_sub_cancel_right, hs]
  exact lowerClock_baseGroup_derivative (lowerClock_installedBounds h).baseOneStepLift T hT B u

/-- Perturb the actual total group by the bounded skew correction supplied by
the small-energy physical gate. -/
def lowerClockSpliceGroup (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op h.fullSignedRealization.H) (hV : V.adjoint = -V) :
    BoundedInteraction.Group h.fullSignedRealization.H :=
  (h.lowerClockTotalGroup T hT B).perturb ((-Complex.I) • V)
    (lowerClock_selfAdjoint_of_skew (show star V = -V from hV))

theorem lowerClockSpliceGroup_derivative (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op h.fullSignedRealization.H) (hV : V.adjoint = -V)
    (u : collisionCoreSubmodule h.fullSignedRealization) :
    HasDerivAt (fun t => (h.lowerClockSpliceGroup T hT B V hV).U t u)
      (totalAction h.fullSignedRealization_generator T B u + V u) 0 := by
  let G := h.lowerClockTotalGroup T hT B
  have hs (v : h.fullSignedRealization.H.E) : Complex.I • ((-Complex.I) • v) = v := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  change HasDerivAt (fun t => G.orbit ((-Complex.I) • V) t u)
    (totalAction h.fullSignedRealization_generator T B u + V u) 0
  rw [← hs (totalAction h.fullSignedRealization_generator T B u + V u)]
  apply (G.orbit_hasDerivAt_zero_iff ((-Complex.I) • V) _ _).mpr
  rw [smul_apply, ← smul_sub, add_sub_cancel_right, hs]
  exact h.lowerClockTotalGroup_derivative T hT B u

end FullCollisionCoreBounds

end QG.Scalar.Scattering
