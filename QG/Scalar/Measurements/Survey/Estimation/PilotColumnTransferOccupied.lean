import QG.Scalar.Measurements.Survey.Estimation.PilotColumnTransfer
import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransfer
import QG.Scalar.Measurements.Survey.Estimation.PilotTotal
import QG.Recognition.Readings

/-! The occupied prefix and level vectors for the literal pilot. -/

noncomputable section

open Filter TopologicalSpace
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories childEquiv)
open private prior_zero child_prior from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceChronology
open private final_stage from QG.Scalar.Measurements.Survey.Estimation.PilotTotal
open private pilotFourier from QG.Scalar.Measurements.Survey.Estimation.PilotCyclic

set_option autoImplicit false

private theorem pilot_occupied_carrier_separable (H : Hilbert) :
    SeparableSpace (lp (fun _ : ℕ => H.E) 2) := by
  let F := fun (s : Finset ℕ) (f : s → H.E) =>
    ∑ i : s, lp.single (E := fun _ : ℕ => H.E) 2 i.val (f i)
  let D := ⋃ s : Finset ℕ, Set.range (F s)
  have hD : IsSeparable D := by
    refine IsSeparable.iUnion fun s => isSeparable_range ?_
    exact continuous_finsetSum _ fun i _ => (lp.isometry_single (p := 2)
      (E := fun _ : ℕ => H.E) i.val).continuous.comp (continuous_apply i)
  have hdense : Dense D := by
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v) (Eventually.of_forall fun s => ?_)
    refine Set.mem_iUnion.mpr ⟨s, (fun i => v i.val), ?_⟩
    exact Finset.sum_coe_sort s (fun i => lp.single 2 i (v i))
  exact hdense.isSeparable_iff.mp hD

/-- The square-summable state columns, with the density index as spectator. -/
abbrev pilotOccupiedCarrier (H : Hilbert) : Hilbert where
  E := lp (fun _ : ℕ => H.E) 2
  separable := pilot_occupied_carrier_separable H

private theorem pilot_occupied_effect_hasSum {H : Hilbert} (σ : State H) (B : Op H) :
    HasSum (fun n => ‖B (σ.vec n)‖ ^ 2) (σ.read (B.adjoint * B)).re := by
  refine ((readSum σ (B.adjoint * B)).mapL Complex.reCLM).congr_fun (fun n => ?_)
  change ‖B (σ.vec n)‖ ^ 2 = (⟪σ.vec n, B.adjoint (B (σ.vec n))⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]

/-- Apply the same physical operator to every state column. -/
def pilotOccupiedVector {H : Hilbert} (σ : State H) (B : Op H) : (pilotOccupiedCarrier H).E :=
  ⟨fun n => B (σ.vec n), memℓp_gen (by simpa using (pilot_occupied_effect_hasSum σ B).summable)⟩

theorem pilot_occupied_vector_norm {H : Hilbert} (σ : State H) (B : Op H) :
    ‖pilotOccupiedVector σ B‖ ^ 2 = ∑' n, ‖B (σ.vec n)‖ ^ 2 := by
  change ‖pilotOccupiedVector σ B‖ ^ 2 = ∑' n, ‖(pilotOccupiedVector σ B : lp _ 2) n‖ ^ 2
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (pilotOccupiedVector σ B)

theorem pilot_occupied_vector_born {H : Hilbert} (σ : State H) (B : Op H) :
    ‖pilotOccupiedVector σ B‖ ^ 2 = (σ.read (B.adjoint * B)).re :=
  (pilot_occupied_vector_norm σ B).trans (pilot_occupied_effect_hasSum σ B).tsum_eq

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

private def pilotLiteralPrefix (T : PilotPlan w P N L C) (n : ℕ) (r : Record) : Op x.H :=
  if hn : n < 6 then T.prior r ⟨n, hn⟩ else T.outcome r

/-- Squared occupied norm at an open prefix, or at a terminal record. -/
def pilotOccupiedMass (T : PilotPlan w P N L C) (σ : State x.H) (n : ℕ) (r : Record) : ℝ :=
  ‖pilotOccupiedVector σ (pilotLiteralPrefix T n r)‖ ^ 2

theorem pilot_occupied_mass_zero (σ : State x.H) :
    pilotOccupiedMass T σ 0 0 = 1 := by
  rw [pilotOccupiedMass, pilotLiteralPrefix, dite_eq_left (by decide : 0 < 6)]
  change ‖pilotOccupiedVector σ (T.prior 0 0)‖ ^ 2 = 1
  rw [prior_zero, pilot_occupied_vector_norm]
  exact (tsum_congr (fun n => by
    change ‖x.wait _ (σ.vec n)‖ ^ 2 = ‖σ.vec n‖ ^ 2
    rw [LinearIsometryEquiv.norm_map])).trans σ.trace_one.tsum_eq

theorem pilot_occupied_mass_terminal (σ : State x.H) (r : Record) :
    pilotOccupiedMass T σ 6 r = T.probability σ r := by
  rw [pilotOccupiedMass, pilotLiteralPrefix, dite_eq_right (by decide : ¬ 6 < 6),
    pilot_occupied_vector_born, PilotPlan.probability]

/-- The installed wait and active arm evaluated on the actual incoming
state columns. The arm's weights enter only at Fourier readout. -/
def pilotOccupiedLevel (T : PilotPlan w P N L C) (σ : State x.H) (i : Fin 6) (r : Record)
    (j : Fin (T.arms i r).P) : (pilotOccupiedCarrier x.H).E :=
  let a := T.arms i r
  pilotOccupiedVector σ (unitaryOp (a.U j (L * a.stop)) * T.prior r i)

theorem pilot_occupied_level_norm (σ : State x.H) (i : Fin 6) (r : Record)
    (j : Fin (T.arms i r).P) : ‖pilotOccupiedLevel T σ i r j‖ ^ 2 =
      pilotOccupiedMass T σ i.val r := by
  rw [pilotOccupiedLevel, pilotOccupiedMass, pilotLiteralPrefix, dite_eq_left i.isLt,
    pilot_occupied_vector_norm, pilot_occupied_vector_norm]
  apply tsum_congr
  intro n
  change ‖(T.arms i r).U j (L * (T.arms i r).stop) (T.prior r i (σ.vec n))‖ ^ 2 =
    ‖T.prior r i (σ.vec n)‖ ^ 2
  rw [LinearIsometryEquiv.norm_map]

theorem pilot_occupied_readout (σ : State x.H) (i : Fin 6) (r : Record)
    (m : Fin (T.arms i r).P) :
    pilotTransferColumns (T.arms i r) (pilotOccupiedLevel T σ i r) m =
      pilotOccupiedVector σ ((T.arms i r).branch m.val * T.prior r i) := by
  apply lp.ext
  funext n
  change (pilotTransferColumns (T.arms i r) (pilotOccupiedLevel T σ i r) m : lp _ 2) n =
    (T.arms i r).branch m.val (T.prior r i (σ.vec n))
  rw [pilot_arm_branch_eq_columns]
  simp only [pilotTransferColumns, pilotArmColumns, pilotFourier, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sum, Finset.sum_apply]
  rfl

private theorem pilot_literal_child_wait (i : Fin 6) (r : ↥(histories T i.val))
    (m : Fin (PilotAdmission.resultCount T i r.val)) :
    ∃ U : Unitary x.H x.H, pilotLiteralPrefix T (i.val+1) ((childEquiv T i) ⟨r,m⟩).val =
      unitaryOp U * (PilotAdmission.branch T i r.val m.val * T.prior r.val i) := by
  by_cases hi : i.val < 5
  · let j : Fin 5 := ⟨i.val, hi⟩
    change ∃ U : Unitary x.H x.H,
      pilotLiteralPrefix T j.succ.val ((childEquiv T j.castSucc) ⟨r,m⟩).val =
        unitaryOp U * (PilotAdmission.branch T j.castSucc r.val m.val * T.prior r.val j.castSucc)
    rw [pilotLiteralPrefix, dite_eq_left j.succ.isLt]
    exact ⟨_, child_prior j r m⟩
  · have he : i = 5 := Fin.ext (by omega)
    subst i
    change ∃ U : Unitary x.H x.H, pilotLiteralPrefix T 6 ((childEquiv T 5) ⟨r,m⟩).val =
      unitaryOp U * (PilotAdmission.branch T 5 r.val m.val * T.prior r.val 5)
    rw [pilotLiteralPrefix, dite_eq_right (by decide : ¬ 6 < 6)]
    exact ⟨_, final_stage r m⟩

/-- On enabled prefixes the native outcome index is the installed Fourier residue. -/
def pilotEnabledResidue (W : PilotCyclicKernel T) (i : Fin 6) (r : ↥(histories T i.val)) :
    Fin (PilotAdmission.resultCount T i r.val) ≃ Fin (T.arms i r.val).P :=
  finCongr (by simp only [PilotAdmission.resultCount, ite_eq_left (W.enabled i r.val)])

/-- The child mass of the literal adaptive tree is the occupied Fourier
entry, since the subsequent wait is unitary. -/
theorem pilot_occupied_child_mass (W : PilotCyclicKernel T) (σ : State x.H) (i : Fin 6)
    (r : ↥(histories T i.val)) (m : Fin (PilotAdmission.resultCount T i r.val)) :
    pilotOccupiedMass T σ (i.val+1) ((childEquiv T i) ⟨r,m⟩).val =
      ‖pilotTransferColumns (T.arms i r.val) (pilotOccupiedLevel T σ i r.val)
        (pilotEnabledResidue W i r m)‖ ^ 2 := by
  obtain ⟨U, hU⟩ := pilot_literal_child_wait i r m
  rw [pilotOccupiedMass, hU, pilot_occupied_readout, pilot_occupied_vector_norm, pilot_occupied_vector_norm]
  apply tsum_congr
  intro n
  have hBranch : PilotAdmission.branch T i r.val m.val = (T.arms i r.val).branch m.val := by
    simp only [PilotAdmission.branch, ite_eq_left (W.enabled i r.val)]
  rw [hBranch]
  change ‖U ((T.arms i r.val).branch m.val (T.prior r.val i (σ.vec n)))‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  rfl

theorem pilot_occupied_level_total (σ : State x.H) (i : Fin 6) (r : Record) :
    (∑ j : Fin (T.arms i r).P, (T.arms i r).weights j ^ 2 * ‖pilotOccupiedLevel T σ i r j‖ ^ 2) =
      pilotOccupiedMass T σ i.val r := by
  calc
    _ = ∑ j : Fin (T.arms i r).P, (T.arms i r).weights j ^ 2 * pilotOccupiedMass T σ i.val r :=
      Finset.sum_congr rfl fun j _ =>
        congrArg ((T.arms i r).weights j ^ 2 * ·) (pilot_occupied_level_norm σ i r j)
    _ = _ := by rw [← Finset.sum_mul, (T.arms i r).normalized.1, one_mul]

theorem pilot_occupied_child_sum (W : PilotCyclicKernel T) (σ : State x.H) (i : Fin 6)
    (r : ↥(histories T i.val)) :
    (∑ m : Fin (PilotAdmission.resultCount T i r.val),
      pilotOccupiedMass T σ (i.val+1) ((childEquiv T i) ⟨r,m⟩).val) =
      pilotOccupiedMass T σ i.val r.val := by
  simp_rw [pilot_occupied_child_mass W]
  rw [(pilotEnabledResidue W i r).sum_comp
    (fun m => ‖pilotTransferColumns (T.arms i r.val) (pilotOccupiedLevel T σ i r.val) m‖ ^ 2),
    pilot_transfer_columns_parseval, pilot_occupied_level_total]

end QG.Scalar.Measurements.Stations
