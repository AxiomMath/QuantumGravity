import QG.Scalar.Fields.Newton.Profiles.NewtonRowPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonRowCap
import QG.Scalar.Fields.Newton.Profiles.NewtonRowInitial

/-! Cut the input only after obtaining a row estimate on the full free domain. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open private registeredShellCoarseEdge_pos from QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private ae_freeEnergy_nonneg from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem row_cap_norm {c : Constants} (x : Realized c) {b : ℝ} (hb : 0 < b)
    (k : ℕ) {v y : x.H.E}
    (hy : Graph (x.F.energy.mult fun e => ((((1+e)^k)⁻¹ : ℝ) : ℂ)) v y) :
    ‖x.F.energy.P (Iic (32*b)) v‖ ≤ (1+32*b)^k * ‖y‖ := by
  let E := x.F.energy
  let f : ℝ → ℂ := fun e => ((((1+e)^k)⁻¹ : ℝ) : ℂ)
  let D := Iic (32*b)
  have hf : Measurable f := by unfold f; fun_prop
  have hD : MeasurableSet D := measurableSet_Iic
  have hCost : 0 ≤ (1+32*b)^k := by positivity
  obtain ⟨z,hz,hzN⟩ := graphOfDomination (indBB hD).1 hf hy hCost (by
    filter_upwards [ae_freeEnergy_nonneg x v] with e he
    by_cases h : e ∈ D
    · rw [show ind D e = 1 by simp [ind,h],norm_one]
      have h₁ : 0 < (1+e)^k := by positivity
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr h₁).le,
        ← div_eq_mul_inv,le_div_iff₀ h₁,one_mul]
      exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h) _
    · rw [show ind D e = 0 by simp [ind,h],norm_zero]
      positivity)
  rw [← boundedInd E hD, ← graphUnique hz (graphBounded E (indBB hD) v)]
  exact hzN

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A S)

/-- A single sequence of row prices works for all graph vectors. Its
tail starts after both first coefficients meet the quantitative estimate.
The finite prefix uses the bounds of the actual second operators. -/
theorem newton_row_uniform (hA : ∀ j, Commute (C j) A.active)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    (k : ℕ) :
    let q := QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks
    ∃ g : ℕ → ℝ, (∀ i, 0 ≤ g i) ∧ (∀ᶠ i in atTop, g (i+1) ≤ 6 * (q i ^ (k+1))⁻¹) ∧
      ∀ {v w y : x.H.E}, Graph S.operator (A.active v) w →
        Graph (x.F.energy.mult fun e => ((((1+e)^k)⁻¹ : ℝ) : ℂ)) v y →
        ∀ i, ∃ z, Graph ((T.rowJoint (some i)).mult fun p => ((coarseRowTrialCharge q i p).1 : ℂ))
          (T.rows.coordinates (A.active v) (some i)) z ∧
          ‖z.val - T.rows.row i w‖ ≤ g i * (1 + 32*q i)^k * ‖y‖ := by
  intro q
  let hq := registeredShellCoarseEdge_pos c V.blocks
  obtain ⟨n,hn⟩ := eventually_atTop.1 (newton_row_price T hA hSpatial hζ hK hTransfer (k+1))
  choose W hW hRow using newton_row_initial T
  let B (i : ℕ) := coarseFreeEnergy x (q i) + S.compression (32 * q i)
  let g (i : ℕ) :=
    if n < i then 6 * (q i.pred ^ (k+1))⁻¹ else W i + ‖B i‖
  have hg (i : ℕ) : 0 ≤ g i := by
    have h := hW i
    have h' : 0 < q i.pred := hq _
    unfold g
    split_ifs <;> positivity
  refine ⟨g,hg,?_,?_⟩
  · filter_upwards [eventually_ge_atTop n] with i hi
    simp only [g, ite_eq_left (show n < i+1 by omega),Nat.pred_succ,le_refl]
  intro v w y hw hy i
  let P := T.rows.row i
  let D := x.F.energy.P (Iic (32*q i))
  have hD : Commute A.active D := by
    unfold D
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact active_commutes_charge x A (measurable_fst measurableSet_Iic)
  obtain ⟨_,hU,w',hw',hU'⟩ := newton_row_cap x S (hq i) P (T.rows.rowProjection i)
    (T.energySupport i) hw
  have hDv : D (A.active v) = A.active (D v) := DFunLike.congr_fun hD.symm.eq v
  change Graph S.operator (D (A.active v)) w' at hw'
  rw [hDv] at hw'
  have hInput : T.rows.coordinates (A.active (D v)) (some i) =
      T.rows.coordinates (A.active v) (some i) := by
    apply Subtype.ext
    rw [T.rows.coordinates_some, T.rows.coordinates_some, ← hDv]
    exact hU
  have hBound : ‖A.active (D v)‖ ≤ (1+32*q i)^k * ‖y‖ := by
    have hAct : IsStarProjection A.active := ⟨A.projection.2,A.projection.1⟩
    exact (A.active.le_of_opNorm_le (hAct.norm_le _) (D v)).trans
      (by rw [one_mul]; exact row_cap_norm x (hq i) k hy)
  have hLocal : ∃ z, Graph ((T.rowJoint (some i)).mult fun p =>
      ((coarseRowTrialCharge q i p).1 : ℂ)) (T.rows.coordinates (A.active (D v)) (some i)) z ∧
      ‖z.val - P w'‖ ≤ g i * ‖A.active (D v)‖ := by
    by_cases hi : n < i
    · rw [show g i = 6 * (q i.pred ^ (k+1))⁻¹ from ite_eq_left hi]
      change ∃ z : (T.rows.block (some i)).E, _ ∧ ‖z.val - T.rows.row i w'‖ ≤ _
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hn j (by omega) hw'
    let u := T.rows.coordinates (A.active (D v)) (some i)
    obtain ⟨z,hz,hzN⟩ := hRow i u
    have hu : ‖u‖ ≤ ‖A.active (D v)‖ := by
      change ‖u.val‖ ≤ _
      rw [show u.val = P (A.active (D v)) from T.rows.coordinates_some _ _]
      simpa only [one_mul] using P.le_of_opNorm_le ((T.rows.rowProjection i).norm_le _)
        (A.active (D v))
    have hwN := (newton_row_cap x S (hq i) P (T.rows.rowProjection i) (T.energySupport i) hw').1
    refine ⟨z,hz,?_⟩
    rw [show g i = W i + ‖B i‖ from ite_eq_right hi,add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (hzN.trans (mul_le_mul_of_nonneg_left hu (hW i))) hwN)
  obtain ⟨z,hz,hzN⟩ := hLocal
  rw [hInput] at hz
  rw [show P w' = P w from hU'] at hzN
  exact ⟨z,hz,hzN.trans ((mul_le_mul_of_nonneg_left hBound (hg i)).trans_eq
    (mul_assoc _ _ _).symm)⟩

end QG.Scalar.Fields
