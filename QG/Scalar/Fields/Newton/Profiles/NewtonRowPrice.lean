import QG.Scalar.Fields.Newton.Profiles.NewtonBlockBoundary
import QG.Scalar.Fields.Newton.Profiles.NewtonBlockClip
import QG.Scalar.Fields.Newton.Profiles.NewtonRowGram
import QG.Scalar.Fields.Newton.Profiles.NewtonRowSpatial
import QG.Spectral.Core

/-! The physical cost of the two adjacent cuts and the second trial on a later row. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open private registeredShellCoarseEdge_pos registeredShellCoarseEdge_succ
  registeredShellCoarseEdge_tendsto from QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem adjacent_choices {H : Hilbert} (F : QG.Scalar.Binding.FixedRowHilbertSum H) (R : ℕ → Op H)
    (hR : F.row = coarseTrialRow R) (i : ℕ) (u : (F.block (some (i+1))).E) :
    R i u.val = 0 ∧ R (i+1) u.val = u.val := by
  have hi : ∀ j ≤ i, R j * F.row (i+1) = 0 := by
    intro j hj
    induction j with
    | zero =>
      have h₀ : F.row 0 = R 0 := by rw [hR]; rfl
      rw [← h₀]
      exact F.apart (by omega)
    | succ j ih =>
      have h : R (j+1) = F.row (j+1) + R j := by
        rw [hR, coarseTrialRow, sub_add_cancel]
      rw [h, add_mul, F.apart (show j+1 ≠ i+1 by omega), ih (by omega), zero_add]
  obtain ⟨v,hv⟩ := u.property
  change F.row (i+1) v = u.val at hv
  have hLo : R i u.val = 0 := by rw [← hv]; exact DFunLike.congr_fun (hi i le_rfl) v
  have hFix : F.row (i+1) u.val = u.val := by
    rw [← hv]
    exact DFunLike.congr_fun (F.rowProjection (i+1)).isIdempotentElem.eq v
  rw [hR, coarseTrialRow, sub_apply, hLo, sub_zero] at hFix
  exact ⟨hLo,hFix⟩

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A S)

/-- The charged row value differs from the component of the full shell
generator by every inverse power of the lower endpoint. This includes
the Gram correction, both endpoint moves and the compression itself. -/
theorem newton_row_price (hA : ∀ j, Commute (C j) A.active)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    (m : ℕ) :
    let q := QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks
    ∀ᶠ i : ℕ in atTop, ∀ {v w : x.H.E}, Graph S.operator (A.active v) w →
      let u := T.rows.coordinates (A.active v) (some (i+1))
      ∃ y, Graph ((T.rowJoint (some (i+1))).mult fun p =>
        ((coarseRowTrialCharge q (i+1) p).1 : ℂ)) u y ∧
        ‖y.val - T.rows.row (i+1) w‖ ≤ 6 * (q i ^ m)⁻¹ * ‖A.active v‖ := by
  intro q
  let hq := registeredShellCoarseEdge_pos c V.blocks
  let R (i : ℕ) := coarseRoundedTrialCut x (hq i)
    (S.compression_selfAdjoint (32*q i)) (T.firstCoefficient i)
  have hDec : T.rows.row = coarseTrialRow R := T.decisions
  have hTail := (registeredShellCoarseEdge_tendsto c V.blocks).eventually
    (newton_block_boundary x S hSpatial hζ hK hTransfer m)
  have hNext := (tendsto_add_atTop_nat 1).eventually hTail
  filter_upwards [hTail,hNext] with i h₀ h₁ v w hw u
  let b := q i
  let d' := q (i+1)
  let P := T.rows.row (i+1)
  let ρ := (b^m)⁻¹
  have hb : 0 < b := hq i
  have hd : d' = 8*b := registeredShellCoarseEdge_succ c V.blocks i
  have hbd : b ≤ d' := by linarith
  have hρ : (d'^m)⁻¹ ≤ ρ := by
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le hbd m)
  obtain ⟨_,low⟩ := h₀ (hq i) (T.firstCoefficient i) (T.firstChoice i).2.1
  obtain ⟨hExp,high⟩ := h₁ (hq (i+1)) (T.firstCoefficient (i+1)) (T.firstChoice (i+1)).2.1
  have hExp' : Real.exp (-d') ≤ ρ := hExp.trans hρ
  obtain ⟨y,t,hy,ht,hCost,_⟩ := newton_row_gram T (i+1) u
  have hCut (z : (T.rows.block (some (i+1))).E) (r : ℝ) (hr : 2*d' ≤ r) :
      x.F.energy.P (Iic r) z.val = z.val := by
    have hz : x.F.energy.P (Iio (2*d')) z.val = z.val := by
      obtain ⟨v',hv'⟩ := z.property
      rw [← hv']
      exact DFunLike.congr_fun (T.energySupport (i+1)) v'
    have hU : x.F.energy.P (Iic r) * x.F.energy.P (Iio (2*d')) =
        x.F.energy.P (Iio (2*d')) := by
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iio,
        inter_eq_right.mpr (fun _ h => h.le.trans hr)]
    simpa only [mul_apply_eq_comp,hz] using DFunLike.congr_fun hU z.val
  have hf : Measurable (fun p : Four => (p.1:ℂ)) := measurable_fst.complex_ofReal
  obtain ⟨z,hz,hzN⟩ := newton_block_clip (T.rowJoint (some (i+1)))
    (b := b) (d := d') (by unfold ρ; positivity : 0 ≤ 2*ρ) hy (by
      intro U hU z' y'
      obtain ⟨a',w',ha',hw',_,hForm⟩ := newton_row_gram T (i+1) z'
      have hY : a' = y' := graphUnique ha' (projectionGraph hU hf hy)
      rw [hY] at hForm
      obtain ⟨hLo,hHi⟩ := adjacent_choices T.rows R hDec i z'
      have hUpper := ((high hw').2 (hCut z' (32*d') (by linarith))).1 hHi
      have hPrice : Real.exp (-d') * ‖z'‖^2 ≤ ρ * ‖z'‖^2 :=
        mul_le_mul_of_nonneg_right hExp' (sq_nonneg _)
      have hUpper' : (⟪z'.val,w'⟫_ℂ).re ≤ (d' + ρ) * ‖z'‖^2 :=
        hUpper.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hρ) (sq_nonneg _))
      refine ⟨by linarith only [hUpper',hPrice,(abs_le.mp hForm).2], ?_⟩
      intro hSub
      have hGuard := newton_row_spatial T hA hSpatial (i+1) b v hU hSub
      have hLower : (b - ρ) * ‖z'‖^2 ≤ (⟪z'.val,w'⟫_ℂ).re :=
        ((low hw').2 (hCut z' (32*b) (by linarith))).2 hLo hGuard
      linarith only [hLower,hPrice,(abs_le.mp hForm).1])
  have hu : u.val = P (A.active v) := T.rows.coordinates_some _ _
  have hP : P = R (i+1) - R i := by rw [show P = _ from congrFun hDec (i+1)]; rfl
  obtain ⟨l,hl,hlN⟩ := (low hw).1
  obtain ⟨r,hr,hrN⟩ := (high hw).1
  have ht' : t = r-l := graphUnique ht (by rw [hu,hP,sub_apply]; exact graphSub hr hl)
  have hComm : ‖t - P w‖ ≤ 2*ρ * ‖A.active v‖ := by
    rw [ht',hP,sub_apply, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add
      (hrN.trans (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))) hlN).trans_eq (by
        rw [two_mul,add_mul]))
  have hProj := T.rows.rowProjection (i+1)
  have hProjN : ‖P‖ ≤ 1 := hProj.norm_le _
  have hContract (x : x.H.E) : ‖P x‖ ≤ ‖x‖ :=
    (P.le_of_opNorm_le hProjN x).trans_eq (one_mul _)
  have huN : ‖u‖ ≤ ‖A.active v‖ := by
    change ‖u.val‖ ≤ _
    rw [hu]
    exact hContract _
  have htP : ‖P t - P w‖ ≤ 2*ρ * ‖A.active v‖ := by
    have hEq : P (P w) = P w := DFunLike.congr_fun hProj.isIdempotentElem.eq w
    have h := (hContract (t - P w)).trans hComm
    rwa [map_sub,hEq] at h
  have hρ₀ : 0 ≤ ρ := by unfold ρ; positivity
  refine ⟨z,hz,?_⟩
  change ‖z.val - P w‖ ≤ 6*ρ * ‖A.active v‖
  calc
    _ ≤ ‖z.val - y.val‖ + (‖y.val - P t‖ + ‖P t - P w‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ y.val _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (P t) _))
    _ ≤ (2*ρ+ρ)*‖A.active v‖ + (ρ*‖A.active v‖ + 2*ρ*‖A.active v‖) :=
      add_le_add (hzN.trans (mul_le_mul (add_le_add le_rfl hExp') huN
        (norm_nonneg _) (by positivity)))
        (add_le_add (hCost.trans (mul_le_mul hExp' huN (norm_nonneg _) hρ₀)) htP)
    _ = _ := by ring

end QG.Scalar.Fields
