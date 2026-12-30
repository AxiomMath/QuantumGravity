import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionActive
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionTransfer
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint

/-! Bounded physical outside-energy transfer of the unchanged spectator rows. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSpeciesConversion
open ScalarConversion (spectatorFibres stageModeTransfer stageSpectatorTransfer stageSpectatorTransfer_read)
open private spectatorFibres_ae from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
open private spectatorChart spectatorChart_preserving from QG.Scalar.Fields.Occupation.ScalarConversionFock
open private conversionLowModes conversionLowModes_measurable conversion_pair_active_cut conversion_scalar_active_cut
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionActive
open private conversion_transfer_sum conversion_transfer_add from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionTransfer
open private collisionCompLpL_adjoint collisionFubini_adjoint
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint
open private bandSums_measurable from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

private abbrev ModeLp (n : ℕ) := Lp ℂ 2 (dm n)

private def conversionOutsideValue (c : Constants) (T : ℝ) {n : ℕ} (k : Shell n) : ℝ :=
  c.mass * (responseBandSums c (Ioi T) k).1

private theorem conversionOutsideValue_append (c : Constants) (T : ℝ)
    {i n : ℕ} (p : Modes i) (x : Modes n) :
    conversionOutsideValue c T (Removal.join p x).1 =
      conversionOutsideValue c T p.1 + conversionOutsideValue c T x.1 := by
  unfold conversionOutsideValue responseBandSums
  simp only [Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add]
  rfl

private theorem conversionOutsideValue_nonneg (c : Constants) (T : ℝ)
    {n : ℕ} (k : Shell n) : 0 ≤ conversionOutsideValue c T k := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  change 0 ≤ ∑ i : Fin n, if frequency c (k i) ∈ Ioi T then 0 else frequency c (k i)
  exact Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact le_rfl
    · unfold frequency
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem conversionOutsideValue_low (c : Constants) (T : ℝ) {n : ℕ}
    {p : Modes n} (hp : p ∈ conversionLowModes c T n) :
    conversionOutsideValue c T p.1 ≤ c.mass * (n*T) := by
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  change (∑ i : Fin n, if frequency c (p.1 i) ∈ Ioi T then 0 else frequency c (p.1 i)) ≤ _
  calc
    _ ≤ ∑ _ : Fin n, T := Finset.sum_le_sum fun i _ => by
      have h : frequency c (p.1 i) ∉ Ioi T := not_lt_of_ge (hp i)
      rw [ite_eq_right h]
      exact hp i
    _ = _ := by simp

private def conversionModeCap (c : Constants) (T s : ℝ) (n : ℕ) : Set (Modes n) :=
  {p | conversionOutsideValue c T p.1 ≤ s}

private theorem conversionModeCap_measurable (c : Constants) (T s : ℝ) (n : ℕ) :
    MeasurableSet (conversionModeCap c T s n) :=
  measurableSet_le (measurable_const.mul
    (measurable_fst.comp ((bandSums_measurable c (measurableSet_Ioi (a := T)) n).comp measurable_fst)))
    measurable_const

private theorem conversion_fibre_cap_wave (c : Constants) (T s : ℝ) {i n : ℕ}
    (u : ModeLp (i+n)) :
    ∀ᵐ x ∂dm n, ∀ᵐ p ∂dm i,
      spectatorFibres i n (hardModeCut (conversionModeCap_measurable c T s (i+n)) u) x p =
        if conversionOutsideValue c T p.1 + conversionOutsideValue c T x.1 ≤ s
        then spectatorFibres i n u x p else 0 := by
  let hCap := conversionModeCap_measurable c T s (i+n)
  have hPull := Measure.ae_ae_of_ae_prod
    ((spectatorChart_preserving i n).quasiMeasurePreserving.ae (hardModeCut_ae hCap u))
  filter_upwards [spectatorFibres_ae (hardModeCut hCap u), spectatorFibres_ae u, hPull] with x hx hu hj
  filter_upwards [hx,hu,hj] with p hp hp' hpx
  have hChart : spectatorChart i n (x,p) = Removal.join p x := by
    change joinEquiv i n (p,x) = _
    rw [joinEquiv_apply]
  rw [hChart] at hpx
  rw [hp, hpx, hp']
  have hm : Removal.join p x ∈ conversionModeCap c T s (i+n) ↔
      conversionOutsideValue c T p.1 + conversionOutsideValue c T x.1 ≤ s := by
    change conversionOutsideValue c T (Removal.join p x).1 ≤ s ↔ _
    rw [conversionOutsideValue_append]
  by_cases he : conversionOutsideValue c T p.1 + conversionOutsideValue c T x.1 ≤ s
  · rw [ite_eq_left he, indicator_of_mem (hm.mpr he)]
  · rw [ite_eq_right he, indicator_of_notMem (fun h => he (hm.mp h))]

private theorem conversion_fibre_transfer {i o n : ℕ} (c : Constants) (T b : ℝ)
    (hcost : c.mass * (o*T) ≤ b)
    (G : ModeLp i →L[ℂ] ModeLp o)
    (hG : ∀ u, hardModeCut (conversionLowModes_measurable c T o) (G u) = G u)
    (K : ModeLp (i+n) →L[ℂ] ModeLp (o+n))
    (hRead : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres o n (K u) x = G (spectatorFibres i n u x))
    (s : ℝ) (u : ModeLp (i+n))
    (hu : hardModeCut (conversionModeCap_measurable c T s (i+n)) u = u) :
    hardModeCut (conversionModeCap_measurable c T (s+b) (o+n)) (K u) = K u := by
  have hIn := conversion_fibre_cap_wave c T s u
  rw [hu] at hIn
  apply (spectatorFibres o n).injective
  apply Lp.ext
  filter_upwards [conversion_fibre_cap_wave c T (s+b) (K u), hIn, hRead u] with x hOut hInX hReadX
  apply Lp.ext
  by_cases hx : conversionOutsideValue c T x.1 ≤ s
  · have hLow := hardModeCut_ae (conversionLowModes_measurable c T o) (G (spectatorFibres i n u x))
    rw [hG] at hLow
    filter_upwards [hOut, hLow] with p hp hl
    rw [hp]
    by_cases hpCap : conversionOutsideValue c T p.1 + conversionOutsideValue c T x.1 ≤ s+b
    · rw [ite_eq_left hpCap]
    · rw [ite_eq_right hpCap, hReadX]
      have hpLow : p ∉ conversionLowModes c T o := fun h =>
        hpCap (by linarith only [conversionOutsideValue_low c T h, hcost, hx])
      exact (hl.trans (indicator_of_notMem hpLow _)).symm
  · have hZ : spectatorFibres i n u x = 0 := by
      apply Lp.ext
      filter_upwards [hInX, Lp.coeFn_zero ℂ 2 (dm i)] with p hp hz
      rw [hp, hz, Pi.zero_apply]
      rw [ite_eq_right (by linarith only [lt_of_not_ge hx, conversionOutsideValue_nonneg c T p.1])]
    have hZout : spectatorFibres o n (K u) x = 0 := by rw [hReadX, hZ, map_zero]
    filter_upwards [hOut, Lp.coeFn_zero ℂ 2 (dm o)] with p hp hz
    rw [hp, hZout, hz, Pi.zero_apply]
    split_ifs <;> rfl

private theorem conversion_fibre_adjoint_read {i o n : ℕ} (G : ModeLp i →L[ℂ] ModeLp o)
    (K : ModeLp (i+n) →L[ℂ] ModeLp (o+n))
    (hRead : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres o n (K u) x = G (spectatorFibres i n u x))
    (u : ModeLp (o+n)) :
    ∀ᵐ x ∂dm n, spectatorFibres i n (K.adjoint u) x = G.adjoint (spectatorFibres o n u x) := by
  let J := spectatorFibres i n
  let L := spectatorFibres o n
  have hK : K = L.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((G.compLpL 2 (dm n)).comp J.toLinearIsometry.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    apply L.injective
    change L (K v) = L (L.symm ((G.compLpL 2 (dm n)) (J v)))
    rw [L.apply_symm_apply]
    apply Lp.ext
    filter_upwards [hRead v, G.coeFn_compLpL (J v)] with x hr hg
    exact hr.trans hg.symm
  have hadj : K.adjoint = J.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((G.adjoint.compLpL 2 (dm n)).comp L.toLinearIsometry.toContinuousLinearMap) := by
    rw [hK, collisionFubini_adjoint J L (G.compLpL 2 (dm n)), collisionCompLpL_adjoint G]
  rw [hadj]
  change ∀ᵐ x ∂dm n, J (J.symm ((G.adjoint.compLpL 2 (dm n)) (L u))) x =
    G.adjoint (L u x)
  rw [J.apply_symm_apply]
  exact G.adjoint.coeFn_compLpL (L u)

private theorem conversion_fock_column_cap (c : Constants) (T s : ℝ) (n : ℕ) :
    (hardFockColumn (completedSectors.fock c.hbar) n).comp
      ((impulseHardOutsideEnergy completedSectors c T).P (Iic s)) =
      (hardModeCut (conversionModeCap_measurable c T s n)).comp
        (hardFockColumn (completedSectors.fock c.hbar) n) := by
  let G := completedSectors.fock c.hbar
  let P := (impulseHardOutsideEnergy completedSectors c T).P (Iic s)
  let C := hardFockColumn G n
  let Q := hardModeCut (conversionModeCap_measurable c T s n)
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  have hWave := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins n)))).ae
    (impulseOutside_spectral_event completedSectors c (measurableSet_Ioi (a := T))
      (measurableSet_Iic (a := s)) v n)
  filter_upwards [hardFockColumn_ae G n (P v), hardFockColumn_ae G n v, hWave,
    hardModeCut_ae (conversionModeCap_measurable c T s n) (C v)] with p hp hv hw hq
  change C (P v) p = Q (C v) p
  rw [show Q (C v) p = _ from hq, hp]
  change completedSectors.wave n (P v) p.1 p.2 = _
  rw [show completedSectors.wave n (P v) p.1 =
    if conversionOutsideValue c T p.1 ≤ s then completedSectors.wave n v p.1 else 0 from hw]
  by_cases he : conversionOutsideValue c T p.1 ≤ s
  · rw [ite_eq_left he, indicator_of_mem (show p ∈ conversionModeCap c T s n from he), hv]
    rfl
  · rw [ite_eq_right he, indicator_of_notMem (show p ∉ conversionModeCap c T s n from he), Pi.zero_apply]

private theorem conversion_fock_transfer {i o n : ℕ} (c : Constants) (T b : ℝ)
    (hcost : c.mass * (o*T) ≤ b)
    (G : ModeLp i →L[ℂ] ModeLp o)
    (hG : ∀ u, hardModeCut (conversionLowModes_measurable c T o) (G u) = G u)
    (K : ModeLp (i+n) →L[ℂ] ModeLp (o+n))
    (hRead : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres o n (K u) x = G (spectatorFibres i n u x)) :
    SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T) b
      (hardFockCollision (completedSectors.fock c.hbar) K) := by
  let X := impulseHardOutsideEnergy completedSectors c T
  let C := hardFockColumn (completedSectors.fock c.hbar)
  intro s v hv
  let M := hardModeCut (conversionModeCap_measurable c T (s+b) (o+n))
  let P := X.P (Iic (s+b))
  have hc := conversion_fock_column_cap c T s (i+n)
  have hcap : hardModeCut (conversionModeCap_measurable c T s (i+n)) (C (i+n) v) = C (i+n) v :=
    (DFunLike.congr_fun hc.symm v).trans (congrArg (C (i+n)) hv)
  have hm : M (K (C (i+n) v)) = K (C (i+n) v) := conversion_fibre_transfer c T b hcost G hG K hRead s _ hcap
  have hp : (C (o+n)).comp P = M.comp (C (o+n)) := conversion_fock_column_cap c T (s+b) (o+n)
  have hAdj : P.comp (C (o+n)).adjoint = (C (o+n)).adjoint.comp M := by
    have hP : P.adjoint = P := (X.symm _ measurableSet_Iic).adjoint_eq
    have hM : M.adjoint = M :=
      (hardModeCut_selfAdjoint (conversionModeCap_measurable c T (s+b) (o+n))).adjoint_eq
    have h := congrArg ContinuousLinearMap.adjoint hp
    simpa only [ContinuousLinearMap.adjoint_comp, hM, hP] using h
  change (P.comp (C (o+n)).adjoint) (K (C (i+n) v)) = (C (o+n)).adjoint (K (C (i+n) v))
  rw [hAdj, ContinuousLinearMap.comp_apply, hm]

private theorem conversion_cut_adjoint {i o : ℕ} (c : Constants) (T : ℝ)
    (G : ModeLp i →L[ℂ] ModeLp o)
    (hG : ∀ u, G (hardModeCut (conversionLowModes_measurable c T i) u) = G u) :
    ∀ u, hardModeCut (conversionLowModes_measurable c T i) (G.adjoint u) = G.adjoint u := by
  let P := hardModeCut (conversionLowModes_measurable c T i)
  have h : G.comp P = G := ContinuousLinearMap.ext hG
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, (hardModeCut_selfAdjoint (conversionLowModes_measurable c T i)).adjoint_eq] at h'
  exact DFunLike.congr_fun h'

/-- The installed active generator transfers at most three active-leg
energies. No smallness or energy covariance of the supplied pair dyad
is needed for this uniform transfer width. -/
theorem sharp_conversion_stage_transfer (D : ℕ → ModeLp 1 →L[ℂ] ModeLp 2)
    {c : Constants} {a T : ℝ} (ha : 0 < a) (hT : c.length*(6*a) ≤ T) (B : ℝ) :
    SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T) (c.mass*(3*T))
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B) := by
  let X := impulseHardOutsideEnergy completedSectors c T
  let b := c.mass*(3*T)
  let F := completedSectors.fock c.hbar
  have hT₀ : 0 ≤ T := (show 0 ≤ c.length * (6*a) from by positivity [show 0 ≤ c.length from Real.sqrt_nonneg _]).trans hT
  have hCost {n : ℕ} (hn : n ≤ 3) : c.mass * (n*T) ≤ b :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hT₀) (Real.sqrt_nonneg _)
  obtain ⟨hPI,hPO⟩ := conversion_pair_active_cut D ha hT B
  obtain ⟨hSI,hSO⟩ := conversion_scalar_active_cut ha hT B
  let P := stagePairTransfer D c a B
  let S := stageModeTransfer c ha B
  have hPair (n : ℕ) : SharpConversionTransfer X b (pairFockRow D c F a B n) :=
    (conversion_fock_transfer c T b (hCost (by decide : 2 ≤ 3)) P hPO _
      (pairSpectatorTransfer_read D c a B n)).smul (pairBoseCoefficient n : ℂ)
  have hPair' (n : ℕ) : SharpConversionTransfer X b (pairFockRow D c F a B n).adjoint := by
    rw [pairFockRow_adjoint]
    exact (conversion_fock_transfer c T b (hCost (by decide : 1 ≤ 3)) P.adjoint
      (conversion_cut_adjoint c T P hPI) _
      (conversion_fibre_adjoint_read P _ (pairSpectatorTransfer_read D c a B n))).smul (pairBoseCoefficient n : ℂ)
  have hScalar (n : ℕ) : SharpConversionTransfer X b (ScalarConversion.stageFockRow c F ha B n) :=
    (conversion_fock_transfer c T b (hCost (by decide : 3 ≤ 3)) S hSO _
      (stageSpectatorTransfer_read c ha B n)).smul (ScalarConversion.boseCoefficient n : ℂ)
  have hScalar' (n : ℕ) : SharpConversionTransfer X b (ScalarConversion.stageFockRow c F ha B n).adjoint := by
    rw [ScalarConversion.stageFockRow_adjoint]
    exact (conversion_fock_transfer c T b (hCost (by decide : 1 ≤ 3)) S.adjoint
      (conversion_cut_adjoint c T S hSI) _
      (conversion_fibre_adjoint_read S _ (stageSpectatorTransfer_read c ha B n))).smul
        (ScalarConversion.boseCoefficient n : ℂ)
  have hSum : SharpConversionTransfer X b (stageFockTransfer D c F ha B) :=
    conversion_transfer_add (conversion_transfer_sum _ _ fun j _ => hPair j)
      (conversion_transfer_sum _ _ fun j _ => hScalar j)
  have hAdj : SharpConversionTransfer X b (stageFockTransfer D c F ha B).adjoint := by
    rw [stageFockTransfer_adjoint, pairFockTransfer, ScalarConversion.stageFockTransfer, _root_.map_sum, _root_.map_sum]
    exact conversion_transfer_add (conversion_transfer_sum _ _ fun j _ => hPair' j)
      (conversion_transfer_sum _ _ fun j _ => hScalar' j)
  have hNeg := hAdj.smul (-1)
  rw [neg_one_smul] at hNeg
  rw [stageFockHamiltonian, sub_eq_add_neg]
  exact (((conversion_transfer_add hSum hNeg).smul Complex.I).smul _)

end QG.Scalar.Dynamics.Radiation
