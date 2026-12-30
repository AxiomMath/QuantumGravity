import QG.Scalar.Dynamics.Einstein.Opening.OpeningProfileMask
import QG.Scalar.Integration.Splitting.RegisteredOuterSpacing
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion

/-! Exact agreement of compressed colour rows on the small full squared-energy window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private intervalTest_fixed from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

/-- The full square transfer of a dated shell enlarges its spectral interval
by at most twice the square averaging width. -/
private theorem opening_dated_square {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (U : ℕ → Op completedHilbert) (m : ℕ) {t t' : ℝ}
    (hWidth : 2 * (w.C₂ / ((2 : ℝ)^(w.d+m))^2) ≤ t' - t)
    {x : completedHilbert.E} :
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    Sq.P (Iic t) x = x → Sq.P (Iic t') (w.datedShell completedSectors U m x) =
      w.datedShell completedSectors U m x := by
  intro Sq hx
  let s := (2 : ℝ)^(w.d+m)
  let T := w.datedShell completedSectors U m
  have hs : 0 < s := pow_pos (by norm_num) _
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  have hSep (a : ℝ) (ha : a ∈ (Iic t')ᶜ) (b : ℝ) (hb : b ∈ Iic t) :
      2 * (w.C₂/s^2) ≤ |a-b| := by
    have ha' : t' < a := lt_of_not_ge ha
    have hb' : b ≤ t := hb
    exact hWidth.trans ((show t' - t ≤ a-b by linarith).trans (le_abs_self _))
  have hTransfer := (wickVertexShellOrdered_transfer completedSectors c.hbar
    (div_pos hC₁ hs) (div_pos hC₂ (sq_pos_of_pos hs))
    (wickVertexDyadic_physicalSymmetry completedSectors (U m + (U m).adjoint))).2
    measurableSet_Iic.compl measurableSet_Iic hSep
  have hZero := DFunLike.congr_fun hTransfer x
  change Sq.P (Iic t')ᶜ (T (Sq.P (Iic t) x)) = 0 at hZero
  rw [hx] at hZero
  change Sq.P (Iic t') (T x) = T x
  simpa only [hZero, add_zero] using outer_projection_compl Sq (D := Iic t') measurableSet_Iic (T x)

/-- The square cap leaves room for the full transfer width and the exclusion
threshold, while the stage at the fifth power controls the occupation cut. -/
private theorem opening_square_match_scale (W : Windows) (hW : TrialOnsets W) (B : ℝ) {A : ℝ} (hA₀ : 0 ≤ A) :
    ∀ᶠ l : ℝ in atTop,
      let t : ℝ := W.stage l
      let T := t^(-11/16 : ℝ)
      A*T ≤ (2*A)*(W.stage (l^5) : ℝ)^(-5/8 : ℝ) ∧
        A*T < t^(-2/3 : ℝ) ∧
        ∀ s ≥ l^(2/3 : ℝ), 2*(B/s^2) ≤ T := by
  obtain ⟨d, hScale, hSep, hIndex⟩ := hW.levels
  have hStageTop : Tendsto (fun l : ℝ => (W.stage l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  have hGap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/48)).comp hStageTop
  have hGrow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)
  filter_upwards [eventually_ge_atTop (1 : ℝ), W.slow, hStageTop.eventually_ge_atTop 1,
    QG.Scalar.Integration.RegisteredOuterSpacing.eventually_stage_close_pow W d hScale hSep hIndex,
    hGap.eventually_gt_atTop A, hGrow.eventually_ge_atTop (4*B)]
    with l hl hSlow ht hClose hA hB
  intro t T
  have hl₀ := zero_lt_one.trans_le hl
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hSelf : l ≤ l^5 := le_self_pow₀ hl (by decide)
  have hWindow : l^5 ∈ Icc (l^(2/3 : ℝ)) (l^(20 : ℕ)) :=
    ⟨(Real.rpow_le_self_of_one_le hl (by norm_num)).trans hSelf,
      pow_le_pow_right₀ hl (by decide)⟩
  let t' : ℝ := W.stage (l^5)
  have hTt' : t ≤ t' := Nat.cast_le.mpr (W.increasing hSelf)
  have ht'₀ := ht₀.trans_le hTt'
  have ht' : t' ≤ 2*t := by
    have h := (Nat.cast_le (α := ℝ)).mpr (hClose _ hWindow).1
    rw [Nat.cast_add, Nat.cast_one] at h
    change t' ≤ t+1 at h
    linarith only [h, ht]
  have htPow : t'^(5/8 : ℝ) ≤ 2*t^(5/8 : ℝ) := calc
    _ ≤ (2*t)^(5/8 : ℝ) := Real.rpow_le_rpow ht'₀.le ht' (by norm_num)
    _ = (2 : ℝ)^(5/8 : ℝ) * t^(5/8 : ℝ) := Real.mul_rpow (by norm_num) ht₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (Real.rpow_nonneg ht₀.le _)
  have hTt : T ≤ 2*t'^(-5/8 : ℝ) := calc
    _ ≤ t^(-5/8 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    _ ≤ _ := by
      rw [show (-5/8 : ℝ) = -(5/8) by norm_num, Real.rpow_neg ht₀.le, Real.rpow_neg ht'₀.le,
        ← one_div (t^(5/8 : ℝ)), ← div_eq_mul_inv]
      exact (div_le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _) (Real.rpow_pos_of_pos ht'₀ _)).mpr
        (by simpa only [one_mul] using htPow)
  have hT₀ : 0 < T := Real.rpow_pos_of_pos ht₀ _
  have hStrict : A*T < t^(-2/3 : ℝ) := calc
    _ < t^(1/48 : ℝ)*T := mul_lt_mul_of_pos_right hA hT₀
    _ = _ := by dsimp only [T]; rw [← Real.rpow_add ht₀]; norm_num
  refine ⟨?_, hStrict, ?_⟩
  · change A*T ≤ (2*A)*t'^(-5/8 : ℝ)
    exact (mul_le_mul_of_nonneg_left hTt hA₀).trans_eq (by ring)
  · intro s hs
    have hs₀ := (Real.rpow_pos_of_pos hl₀ (2/3 : ℝ)).trans_le hs
    have hLog := Real.log_le_sub_one_of_pos (show 0 < 1+l by positivity)
    have htLin : t ≤ 2*l := by
      change t ≤ 1+Real.log (1+l) at hSlow
      linarith only [hSlow, hLog, hl]
    have hRadius : (4*B)*l ≤ s^2 := calc
      _ ≤ l^(1/3 : ℝ)*l := mul_le_mul_of_nonneg_right hB hl₀.le
      _ = l^(4/3 : ℝ) := by rw [← Real.rpow_add_one hl₀.ne']; norm_num
      _ = (l^(2/3 : ℝ))^2 := by rw [← Real.rpow_mul_natCast hl₀.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hl₀.le _) hs 2
    calc
      _ = (2*B)/s^2 := by rw [mul_div_assoc]
      _ ≤ 1/(2*l) := (div_le_div_iff₀ (sq_pos_of_pos hs₀) (by positivity)).mpr (by
        nlinarith only [hRadius])
      _ = (2*l)^(-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ t^(-1 : ℝ) := Real.rpow_le_rpow_of_nonpos ht₀ htLin (by norm_num)
      _ ≤ T := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

/-- After the common energy compression, the two actual colour rows agree
on the full squared-energy window, at every finite count and both colours. -/
theorem opening_square_match (hδ : 0 < δ) (ha : 0 < a) (hW : TrialOnsets W) :
    ∀ᶠ j : ℕ in atTop,
      let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
      let D := 64*(c.mass*r j)
      let P := (base c).F.energy.P (Iic D)
      ∀ (i : Bool) (n : ℕ) (v : completedHilbert.E),
        Sq.P (Iic ((W.stage (r j) : ℝ)^(-11/16 : ℝ))) v = v →
        P (Y.A false i n j (P v)) = P (Y.A true i n j (P v)) := by
  let F := c.length^2/c.hbar^2
  let A := 2*F
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hF : 0 < F := div_pos (sq_pos_of_pos hLength) (sq_pos_of_pos c.quantum)
  have hA : 0 < A := mul_pos (by norm_num) hF
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [radialDyad_tendsto.eventually (opening_square_match_scale W hW Z.window.C₂ hA.le),
    radialDyad_tendsto.eventually (opening_profile_mask_fixed Y hδ ha
      (show 0 < 2*A from mul_pos (by norm_num) hA)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp radialDyad_tendsto).eventually_ge_atTop 64]
    with j hScale hFixed h64
  intro Sq D P i n v hv
  let t : ℝ := W.stage (r j)
  let T := t^(-11/16 : ℝ)
  let O := relativeEntry_countSquareEnergy c.hbar
  let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let x : completedHilbert.E := Q (P v)
  let S := Z.window.datedShell completedSectors (Y.U D)
  have hr₀ : 0 < r j := pow_pos (by norm_num) _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hT₀ : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hProfile, hExclude, hWidth⟩ := hScale
  have hEnergy : D ≤ (r j)^(5/4 : ℝ) * c.mass := calc
    _ = (64*r j)*c.mass := by dsimp only [D]; ring
    _ ≤ ((r j)^(1/4 : ℝ)*r j)*c.mass :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64 hr₀.le) hMass.le
    _ = _ := by rw [← Real.rpow_add_one hr₀.ne']; norm_num
  have hValue (m : ℕ) (k : Shell m) :
      (∑ l, frequency c (k l)^2) = F * O.value m k := by
    simp only [F, O, frequency, relativeEntry_countSquareEnergy, mul_pow, ← Finset.mul_sum]
    field_simp [c.quantum.ne']
  have hFix (m : ℕ) (hm : (r j)^(2/3 : ℝ) ≤ r (Z.window.d+m))
      (u : completedHilbert.E) (huE : P u = u) (huSq : Sq.P (Iic (2*T)) u = u) :
      Y.mask j m u = u := by
    have hWaves (q : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave q u k ≠ 0 →
        Canonical.RadialDelay.energy c k ≤ (r j)^(5/4 : ℝ) ∧
          (∑ l, frequency c (k l)^2) ≤ A*T := by
      filter_upwards [(boundedEnergy_iff (x := base c) D u).mp huE q,
        (intervalTest_fixed O (2*T) u).mp huSq q] with k hE hSq hNZ
      constructor
      · exact (div_le_iff₀ hMass).mpr ((le_of_not_gt fun hgt => hNZ (hE hgt)).trans hEnergy)
      · rw [hValue q k]
        exact (mul_le_mul_of_nonneg_left (hSq hNZ) hF.le).trans_eq (by dsimp only [A]; ring)
    exact hFixed j m hm u
      (fun q => (hWaves q).mono fun _ hk hNZ => ⟨(hk hNZ).1, (hk hNZ).2.trans hProfile⟩)
      (fun q => (hWaves q).mono fun _ hk hNZ => Or.inr ((hk hNZ).2.trans_lt hExclude))
  have hPv : P (P v) = P v :=
    outer_projection_of_subset (base c).F.energy measurableSet_Iic measurableSet_Iic subset_rfl v
  have hxP : P x = x :=
    (DFunLike.congr_fun (number_energy_commute (base c) n D).eq.symm (P v)).trans (congrArg Q hPv)
  have hSqP : (Sq.P (Iic T)).comp P = P.comp (Sq.P (Iic T)) :=
    wickVertexDyadic_observable_event_comp completedSectors O (ShellObservable.charge c.hbar)
      measurableSet_Iic (measurable_fst measurableSet_Iic)
  have hSqQ : (Sq.P (Iic T)).comp Q = Q.comp (Sq.P (Iic T)) :=
    wickVertexDyadic_observable_event_comp completedSectors O ShellObservable.number
      measurableSet_Iic measurableSet_Iic
  have hxSq : Sq.P (Iic T) x = x := calc
    _ = Q (Sq.P (Iic T) (P v)) := DFunLike.congr_fun hSqQ (P v)
    _ = Q (P (Sq.P (Iic T) v)) := congrArg Q (DFunLike.congr_fun hSqP v)
    _ = x := congrArg (fun u : completedHilbert.E => Q (P u)) hv
  have hxWide : Sq.P (Iic (2*T)) x = x := calc
    _ = Sq.P (Iic (2*T)) (Sq.P (Iic T) x) := congrArg _ hxSq.symm
    _ = Sq.P (Iic T) x := outer_projection_of_subset Sq measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr (by linarith only [hT₀])) x
    _ = x := hxSq
  have hComp (m : ℕ) : P.comp ((S m).comp P) = S m := by
    let w := Z.window
    let s := r (w.d+m)
    exact wickVertexDyadic_projectedWindowCompatibility cube c (ramp c) (profile c) s
      (wickVertexDyadicStageLength (w.J m)) (w.I m) completedSectors
      (w.cap m) (w.F m) (w.C₁/s) (w.C₂/s^2) le_rfl (Y.U D m) (Y.U D m)
      (Y.windows D hD m) (Y.windows D hD m)
  have hTerm (m : ℕ) (hm : newtonRawKeep Z.window.d i j m) :
      Y.mask j m (S m (Y.mask j m x)) = S m x := by
    let w := Z.window
    let s := r (w.d+m)
    have hw : 2 * (w.C₂ / ((2 : ℝ)^(w.d+m))^2) ≤ T := hWidth s hm.2
    have hS₀ : Sq.P (Iic (2*T)) (S m x) = S m x :=
      opening_dated_square w (Y.U D) m (by linarith only [hw]) hxSq
    have hOutE := DFunLike.congr_fun (hComp m) x
    change P (S m (P x)) = S m x at hOutE
    rw [hxP] at hOutE
    rw [hFix m hm.2 x hxP hxWide, hFix m hm.2 (S m x) hOutE hS₀]
  have hUnmasked := (Y.unmasked i j).window D hD n
  have hMasked := (Y.masked i j).window D hD n
  unfold NewtonColourWindowSum at hUnmasked hMasked
  have hUnmaskedv := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum hUnmasked
  have hMaskedv := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum hMasked
  apply hUnmaskedv.unique
  refine hMaskedv.congr_fun fun m => ?_
  change (if newtonRawKeep Z.window.d i j m then
    (1 : Op completedHilbert) * S m * 1 * Q else 0) v =
      (if newtonRawKeep Z.window.d i j m then Y.mask j m * S m * Y.mask j m * Q else 0) v
  by_cases hm : newtonRawKeep Z.window.d i j m
  · rw [ite_eq_left hm, ite_eq_left hm, one_mul, mul_one]
    have hInput (u : completedHilbert.E) : S m (P u) = S m u := by
      have hc := DFunLike.congr_fun (hComp m) u
      have hc' := DFunLike.congr_fun (hComp m) (P u)
      change P (S m (P u)) = S m u at hc
      change P (S m (P (P u))) = S m (P u) at hc'
      rw [outer_projection_of_subset (base c).F.energy measurableSet_Iic measurableSet_Iic
        subset_rfl u] at hc'
      exact hc'.symm.trans hc
    have hx' : P (Q v) = x := DFunLike.congr_fun
      (number_energy_commute (base c) n D).eq.symm v
    change S m (Q v) = Y.mask j m (S m (Y.mask j m (Q v)))
    rw [← hInput (Q v), ← hInput (Y.mask j m (Q v))]
    have hComm : P (Y.mask j m (Q v)) = Y.mask j m (P (Q v)) :=
      DFunLike.congr_fun ((Y.masks j m).energy measurableSet_Iic).eq.symm (Q v)
    rw [hComm, hx']
    exact (hTerm m hm).symm
  · rw [ite_eq_right hm, ite_eq_right hm]

end QG.Scalar.Dynamics.Einstein
