import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

/-! Relative commutators for the capped power on finite transfer bands. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Recognition

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields
open private shellSubtractionWeight_borel from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private wickVertexDyadic_energyBin_pair_range
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

set_option autoImplicit false

private def cappedPower (U : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 + min (max x 0) (max U 0)) ^ m

private theorem cappedPower_mono (U : ℝ) (m : ℕ) : Monotone (cappedPower U m) := by
  intro a b hab
  unfold cappedPower
  have hn : 0 ≤ min (max a 0) (max U 0) := le_min (le_max_right _ _) (le_max_right _ _)
  exact pow_le_pow_left₀ (by linarith)
    (add_le_add_right (min_le_min_right _ (max_le_max_right _ hab)) 1) _

private theorem cappedPower_one_le (U : ℝ) (m : ℕ) (x : ℝ) :
    1 ≤ cappedPower U m x := by
  unfold cappedPower
  exact one_le_pow₀ (by linarith only [le_min (le_max_right x 0) (le_max_right U 0)])

private theorem cappedPower_ratio (U : ℝ) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cappedPower U m b / cappedPower U m a - 1 ≤
      (m : ℝ) * ((b-a)/(1+a)) * ((1+b)/(1+a))^m := by
  have hA : 0 < 1+a := by positivity
  have hB : 0 ≤ b := ha.trans hab
  have hCap : 0 < (1 + max U 0)^m := by positivity
  have hMono : 1+a ≤ 1+b := by linarith
  have hEq (x : ℝ) (hx : 0 ≤ x) : cappedPower U m x =
      min ((1+x)^m) ((1+max U 0)^m) := by
    unfold cappedPower
    rw [max_eq_left hx]
    rcases le_total x (max U 0) with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (by positivity) (by linarith) _)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (by positivity) (by linarith) _)]
  rw [hEq a ha, hEq b hB]
  simpa only [Real.rpow_natCast, add_sub_add_left_eq_sub] using
    (wickVertexDyadic_capRatio (p := (m : ℝ)) (a := 1+a) (b := 1+b)
      (L := (1 + max U 0)^m) (Nat.cast_nonneg m) hA hMono hCap m le_rfl)

set_option maxHeartbeats 1000000 in
/-- The relative capped-power commutator is controlled by the transfer
width when the two form factors are each bounded on a spectral interval
by its upper energy half-power. A second commuting weight can retain any
annular overlap factors used in summing the estimates. -/
theorem shell_subtraction_power_band {H : Hilbert} (E : Spectrum H) (T B X : Op H)
    {D w δ A : ℝ} (hw : 0 < w) (hwSmall : 2*w ≤ 1)
    (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hForm : ∀ x y, ‖⟪x,T y⟫_ℂ‖ ≤ δ * (‖B x‖ * ‖B y‖))
    (hFull : ∀ x y, ⟪x,T y⟫_ℂ = ⟪E.P (Icc 0 D) x,T (E.P (Icc 0 D) y)⟫_ℂ)
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x-y|) → (E.P s).comp (T.comp (E.P t)) = 0)
    (hB : ∀ {g : ℝ → ℂ}, IsBoundedBorel g → ∀ v, B (E.bounded g v) = E.bounded g (B v))
    (hX : ∀ {g : ℝ → ℂ}, IsBoundedBorel g → ∀ v, X (E.bounded g v) = E.bounded g (X v))
    (hHalf : ∀ {s : Set ℝ}, MeasurableSet s → ∀ {b : ℝ}, 0 ≤ b → s ⊆ Iic b →
      ∀ v, E.P s v = v → ‖B v‖ ≤ Real.sqrt (A * (1+b)) * ‖X v‖)
    (U : ℝ) (m : ℕ) (x y : H.E) :
    let F := E.bounded (shellSubtractionWeight U m)
    ‖⟪x,F (T y) - T (F y)⟫_ℂ‖ ≤
      (12 * δ * (m : ℝ) * w * A * 2^(m+1)) * (‖X x‖ * ‖X (F y)‖) := by
  intro F
  let Q := E.P (Icc 0 D)
  let f := cappedPower U m
  let g := shellSubtractionWeight U m
  let i (z : ℝ) : ℂ := ((f z)⁻¹ : ℝ)
  let R := E.bounded i
  have hMono : Monotone f := cappedPower_mono U m
  have hPos (z : ℝ) : 0 < f z := zero_lt_one.trans_le (cappedPower_one_le U m z)
  have hf : Measurable f := by unfold f cappedPower; fun_prop
  have hg : IsBoundedBorel g := shellSubtractionWeight_borel U m
  have hi : IsBoundedBorel i := by
    refine ⟨Complex.continuous_ofReal.measurable.comp hf.inv, 1, fun z => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hPos z).le)]
    exact (inv_le_one₀ (hPos z)).mpr (cappedPower_one_le U m z)
  have hG : star g = g := by ext z; exact Complex.conj_ofReal _
  obtain ⟨M, hM⟩ := exists_nat_gt (D/w)
  have hMW : D < w*M := by
    simpa only [mul_comm] using (div_lt_iff₀ hw).mp hM
  let S₀ := Finset.range M
  let J (j : ℕ) := wickVertexDyadic_energyBin w 0 D j
  let P (j : ℕ) := E.P (J j)
  let edge (j k : ℕ) := j ≤ k+1 ∧ k ≤ j+1
  let C : ℝ := 4 * δ * (m : ℝ) * w * A * 2^(m+1)
  have hJ (j : ℕ) : MeasurableSet (J j) := wickVertexDyadic_energyBin_measurable _ _ _ j
  have hInv (v : H.E) : Q (R (F v)) = Q v := by
    apply wickVertexDyadic_event_inverse E measurableSet_Icc hg hi _ v
    intro z _
    change (↑((f z)⁻¹) : ℂ) * ↑(f z) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hPos z).ne', Complex.ofReal_one]
  have hBessel (v : H.E) : ∑ j ∈ S₀, ‖X (P j v)‖^2 ≤ ‖X v‖^2 := by
    have hXP (j : ℕ) : X (P j v) = P j (X v) := by
      unfold P
      rw [← boundedInd E (hJ j)]
      exact hX (indBB (hJ j)) _
    simp only [hXP]
    have hSum := (wickVertexDyadic_energyBin_resolution E hw le_rfl hMW (X v)).2
    change (∑ j ∈ Finset.range M, ‖E.P (wickVertexDyadic_energyBin w 0 D j) (X v)‖ ^ 2) ≤ _
    rw [hSum]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fromSpectral E).toEvents.contract measurableSet_Icc _) 2
  have hRow (j : ℕ) (_ : j ∈ S₀) : (S₀.filter (edge j)).card ≤ 3 := by
    simpa only [edge, and_comm] using wickVertexDyadic_energyBin_degree S₀ j
  have hCol (k : ℕ) (_ : k ∈ S₀) : (S₀.filter (fun j => edge j k)).card ≤ 3 :=
    wickVertexDyadic_energyBin_degree S₀ k
  have hZero (j k : ℕ) (_ : j ∈ S₀) (_ : k ∈ S₀) (hjk : ¬edge j k)
      (u v : H.E) : ⟪P j u, T (P k v)⟫_ℂ = 0 := by
    have hSelf : (P j).adjoint = P j := E.symm _ (hJ j)
    rw [← hSelf, ContinuousLinearMap.adjoint_inner_left]
    have h := DFunLike.congr_fun (hTransfer (hJ j) (hJ k)
      (wickVertexDyadic_energyBin_separated hw hjk)) v
    change P j (T (P k v)) = 0 at h
    rw [h, inner_zero_right]
  have hBlock (j k : ℕ) (_ : j ∈ S₀) (_ : k ∈ S₀) (hjk : edge j k) (u v : H.E) :
      ‖⟪P j u, F (T (R (P k v))) - T (P k v)⟫_ℂ‖ ≤
        C * (‖X (P j u)‖ * ‖X (P k v)‖) := by
    let a := max 0 (w * min (j : ℝ) k)
    let b := a+2*w
    let η := (m : ℝ) * ((b-a)/(1+a)) * ((1+b)/(1+a))^m
    have ha : 0 ≤ a := le_max_left _ _
    have hab : a ≤ b := by dsimp [b]; linarith
    have hb : 0 ≤ b := ha.trans hab
    have hη : 0 ≤ η := by unfold η; positivity
    obtain ⟨hLeft, hRight⟩ := wickVertexDyadic_energyBin_pair_range (e := 0) (D := D) hw.le hjk
    have hfb : f b / f a - 1 ≤ η := cappedPower_ratio U m ha hab
    have hOsc (z : ℝ) (hz : z ∈ Icc a b) :=
      wickVertexDyadic_oscillation_bounds (fun _ _ _ _ h => hMono h) hz (hPos a) hfb
    have hProj (j : ℕ) (v : H.E) : E.P (J j) (P j v) = P j v := by
      have heq := E.inter (J j) (J j) (hJ j) (hJ j)
      rw [inter_self] at heq
      exact (DFunLike.congr_fun heq v).symm
    have h₁ (z : ℝ) (hz : z ∈ J j) : ‖g z - (f a : ℂ)‖ ≤ f a * η :=
      (hOsc z (hLeft hz)).1
    have h₂ (z : ℝ) (hz : z ∈ J k) : ‖(f a : ℂ) * i z - 1‖ ≤ η :=
      (hOsc z (hRight hz)).2.1
    have h₃ (z : ℝ) (hz : z ∈ J k) : ‖i z‖ ≤ (f a)⁻¹ := by
      simpa only [i, Complex.norm_real] using (hOsc z (hRight hz)).2.2
    have hLocal := wickVertexDyadic_relativeSpectralBlock E T B (hJ j) (hJ k) hg hi hG
      hδ hη (hPos a) (fun hg' v => hB hg' v) hForm h₁ h₂ h₃
      (P j u) (P k v) (hProj j u) (hProj k v)
    have hm := hHalf (hJ j) hb (fun _ hz => (hLeft hz).2) (P j u) (hProj j u)
    have hn := hHalf (hJ k) hb (fun _ hz => (hRight hz).2) (P k v) (hProj k v)
    have hProd := mul_le_mul hm hn (norm_nonneg _) (by positivity)
    refine hLocal.trans ((mul_le_mul_of_nonneg_left hProd (by positivity)).trans ?_)
    rw [show (Real.sqrt (A*(1+b)) * ‖X (P j u)‖) * (Real.sqrt (A*(1+b)) * ‖X (P k v)‖) =
      (Real.sqrt (A*(1+b)))^2 * (‖X (P j u)‖ * ‖X (P k v)‖) by ring,
      Real.sq_sqrt (by positivity), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hRatio : (1+b)/(1+a) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by dsimp [b]; linarith)
    have hPrice : (2*δ*η) * (A*(1+b)) =
        4 * δ * (m : ℝ) * w * A * ((1+b)/(1+a))^(m+1) := by
      dsimp only [η]
      rw [show b-a = 2*w by dsimp [b]; ring, pow_succ]
      ring
    rw [hPrice]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio _) (by positivity)
  have hResult := wickVertexDyadic_relativeCut_of_band S₀ P T X Q F R
    (by exact (boundedAdj E hg).trans (congrArg E.bounded hG))
    (wickVertexDyadic_event_multiplier E measurableSet_Icc hg)
    (wickVertexDyadic_event_multiplier E measurableSet_Icc hi)
    (fun j _ => wickVertexDyadic_event_multiplier E (hJ j) hg)
    (fun j _ => wickVertexDyadic_event_multiplier E (hJ j) hi)
    hInv (fun v => (wickVertexDyadic_energyBin_resolution E hw le_rfl hMW v).1)
    hFull hBessel edge 3
    (fun j hj => by convert hRow j hj using 1; rw [Finset.filter_congr_decidable])
    (fun j hj => by convert hCol j hj using 1; rw [Finset.filter_congr_decidable])
    (show 0 ≤ C by dsimp [C]; positivity)
    (fun j hj k hk hjk u v => hZero j k hj hk hjk u v)
    (fun j hj k hk hjk u v => hBlock j k hj hk hjk u v) x y
  refine hResult.trans_eq ?_
  dsimp [C]
  ring

end QG.Scalar.Dynamics.Radiation
