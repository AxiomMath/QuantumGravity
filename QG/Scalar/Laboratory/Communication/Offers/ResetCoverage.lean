import QG.Scalar.Laboratory.Communication.Offers.CoverTransfer
import QG.Spectral.Powers
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! Fourth-moment pilot tails on the actual spectral projections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Boson

/-- Two applications of the centred Stone generator control the
fourth-moment tail on the same physical spectral projection. -/
theorem centered_projection_fourth_tail {H : Hilbert} (Q : Spectrum H)
    (m : ℝ) {v u y : H.E}
    (h₁ : Graph (Q.mult fun e => ((e - m : ℝ) : ℂ)) v u)
    (h₂ : Graph (Q.mult fun e => ((e - m : ℝ) : ℂ)) u y)
    {r : ℝ} (hr : 0 < r) :
    ‖Q.P {e | r < |e - m|} v‖ ^ 2 ≤ ‖y‖ ^ 2 / r^4 := by
  let f (e : ℝ) : ℂ := ((e - m : ℝ) : ℂ)
  let μ := Q.law v
  let E := {e : ℝ | r < |e - m|}
  let _ := Q.finite v
  have hf : Measurable f := by fun_prop
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have hProd : Graph (Q.mult (f * f)) v y := (Spectral.graphProduct hf hf h₁).mp h₂
  have hEq (e : ℝ) : ‖(f * f) e‖ ^ 2 = |e - m| ^ 4 := by
    simp only [Pi.mul_apply, norm_mul, f, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hInt : Integrable (fun e => |e - m| ^ 4) μ := by
    simpa only [hEq] using ((Q.domain _ (hf.mul hf) _).mp hProd.choose)
  have hMoment : ‖y‖ ^ 2 = ∫ e, |e - m| ^ 4 ∂μ := by
    simpa only [hEq] using graphNorm Q (hf.mul hf) hProd
  have hComparison : (∫ e in E, r^4 ∂μ) ≤ ∫ e in E, |e - m| ^ 4 ∂μ := by
    apply setIntegral_mono_on (integrable_const _).integrableOn hInt.integrableOn hE
    intro e he
    exact pow_le_pow_left₀ hr.le (le_of_lt he) 4
  have hBound := hComparison.trans (setIntegral_le_integral hInt (ae_of_all _ fun _ => by positivity))
  rw [setIntegral_const, smul_eq_mul, ← hMoment] at hBound
  rw [← Q.mass _ _ hE]
  exact (le_div_iff₀ (pow_pos hr _)).mpr hBound

private theorem pilot_gain_resolution_lower {n : ℕ} (hn : 2 ≤ n) (i : Fin 10) :
    (n : ℝ)^7 ≤ gain n * resolution n i := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  by_cases hi : i.val ≤ 7
  · simp only [gain, resolution, ite_eq_left hi, zpow_neg, zpow_ofNat]
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hn₀ _), ← pow_add]
  · simp only [gain, resolution, ite_eq_right hi]
    have h : (5 : ℝ) ≤ (n : ℝ)^5 := (by norm_num : (5 : ℝ) ≤ 2^5).trans
      (pow_le_pow_left₀ (by norm_num) hn₂ 5)
    rw [← div_eq_mul_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 5),
      show (12 : ℕ) = 7+5 by decide, pow_add]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hn₀.le _)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {L₀ : Pilot ι}

/-- The ten marginals of the original joint dial suffice. The only
comparison inputs are the two centred graphs for each physical axis. -/
theorem pilot_projection_fourth_tail (D : Dials A L₀) {n : ℕ} (hn : 2 ≤ n)
    (target mean : Values) (v : x.H.E) {C : ℝ}
    (hMean : ∀ i, |mean i - gain n * target i| ≤ gain n * resolution n i / 2)
    (hGraphs : ∀ i, ∃ u y : x.H.E,
      Graph ((w.Φ (A.q (L₀ i))).mult fun e => ((e - mean i : ℝ) : ℂ)) v u ∧
      Graph ((w.Φ (A.q (L₀ i))).mult fun e => ((e - mean i : ℝ) : ℂ)) u y ∧
      ‖y‖ ^ 2 ≤ C * ‖v‖ ^ 2) :
    ‖D.joint.P {y | passes n y target 1}ᶜ v‖ ^ 2 ≤ (160*C/(n : ℝ)^28) * ‖v‖ ^ 2 := by
  let μ := D.joint.law v
  let _ := D.joint.finite v
  let r := (n : ℝ)^7 / 2
  let F := {y | passes n y target 1}ᶜ
  let E (i : Fin 10) := {y : Values | r < |y i - mean i|}
  have hr : 0 < r := by dsimp [r]; positivity
  have hg : 0 < gain n := by unfold gain; positivity
  have hF : MeasurableSet F := (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl
  have hTail (i : Fin 10) : μ.real (E i) ≤ (C * ‖v‖ ^ 2) / r^4 := by
    obtain ⟨u, y, h₁, h₂, hb⟩ := hGraphs i
    let B := {e : ℝ | r < |e - mean i|}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
    have hE : MeasurableSet (E i) := hB.preimage (measurable_pi_apply i)
    rw [show μ.real (E i) = ‖(w.Φ (A.q (L₀ i))).P B v‖ ^ 2 by
      rw [D.joint.mass _ _ hE]
      exact congrArg (fun T : Op x.H => ‖T v‖ ^ 2) (D.read i B hB)]
    exact (centered_projection_fourth_tail _ _ h₁ h₂ hr).trans
      (div_le_div_of_nonneg_right hb (by positivity))
  rw [← D.joint.mass _ _ hF]
  calc
    _ ≤ μ.real (⋃ i, E i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro y hy
      by_contra hMiss
      apply hy
      intro i
      have hcut : |y i - mean i| ≤ r := le_of_not_gt fun h => hMiss (mem_iUnion.mpr ⟨i, h⟩)
      have hhalf : r ≤ gain n * resolution n i / 2 := by
        dsimp [r]
        linarith [pilot_gain_resolution_lower hn i]
      have hdist : |y i - gain n * target i| ≤ gain n * resolution n i :=
        (abs_sub_le _ (mean i) _).trans (by linarith [hcut.trans hhalf, hMean i])
      rw [one_mul, ← show (y i - gain n * target i) / gain n = y i / gain n - target i by
        field_simp]
      rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
      exact hdist.trans_eq (mul_comm _ _)
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin 10, (C * ‖v‖ ^ 2) / r^4 := Finset.sum_le_sum fun i _ => hTail i
    _ = _ := by simp [r]; ring

private theorem graph_hasSum {H : Hilbert} {κ : Type} (Q : Spectrum H)
    {f g : κ → H.E} {v u : H.E} (hf : HasSum f v) (hg : HasSum g u)
    (h : ∀ a, Graph Q.operator (f a) (g a)) : Graph Q.operator v u := by
  apply graphMem.mpr
  apply (Spectral.multClosed Q freqMeas).mem_of_tendsto (hf.prodMk hg)
  exact Eventually.of_forall fun s => Q.operator.graph.sum_mem fun a _ => graphMem.mp (h a)

private theorem occupation_raise_injective (i : ι) (k : ℕ) :
    Function.Injective (fun a : {a : ι → ℕ // a i = 0} => changeNumber a.val i k) := by
  intro a b hab
  apply Subtype.ext
  funext j
  by_cases hji : j = i
  · subst j
    rw [a.property, b.property]
  · have he := congrFun hab j
    simpa [changeNumber, Function.update_of_ne hji] using he

private theorem norm_sq_of_orthogonal_hasSum {H K : Hilbert} {κ : Type}
    {V : κ → Iso K H} (hV : OrthogonalFamily ℂ (fun _ => K.E) V)
    {f : κ → K.E} {v : H.E} (h : HasSum (fun a => V a (f a)) v) :
    HasSum (fun a => ‖f a‖ ^ 2) (‖v‖ ^ 2) := by
  exact (h.norm.pow 2).congr fun s => hV.norm_sum f s

/-- The untouched coordinate may be in any superposition of the
other occupations and the original spectator. The two graph outputs
are obtained by summing the same spectator columns. -/
theorem reset_occupation_graphs {H : Hilbert} (T : Columns H (ι → ℕ))
    (Q : Spectrum H) (i : ι)
    (hLadder : ∀ a u, Graph Q.operator (T.V a u)
      ((Real.sqrt 2)⁻¹ • (Real.sqrt ((a i : ℝ)+1) • T.V (changeNumber a i (a i+1)) u +
        Real.sqrt (a i) • T.V (changeNumber a i (a i-1)) u)))
    (z : {a : ι → ℕ // a i = 0} → T.rem.E) {v : H.E}
    (hZero : HasSum (fun a => T.V a.val (z a)) v) :
    ∃ u y, Graph Q.operator v u ∧ Graph Q.operator u y ∧ ‖y‖ ^ 2 ≤ 9 * ‖v‖ ^ 2 := by
  let G := {a : ι → ℕ // a i = 0}
  let V (k : ℕ) (a : G) := T.V (changeNumber a.val i k)
  let r (k : ℕ) := ∑' a, V k a (z a)
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hV : OrthogonalFamily ℂ (fun _ => T.rem.E) T.V := T.orthogonal
  have hz := norm_sq_of_orthogonal_hasSum (hV.comp Subtype.val_injective) hZero
  have hOrth (k : ℕ) : OrthogonalFamily ℂ (fun _ : G => T.rem.E) (V k) :=
    hV.comp (occupation_raise_injective i k)
  have hSum (k : ℕ) : HasSum (fun a => V k a (z a)) (r k) :=
    ((hOrth k).summable_iff_norm_sq_summable z |>.mpr hz.summable).hasSum
  have hrNorm (k : ℕ) : ‖r k‖ = ‖v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hz.unique (norm_sq_of_orthogonal_hasSum (hOrth k) (hSum k))).symm
  have hFirst : Graph Q.operator v (s • r 1) := by
    apply graph_hasSum Q hZero ((hSum 1).const_smul s)
    intro a
    simpa only [a.property, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul, Real.sqrt_zero,
      zero_smul, add_zero, s, V] using hLadder a.val (z a)
  have hRaw : Graph Q.operator (r 1) (s • (Real.sqrt 2 • r 2 + v)) := by
    apply graph_hasSum Q (hSum 1) (((hSum 2).const_smul (Real.sqrt 2)).add hZero |>.const_smul s)
    intro a
    have hUp : changeNumber (changeNumber a.val i 1) i 2 = changeNumber a.val i 2 := by
      simp [changeNumber, Function.update_idem]
    have hDown : changeNumber (changeNumber a.val i 1) i 0 = a.val := by
      rw [changeNumber, changeNumber, Function.update_idem]
      exact (congrArg (Function.update a.val i) a.property.symm).trans (Function.update_eq_self _ _)
    have hi : changeNumber a.val i 1 i = 1 := by simp [changeNumber]
    have h := hLadder (changeNumber a.val i 1) (z a)
    simpa only [hi, Nat.cast_one, Nat.reduceAdd, Nat.reduceSub, show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_one,
      one_smul, hUp, hDown, V, s] using h
  let y := s • (s • (Real.sqrt 2 • r 2 + v))
  have hSecond : Graph Q.operator (s • r 1) y := by
    simpa only [y, Complex.coe_smul] using
      (graphMem.mpr (Q.operator.graph.smul_mem (s : ℂ) (graphMem.mp hRaw)) :
        Graph Q.operator ((s : ℂ) • r 1) ((s : ℂ) • (s • (Real.sqrt 2 • r 2 + v))))
  have hRoot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hRoot₁ : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hS : ‖s‖ ≤ 1 := by
    dsimp [s]
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hRoot₁
  have hInside : ‖Real.sqrt 2 • r 2 + v‖ ≤ 3 * ‖v‖ := calc
    _ ≤ ‖Real.sqrt 2 • r 2‖ + ‖v‖ := norm_add_le _ _
    _ ≤ 2 * ‖v‖ + ‖v‖ := by
      rw [norm_smul, hrNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add (mul_le_mul_of_nonneg_right hRoot (norm_nonneg _)) le_rfl
    _ = _ := by ring
  have hy : ‖y‖ ≤ 3 * ‖v‖ := by
    dsimp [y]
    rw [norm_smul, norm_smul]
    calc
      _ ≤ 1 * (1 * (3 * ‖v‖)) := by gcongr
      _ = _ := by simp
  exact ⟨_, y, hFirst, hSecond, (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans_eq (by ring)⟩

/-- An exact Weyl covariance transports the full centred graph,
including domain membership, by the same displacement unitary. -/
theorem centered_graph_of_weyl_phase {H : Hilbert} {Q : Spectrum H}
    {U : ℝ → Unitary H H} (hStone : Stone Q U) (V : Unitary H H) (m : ℝ)
    (hPhase : ∀ t v, U t (V v) = wave t m • V (U t v))
    {v u : H.E} (h : Graph Q.operator v u) :
    Graph (Q.mult fun e => ((e - m : ℝ) : ℂ)) (V v) (V u) := by
  have hPhaseDeriv : HasDerivAt (fun t => wave t m) (Complex.I * (m : ℂ)) 0 := by
    have hw := ((((hasDerivAt_id' (0 : ℝ)).mul_const m).ofReal_comp).const_mul Complex.I).cexp
    simpa [wave, Complex.real_smul, smul_eq_mul, mul_comm] using hw
  have hOrbit := (hStone.2 _ _).mpr h
  let F := V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hCarry := F.hasFDerivAt.comp_hasDerivAt 0 hOrbit
  have hCarry' : HasDerivAt (fun t => V (U t v)) (Complex.I • V u) 0 := by
    change HasDerivAt (fun t => V (U t v)) (V (Complex.I • u)) 0 at hCarry
    simpa only [map_smul] using hCarry
  have h0 : U 0 v = v := by
    rw [hStone.1]
    change Q.bounded (wave 0) v = v
    rw [waveZero, boundedOne]
  have hDeriv : HasDerivAt (fun t => U t (V v)) (Complex.I • (V u + m • V v)) 0 := by
    have hD := hPhaseDeriv.smul hCarry'
    simp only [waveZero, Pi.one_apply, one_smul, h0] at hD
    rw [smul_add, ← Complex.coe_smul m, smul_smul]
    exact hD.congr_of_eventuallyEq (Eventually.of_forall fun t => hPhase t v)
  have hG := (hStone.2 _ _).mp hDeriv
  have hCenter := (Spectral.shiftGraph Q (-m) (V v) (V u + m • V v)).mpr hG
  simpa only [sub_eq_add_neg, neg_smul, add_neg_cancel_right] using hCenter

private theorem physical_weyl_center {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (t : ℝ) (v : x.H.E) :
    w.W (t • f) (w.W g v) = wave t (2 * (pairAmp g f).im) • w.W g (w.W (t • f) v) := by
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  have hPhase : ordinaryPhase (t • f) g =
      wave t (2 * (pairAmp g f).im) * ordinaryPhase g (t • f) := by
    rw [ordinaryPhase_eq, ordinaryPhase_eq, wave, ← Complex.exp_add]
    congr 1
    change (pairAmp g ((t : ℂ) • f) - pairAmp ((t : ℂ) • f) g) / 2 =
      Complex.I * (t * (2 * (pairAmp g f).im) : ℝ) +
        (pairAmp ((t : ℂ) • f) g - pairAmp g ((t : ℂ) • f)) / 2
    simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
    push_cast
    linear_combination -(t : ℂ) * pair_skew g f
  rw [QG.Scalar.Laboratory.fixed_mark_weyl w ht hg, QG.Scalar.Laboratory.fixed_mark_weyl w hg ht, add_comm g (t • f),
    smul_smul, hPhase]

/-- On the installed field the displaced pilot is centred at the
printed Weyl shift. Its spectator and all other occupations are free. -/
theorem physical_reset_centered_graphs (A : OscFrame w ι) (i : ι)
    {g : Amp} (hg : Amplitude g) (z : {a : ι → ℕ // a i = 0} → A.rem.E) {v : x.H.E}
    (hZero : HasSum (fun a => A.V a.val (z a)) v) :
    let Q := w.Φ (A.q i)
    let m := 2 * (pairAmp g (A.q i)).im
    ∃ u y, Graph (Q.mult fun e => ((e - m : ℝ) : ℂ)) (w.W g v) u ∧
      Graph (Q.mult fun e => ((e - m : ℝ) : ℂ)) u y ∧ ‖y‖ ^ 2 ≤ 9 * ‖w.W g v‖ ^ 2 := by
  dsimp only
  obtain ⟨u, y, h₁, h₂, hb⟩ := reset_occupation_graphs A.toColumns (w.Φ (A.q i)) i
    (fun a u => (A.numbers i a u).1) z hZero
  have hf := (A.skew.1 i).1
  let V := w.W g
  let m := 2 * (pairAmp g (A.q i)).im
  have hShift (t : ℝ) (v : x.H.E) : w.W (t • A.q i) (V v) =
      wave t m • V (w.W (t • A.q i) v) := physical_weyl_center hf hg t v
  exact ⟨V u, V y, centered_graph_of_weyl_phase (w.physical _ hf) V m hShift h₁,
    centered_graph_of_weyl_phase (w.physical _ hf) V m hShift h₂,
    by simpa only [V, LinearIsometryEquiv.norm_map] using hb⟩

/-- The same physical joint dial tests a displaced column whose tested
coordinates are initially in occupation zero. The other occupations
and the spectator enter with their original coefficients. -/
theorem pilot_reset_projection_fourth_tail (D : Dials A L₀) {n : ℕ} (hn : 2 ≤ n)
    (target : Values) {g : Amp} (hg : Amplitude g) {v : x.H.E}
    (hZero : ∀ i : Fin 10, ∃ z : {a : ι → ℕ // a (L₀ i) = 0} → A.rem.E,
      HasSum (fun a => A.V a.val (z a)) v)
    (hMean : ∀ i, |2 * (pairAmp g (A.q (L₀ i))).im - gain n * target i| ≤
      gain n * resolution n i / 2) :
    ‖D.joint.P {y | passes n y target 1}ᶜ (w.W g v)‖ ^ 2 ≤
      (1440 / (n : ℝ)^28) * ‖v‖ ^ 2 := by
  have h := pilot_projection_fourth_tail D hn target
    (fun i => 2 * (pairAmp g (A.q (L₀ i))).im) (w.W g v) (C := 9) hMean
    (fun i => by
      obtain ⟨z, hz⟩ := hZero i
      exact physical_reset_centered_graphs A (L₀ i) hg z hz)
  simpa only [LinearIsometryEquiv.norm_map, show (160 : ℝ) * 9 = 1440 by norm_num] using h

/-- Countably many subnormalized reference columns may have different
displacements. Their total squared mass is the only mixture weight. -/
theorem pilot_reset_projected_columns_le (D : Dials A L₀) {n : ℕ} (hn : 2 ≤ n)
    (target : Values) (g : ℕ → ValidAmp) (v : ℕ → x.H.E)
    (hMass : (∑' j, ENNReal.ofReal (‖v j‖ ^ 2)) ≤ 1)
    (hZero : ∀ j (i : Fin 10), ∃ z : {a : ι → ℕ // a (L₀ i) = 0} → A.rem.E,
      HasSum (fun a => A.V a.val (z a)) (v j))
    (hMean : ∀ j i, |2 * (pairAmp (g j) (A.q (L₀ i))).im - gain n * target i| ≤
      gain n * resolution n i / 2) :
    (∑' j, ENNReal.ofReal (‖D.joint.P {y | passes n y target 1}ᶜ (w.W (g j) (v j))‖ ^ 2)) ≤
      ENNReal.ofReal (1440 / (n : ℝ)^28) := by
  calc
    _ ≤ ∑' j, ENNReal.ofReal (1440 / (n : ℝ)^28 * ‖v j‖ ^ 2) :=
      ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (pilot_reset_projection_fourth_tail D hn target
          (g j).property (hZero j) (hMean j))
    _ = ENNReal.ofReal (1440 / (n : ℝ)^28) * ∑' j, ENNReal.ofReal (‖v j‖ ^ 2) := by
      simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1440 / (n : ℝ)^28),
        ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (1440 / (n : ℝ)^28) * 1 := by gcongr
    _ = _ := mul_one _

/-- The fourth-moment error fits the allowance used for each opening
branch at the laboratory tolerance. -/
theorem clockResetBudget {n d : ℕ} (hn : 2 ≤ n)
    (hDim : 200 * ((d : ℝ)+1) ≤ (n : ℝ)^10) :
    1440 / (n : ℝ)^28 ≤ clockProjectionBudget n d (2002 / (n : ℝ)) := by
  let N := (n : ℝ)
  let K := 8*((d : ℝ)+1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hOne : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hK : 0 < K := by dsimp [K]; positivity
  change 1440 / N^28 ≤ (2002 / N / (N+1)^8)^2 / K
  rw [show (2002 / N / (N+1)^8)^2 / K =
      (2002 : ℝ)^2 / (N^2 * (N+1)^16 * K) by
    field_simp]
  apply (div_le_div_iff₀ (pow_pos hN 28) (by positivity)).mpr
  calc
    _ ≤ 1440 * (N^2 * (2*N)^16 * K) := by
      have h : N + 1 ≤ 2*N := by linarith
      gcongr
    _ = (754974720 * ((d : ℝ)+1)) * N^18 := by dsimp [K]; ring
    _ ≤ (2002 : ℝ)^2 * N^28 := by
      rw [show N^28 = N^10 * N^18 by ring, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hN.le 18)
      change _ ≤ (2002 : ℝ)^2 * (n : ℝ)^10
      nlinarith only [hDim, show 0 ≤ (d : ℝ) + 1 by positivity]

end QG.Scalar.Measurements.Laboratory
