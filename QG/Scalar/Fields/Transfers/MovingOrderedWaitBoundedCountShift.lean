import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountShift

/-! Bounded number regulators obey the same exact signed shift as number cuts. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral
open private count_interval_eq_sub from QG.Scalar.Fields.Transfers.MovingOrderedWaitCountShift
open private bbSub boundedSub from QG.Spectral.Continuous
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  distinguishedGraphInverseSymbol_apply from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph

variable {H : Hilbert}

/-- Exact conjugation of any bounded Borel number weight on the original
Fock space. A downward shift beyond vacuum has zero output. -/
theorem trial_shift_number_multiplier (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    let N := (S.fock h).number
    N.bounded f * T = T * N.bounded (fun e => f (e+(d : ℝ))) := by
  intro N
  let g (e : ℝ) := f (e+(d : ℝ))
  have hg : IsBoundedBorel g :=
    ⟨hf.1.comp (measurable_id.add_const _), hf.2.choose, fun e => hf.2.choose_spec (e+(d : ℝ))⟩
  ext v : 1
  apply S.ext
  intro n
  let b := (n : ℝ)-(d : ℝ)
  let J := Ioc (b-1) b
  let I := Ioc ((n : ℝ)-1) n
  let P := N.P J
  let Q := N.P I
  have hI : MeasurableSet I := measurableSet_Ioc
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hShift : Q * T = T * P := by
    dsimp only [P,Q,J,I,N]
    rw [count_interval_eq_sub S h _ _ (by linarith),count_interval_eq_sub S h _ _ (by linarith),
      sub_mul,mul_sub,← hT b,← hT (b-1)]
    rw [show b+(d : ℝ) = n by dsimp [b]; ring,
      show b-1+(d : ℝ) = n-1 by dsimp [b]; ring]
  have hPV : P (N.bounded g v) = f n • P v := by
    apply S.ext
    intro m
    filter_upwards [(S.fock h).count J hJ m (N.bounded g v),
      (S.fock h).count J hJ m v, ShellObservable.number.spectral_bounded S hg m v,
      S.wave_smul m (f n) (P v)] with k ha hb hc hd
    change S.wave m (P (N.bounded g v)) k = _ at ha
    change S.wave m (P v) k = _ at hb
    change S.wave m (N.bounded g v) k = g m • S.wave m v k at hc
    rw [ha,hd,Pi.smul_apply,hb]
    by_cases hm : (m : ℝ) ∈ J
    · have hm₁ : (n : ℝ)-(d : ℝ)-1 < m := hm.1
      have hm₂ : (m : ℝ) ≤ (n : ℝ)-(d : ℝ) := hm.2
      have hm₁' : (n : ℤ)-d-1 < (m : ℤ) := by exact_mod_cast hm₁
      have hm₂' : (m : ℤ) ≤ (n : ℤ)-d := by exact_mod_cast hm₂
      have hmEq : (m : ℤ)+d = (n : ℤ) := by omega
      have hmEq' : (m : ℝ)+(d : ℝ) = (n : ℝ) := by exact_mod_cast hmEq
      rw [ite_eq_left hm,ite_eq_left hm]
      change S.wave m (N.bounded g v) k = f n • S.wave m v k
      rw [hc]
      simp only [g, hmEq']
    · simp only [ite_eq_right hm,smul_zero]
  have hQT : Q (T (N.bounded g v)) = f n • Q (T v) := by
    change (Q*T) (N.bounded g v) = f n • (Q*T) v
    rw [hShift]
    change T (P (N.bounded g v)) = f n • T (P v)
    rw [hPV,map_smul]
  have hn : (n : ℝ) ∈ I := ⟨by change (n : ℝ)-1 < n; linarith,le_rfl⟩
  change S.wave n (N.bounded f (T v)) =ᵐ[volume] S.wave n (T (N.bounded g v))
  filter_upwards [ShellObservable.number.spectral_bounded S hf n (T v),
    (S.fock h).count I hI n (T (N.bounded g v)), (S.fock h).count I hI n (T v),
    S.wave_smul n (f n) (Q (T v))] with k ha hb hc hd
  rw [ite_eq_left hn] at hb hc
  change S.wave n (Q (T (N.bounded g v))) k = S.wave n (T (N.bounded g v)) k at hb
  change S.wave n (Q (T v)) k = S.wave n (T v) k at hc
  change S.wave n (N.bounded f (T v)) k = f n • S.wave n (T v) k at ha
  rw [ha, ← hb,hQT,hd,Pi.smul_apply,hc]

/-- A finite difference bound for a bounded count regulator gives an
operator bound on its commutator with a signed row. The normalized
commutator uses the specified lower number order on the input. -/
theorem trial_shift_bounded_count_commutator (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {b : ℝ} (hb : 0 ≤ b) (hSupport : T * (S.fock h).number.P (Ici b) = T)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (k : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hDifference : ∀ e ≥ b, ‖f (e+(d : ℝ))-f e‖ ≤ K*(1+e)^k) :
    let N := (S.fock h).number
    ‖(N.bounded f * T - T * N.bounded f) * graphInverse N k‖ ≤ ‖T‖*K := by
  intro N
  let P := N.P (Ici b)
  let g (e : ℝ) := f (e+(d : ℝ))
  have hg : IsBoundedBorel g :=
    ⟨hf.1.comp (measurable_id.add_const _), hf.2.choose, fun e => hf.2.choose_spec _⟩
  let z := distinguishedGraphInverseSymbol k
  have hz := distinguishedGraphInverseSymbol_borel k
  have hp := indBB (measurableSet_Ici (a := b))
  let ψ := ind (Ici b) * ((g-f)*z)
  have hψ : IsBoundedBorel ψ := bbMul hp (bbMul (bbSub hg hf) hz)
  have hOp : (N.bounded f * T - T * N.bounded f) * graphInverse N k = T * N.bounded ψ := by
    rw [trial_shift_number_multiplier S h T d hT hf, ← mul_sub]
    have hCalc : N.bounded g - N.bounded f = N.bounded (g-f) :=
      ContinuousLinearMap.ext fun v => (boundedSub N hg hf v).symm
    rw [hCalc, mul_assoc]
    nth_rw 1 [← hSupport]
    rw [mul_assoc]
    congr 1
    ext v : 1
    change P (N.bounded (g-f) (N.bounded z v)) = N.bounded ψ v
    rw [boundedMul N (bbSub hg hf) hz,
      show P = N.bounded (ind (Ici b)) from (boundedInd N measurableSet_Ici).symm,
      boundedMul N hp (bbMul (bbSub hg hf) hz)]
  have hBound : ‖N.bounded ψ‖ ≤ K := by
    apply boundedNorm _ hψ hK
    intro e
    by_cases he : e ∈ Ici b
    · have he₀ : 0 ≤ e := hb.trans he
      have hn : 0 < (1+e)^k := by positivity
      rw [show ψ e = ind (Ici b) e * ((g e-f e)*z e) from rfl,
        ind,indicator_of_mem he,Pi.one_apply,one_mul,norm_mul]
      change ‖g e-f e‖ * ‖distinguishedGraphInverseSymbol k e‖ ≤ K
      rw [distinguishedGraphInverseSymbol_apply k he₀, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      exact (div_le_iff₀ hn).mpr (hDifference e he)
    · simp only [ψ,Pi.mul_apply,ind,indicator_of_notMem he,zero_mul,norm_zero]
      exact hK
  rw [hOp]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))

/-- Bounded truncation of the shifted count power. On nonnegative
occupations the weights increase to the original power as the cap grows. -/
def trialCountPowerClip (L : ℝ) (m : ℕ) (e : ℝ) : ℂ :=
  ((min (1+max e 0) L)^m : ℝ)

theorem trialCountPowerClip_borel {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    IsBoundedBorel (trialCountPowerClip L m) := by
  refine ⟨by unfold trialCountPowerClip; fun_prop, L^m, fun e => ?_⟩
  have hn : 0 ≤ min (1+max e 0) L := le_min (by positivity) hL
  rw [trialCountPowerClip, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn m)]
  exact pow_le_pow_left₀ hn (min_le_right _ _) _

/-- The normalized count regulators converge strongly to the identity
and have norm at most one on the positive occupation spectrum. -/
theorem trialCountPowerClip_normalized (N : Spectrum H) (hN : N.nonnegative) (m : ℕ) :
    (∀ L : ℕ, ‖graphInverse N m * N.bounded (trialCountPowerClip L m)‖ ≤ 1) ∧
    ∀ v, Tendsto (fun L : ℕ => graphInverse N m (N.bounded (trialCountPowerClip L m) v))
      atTop (𝓝 v) := by
  let g := distinguishedGraphInverseSymbol m
  let u (L : ℕ) := g * trialCountPowerClip L m
  have hg := distinguishedGraphInverseSymbol_borel m
  have hu (L : ℕ) : IsBoundedBorel (u L) := bbMul hg (trialCountPowerClip_borel (by positivity) m)
  have hEq (L : ℕ) : graphInverse N m * N.bounded (trialCountPowerClip L m) = N.bounded (u L) :=
    ContinuousLinearMap.ext fun v => boundedMul N hg (trialCountPowerClip_borel (by positivity) m) v
  have hBound (L : ℕ) (e : ℝ) : ‖u L e‖ ≤ 1 := by
    let x := 1+|e|
    let y := min (1+max e 0) (L : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hxy : y ≤ x := (min_le_left _ _).trans (add_le_add_right
      (max_le (le_abs_self e) (abs_nonneg e)) 1)
    change ‖g e * ((y^m : ℝ) : ℂ)‖ ≤ 1
    rw [show g e = (((x^m)⁻¹ : ℝ) : ℂ) from by
      change ((x^(-(m : ℝ)) : ℝ) : ℂ) = _
      rw [Real.rpow_neg hx.le,Real.rpow_natCast]]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, div_le_one (pow_pos hx _)]
    exact pow_le_pow_left₀ hy hxy _
  refine ⟨fun L => by rw [hEq]; exact boundedNorm _ (hu L) zero_le_one (hBound L), fun v => ?_⟩
  have hLim : ∀ᵐ e ∂N.law v, Tendsto (fun L => u L e) atTop (𝓝 ((1 : ℝ → ℂ) e)) := by
    filter_upwards [positiveAE hN v] with e he
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨L₀,hL₀⟩ := exists_nat_ge (1+e)
    filter_upwards [eventually_ge_atTop L₀] with L hL
    have hL' : 1+e ≤ (L : ℝ) := hL₀.trans (by exact_mod_cast hL)
    rw [Pi.one_apply]
    change (1 : ℂ) = g e * trialCountPowerClip L m e
    change (1 : ℂ) = distinguishedGraphInverseSymbol m e * trialCountPowerClip L m e
    rw [distinguishedGraphInverseSymbol_apply m he, trialCountPowerClip, max_eq_left he,
      min_eq_left hL', ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  have ht := boundedTendsto N hu bbOne v (C := 1)
    (Eventually.of_forall fun L => ae_of_all _ (hBound L)) hLim
  rw [boundedOne] at ht
  change Tendsto (fun L : ℕ => (graphInverse N m * N.bounded (trialCountPowerClip L m)) v) atTop (𝓝 v)
  simp_rw [hEq]
  exact ht

/-- The one-order loss is uniform in the regulator cap. The price is
valid also for the finitely many shells with relatively large shifts. -/
theorem trialCountPowerClip_difference {L b e d : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (he : b ≤ e) (m : ℕ) :
    ‖trialCountPowerClip L m (e+d)-trialCountPowerClip L m e‖ ≤
      (|d| * m * (1+ |d| / (1+b))^(m-1)) * (1+e)^(m-1) := by
  let v (e : ℝ) := min (1+max e 0) L
  have hv (t : ℝ) : 0 ≤ v t := le_min (by positivity) hL
  have hDiff : |v (e+d)-v e| ≤ |d| := by
    calc
      _ ≤ |(1+max (e+d) 0)-(1+max e 0)| := by
        simpa only [v, sub_self, abs_zero, max_eq_left (abs_nonneg ((1+max (e+d) 0)-(1+max e 0)))] using
          abs_min_sub_min_le_max (1+max (e+d) 0) L (1+max e 0) L
      _ ≤ |(e+d)-e| := by
        rw [add_sub_add_left_eq_sub]
        exact abs_max_sub_max_le_abs _ _ _
      _ = _ := by rw [add_comm e d, add_sub_cancel_right]
  have he₀ : 0 ≤ e := hb.trans he
  have hMax : max |v (e+d)| |v e| ≤ 1+e+ |d| := by
    rw [abs_of_nonneg (hv _),abs_of_nonneg (hv _)]
    apply max_le
    · have hh : max (e+d) 0 ≤ e+ |d| :=
        max_le (add_le_add_right (le_abs_self d) e) (by positivity)
      exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by rw [max_eq_left he₀]; linarith [abs_nonneg d])
  have hBound : (1+e+ |d|) ≤ (1+ |d| / (1+b))*(1+e) := by
    have hw : (|d| / (1+b)) * (1+b) ≤ (|d| / (1+b)) * (1+e) :=
      mul_le_mul_of_nonneg_left (add_le_add_right he 1) (by positivity)
    rw [div_mul_cancel₀ _ (by positivity : (1+b) ≠ 0)] at hw
    rw [add_mul,one_mul]
    linarith
  change ‖(((v (e+d))^m : ℝ) : ℂ)-((v e)^m : ℝ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |v (e+d)-v e| * (m : ℝ) * (max |v (e+d)| |v e|)^(m-1) :=
      abs_pow_sub_pow_le (v (e+d)) (v e) m
    _ ≤ |d| * (m : ℝ) * (1+e+ |d|)^(m-1) := by gcongr
    _ ≤ |d| * (m : ℝ) * (((1+ |d| / (1+b))*(1+e))^(m-1)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The physical truncated number power has a bounded signed-row
commutator after one fewer inverse occupation power. -/
theorem trial_shift_countPowerClip_commutator (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {b : ℝ} (hb : 0 ≤ b) (hSupport : T * (S.fock h).number.P (Ici b) = T)
    {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    let N := (S.fock h).number
    let A := N.bounded (trialCountPowerClip L m)
    ‖(A * T - T * A) * graphInverse N (m-1)‖ ≤
      ‖T‖ * (|(d : ℝ)| * m * (1+ |(d : ℝ)| / (1+b))^(m-1)) :=
  trial_shift_bounded_count_commutator S h T d hT hb hSupport (trialCountPowerClip_borel hL m)
    (m-1) (by positivity) (fun _ he => trialCountPowerClip_difference hL hb he m)

end QG.Scalar.Fields
