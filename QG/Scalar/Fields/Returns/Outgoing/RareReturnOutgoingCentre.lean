import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts
import QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial
import QG.Boson.Free

/-! Replacing the actual closing displacement by the canonical count label. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- An amplitude error tending to zero gives a norm error on any fixed
vector, for moving bounded comparison labels. The Weyl phase in this
replacement tends to one, even if the comparison labels have no limit. -/
theorem rareReturn_outgoing_displacement_difference (S : Sectors H) {f g : ℕ → Amp}
    (hf : ∀ n, Amplitude (f n)) (hg : ∀ n, Amplitude (g n)) {B : ℝ}
    (hBound : ∀ᶠ n in atTop, normAmp (g n) ≤ B)
    (hClose : Tendsto (fun n => normAmp (f n-g n)) atTop (𝓝 0)) (v : H.E) :
    Tendsto (fun n => S.displacement (f n) v-S.displacement (g n) v) atTop (𝓝 0) := by
  let k (n : ℕ) := f n-g n
  have hk (n : ℕ) : Amplitude (k n) := amplitude_sub (hf n) (hg n)
  have hkLp : Tendsto (fun n => ampLp (k n)) atTop (𝓝 (ampLp 0)) := by
    rw [ampLp_zero]
    apply squeeze_zero_norm (fun n => (ampLp_norm (hk n)).le)
    exact hClose
  have hK := S.displacement_tendsto hk zero_amplitude hkLp v
  rw [S.displacement_zero] at hK
  have hIm : Tendsto (fun n => (pairAmp (g n) (k n)).im) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hClose.const_mul B)
    filter_upwards [hBound] with n hn
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans ((pair_bound (hg n) (hk n)).trans
      (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)))
  let phase (n : ℕ) := ordinaryPhase (g n) (k n)
  have hPhase : Tendsto phase atTop (𝓝 1) := by
    have hCast := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hIm
    simpa only [phase,ordinaryPhase,Function.comp_apply,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero] using (hCast.const_mul (-Complex.I)).cexp
  have hFirst : Tendsto (fun n => ((1 : ℂ)-phase n) • S.displacement (f n) v)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds.sub hPhase : Tendsto (fun n => (1 : ℂ)-phase n) _ (𝓝 (1-1)))
    rw [sub_self] at h
    refine squeeze_zero_norm (fun n => ?_) (by simpa only [norm_zero,zero_mul] using h.norm.mul_const ‖v‖)
    rw [norm_smul,LinearIsometryEquiv.norm_map]
  have hSecond : Tendsto (fun n => S.displacement (g n) (S.displacement (k n) v-v))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖S.displacement (k n) v-v‖) (fun n => ?_) ?_
    · rw [LinearIsometryEquiv.norm_map]
    · simpa only [sub_self,norm_zero] using (hK.sub_const v).norm
  have hEq (n : ℕ) : ((1 : ℂ)-phase n) • S.displacement (f n) v+
      S.displacement (g n) (S.displacement (k n) v-v) =
      S.displacement (f n) v-S.displacement (g n) v := by
    have hWeyl := S.displacement_mul (hg n) (hk n) v
    rw [show g n+k n = f n by dsimp only [k]; abel] at hWeyl
    simp only [sub_smul,one_smul,map_sub,hWeyl,phase]
    abel
  simpa only [zero_add,hEq] using hFirst.add hSecond

/-- The finite-energy norm consumer of the normalized reached-word
estimate. The original centre and the fitted centre are compared in the
label `L²` norm while the scalar phase `γ` stays fixed. -/
theorem rareReturn_outgoing_finite_norm_of_centre (w : Field x) (d : History) (r : Amp)
    (L b γ : ℕ → ℝ) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (hr : Amplitude r)
    (g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hCentre : Tendsto (fun n => normAmp (g n-countScale L b n • r)) atTop (𝓝 0))
    (hReached : ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => (S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v)-
        x.F.free (duration d) v) atTop (𝓝 0)) :
    ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v-
        rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0) := by
  intro D v hv
  obtain ⟨B,hB⟩ := hb
  let s := countScale L b
  let k (n : ℕ) := s n • r
  let V := x.F.free (duration d) v
  have hk (n : ℕ) : Amplitude (k n) := line_valid hr (s n)
  have hKN : ∀ᶠ n in atTop, normAmp (k n) ≤ max B 0*normAmp r := by
    filter_upwards [hL.eventually (eventually_ge_atTop 0)] with n hn
    have hs : 0 ≤ s n := mul_nonneg hn (sq_nonneg _)
    rw [← ampLp_norm (hk n),show k n = ((s n : ℝ) : ℂ) • r from rfl,
      ampLp_smul _ hr,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs,ampLp_norm hr]
    exact mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hD := rareReturn_outgoing_displacement_difference S hg hk hKN hCentre V
  have hR : Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v-
      S.displacement (g n) V) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa only [norm_zero] using (hReached D v hv).norm)
    change ‖rareReturnOutgoingActual w d L b γ n v-S.displacement (g n) V‖ ≤
      ‖(S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v)-V‖
    calc
      _ = ‖S.displacement (g n) ((S.displacement (g n)).symm
            (rareReturnOutgoingActual w d L b γ n v)-V)‖ := by
        rw [map_sub,LinearIsometryEquiv.apply_symm_apply]
      _ ≤ _ := (S.displacement (g n)).norm_map _ |>.le
  have hOrd (n : ℕ) : rareReturnOutgoingOrdinary x d r L b n v = S.displacement (k n) V := by
    change x.F.D (k n) V = _
    rw [hF]
    rfl
  simpa only [zero_add,sub_add_sub_cancel,hOrd] using hR.add hD

/-- On each fixed incident cap, the signed `uniform-ball` rate tends to
zero at bounded counts. The result keeps the reached word, physical
phase and closing label from the normalized comparison. -/
theorem rareReturn_outgoing_finite_norm_of_uniform_ball (w : Field x) (d : History) (r : Amp)
    (L b γ : ℕ → ℝ) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (hr : Amplitude r)
    (g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hCentre : Tendsto (fun n => normAmp (g n-countScale L b n • r)) atTop (𝓝 0))
    (hBall : ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      ∃ R ≥ (1 : ℝ), ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧ ∀ᶠ n in atTop,
        ‖(S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v)-
          x.F.free (duration d) v‖ ≤
          |G n| * (|b n| * R+(L n)^(-(2:ℝ))*R^3)*‖v‖) :
    ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v-
        rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0) := by
  apply rareReturn_outgoing_finite_norm_of_centre w d r L b γ S hF hL hb hr g hg hCentre
  intro D v hv
  obtain ⟨B,hB⟩ := hb
  obtain ⟨R,hR,G,hG,hBall⟩ := hBall D v hv
  let K := max B 0+1
  have hK : 0 ≤ K := (le_max_right B 0).trans (by dsimp only [K]; linarith)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hRate := ((tendsto_rpow_neg_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp hL).const_mul
    ((K*R+R^3)*‖v‖)
  apply squeeze_zero_norm' ?_ (by simpa only [Function.comp_apply,mul_zero] using hRate)
  filter_upwards [hBall,hG (1/4) (by norm_num),hL.eventually (eventually_ge_atTop 1)]
    with n hBall hG hLn
  have hPos : 0 < L n := zero_lt_one.trans_le hLn
  have hRoot : Real.sqrt (L n) * |b n| ≤ K := by
    have hSq : (Real.sqrt (L n) * |b n|)^2 ≤ B := by
      rw [mul_pow,Real.sq_sqrt hPos.le,sq_abs]
      exact hB n
    nlinarith only [hSq,le_max_left B 0,
      sq_nonneg (Real.sqrt (L n)*|b n|-(1/2 : ℝ)),show K = max B 0+1 from rfl]
  have hbRate : |b n| ≤ K*(L n)^(-(1/2) : ℝ) := by
    rw [Real.rpow_neg hPos.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.2 hPos),
      mul_comm]
    exact hRoot
  have hInv : (L n)^(-(2:ℝ)) ≤ (L n)^(-(1/2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)
  have hSum : |b n| * R+(L n)^(-(2:ℝ))*R^3 ≤ (K*R+R^3)*(L n)^(-(1/2) : ℝ) := by
    calc
      _ ≤ (K*(L n)^(-(1/2) : ℝ))*R+(L n)^(-(1/2) : ℝ)*R^3 :=
        add_le_add (mul_le_mul_of_nonneg_right hbRate hR₀)
          (mul_le_mul_of_nonneg_right hInv (pow_nonneg hR₀ _))
      _ = _ := by ring
  rw [zero_add] at hG
  refine hBall.trans ?_
  calc
    _ ≤ (L n)^(1/4 : ℝ)*((K*R+R^3)*(L n)^(-(1/2) : ℝ))*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hG hSum (by positivity) (by positivity)) (norm_nonneg _)
    _ = (K*R+R^3)*‖v‖*((L n)^(1/4 : ℝ)*(L n)^(-(1/2) : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hPos,show (1/4 : ℝ)+(-(1/2)) = -(1/4) by norm_num]

private theorem outgoing_line_norm {r : Amp} (hr : Amplitude r) (b : ℝ) :
    normAmp (b • r) = |b| * normAmp r := by
  rw [← ampLp_norm (line_valid hr b),show b • r = (b : ℂ) • r from rfl,
    ampLp_smul _ hr,norm_smul,Complex.norm_real,Real.norm_eq_abs,ampLp_norm hr]

/-- For a fixed label with the weighted amplitudes used by ordinary
displacement propagation, bounded counts supply the integer comparison
graphs uniformly. The signed free wait has unit price in the same graph. -/
theorem rareReturn_outgoing_ordinary_integer_of_label (d : History) {r : Amp}
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hr : Amplitude r) (hr₁ : Amplitude (weightAmp (labelWeight 1) r))
    (hω : Amplitude (weightAmp (fun k => c.hbar*‖k‖) r))
    (hω₁ : Amplitude (weightAmp (fun k => c.hbar*‖k‖) (weightAmp (labelWeight 1) r)))
    (hWeight : ∀ j : ℕ, Amplitude (weightAmp (labelWeight (j+1))
      (Complex.I • weightAmp (fun k => c.hbar*‖k‖) r))) :
    ∀ p : ℕ, ∃ C ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power p) v z → x.F.energy.graphBound p
        (rareReturnOutgoingOrdinary x d r L b n v) (C*‖z‖) := by
  intro p
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC,hPropagate⟩ := moving_displacement_power_polynomial S c.quantum p
  let s := countScale L b
  let A := max B 0
  let ω (k : Space3) := c.hbar*‖k‖
  let f (j : ℕ) := weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω r)
  let M := A*∑ j ∈ Finset.range p, normAmp (f j)
  let Z := (A*normAmp r)*(A*normAmp (weightAmp ω r))
  have hA : 0 ≤ A := le_max_right _ _
  have hM : 0 ≤ M := mul_nonneg hA (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) (mul_nonneg hA (Real.sqrt_nonneg _))
  refine ⟨(3+C*M+Z)^p,one_le_pow₀ (by nlinarith),?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop 0)] with n hn
  intro v z hz
  have hs₀ : 0 ≤ s n := mul_nonneg hn (sq_nonneg _)
  have hsA : |s n| ≤ A := by rw [abs_of_nonneg hs₀]; exact (hB n).trans (le_max_left _ _)
  let g := s n • r
  have hg : Amplitude g := line_valid hr _
  have hg₁ : Amplitude (weightAmp (labelWeight 1) g) := by
    rw [show g = s n • r from rfl,weightAmp_real_smul]
    exact line_valid hr₁ _
  have hgω : Amplitude (weightAmp ω g) := by
    rw [show g = s n • r from rfl,weightAmp_real_smul]
    exact line_valid hω _
  have hgω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    rw [show g = s n • r from rfl,weightAmp_real_smul,weightAmp_real_smul]
    exact line_valid hω₁ _
  have hWeights (j : ℕ) (hj : j < p) :
      Amplitude (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ∧
      normAmp (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ≤ M := by
    rw [show g = s n • r from rfl,weightAmp_real_smul,smul_comm Complex.I (s n),
      weightAmp_real_smul]
    change Amplitude (s n • f j) ∧ normAmp (s n • f j) ≤ M
    refine ⟨line_valid (hWeight j) _,?_⟩
    rw [outgoing_line_norm (hWeight j)]
    exact mul_le_mul hsA (Finset.single_le_sum (f := fun j => normAmp (f j))
      (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_range.mpr hj)) (Real.sqrt_nonneg _) hA
  have hMean : |(pairAmp g (weightAmp ω g)).re| ≤ Z := by
    apply (Complex.abs_re_le_norm _).trans ((pair_bound hg hgω).trans ?_)
    rw [show g = s n • r from rfl,weightAmp_real_smul,outgoing_line_norm hr,
      outgoing_line_norm hω]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hsA (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hsA (Real.sqrt_nonneg _))
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg hA (Real.sqrt_nonneg _))
  have hzF : Graph ((S.fock c.hbar).energy.power p) v z := by simpa only [hF] using hz
  have hFree : Graph ((S.fock c.hbar).energy.power p)
      ((S.fock c.hbar).free (duration d) v) ((S.fock c.hbar).free (duration d) z) :=
    boundedPreserves (powerMeas p) (forwardBB c.hbar (duration d)) hzF
  obtain ⟨y,hy,hyN⟩ := hPropagate hg hg₁ hgω hgω₁ M hM hWeights hFree
  refine ⟨y,?_ ,hyN.trans ?_⟩
  · change Graph (x.F.energy.power p) (x.F.D g (x.F.free (duration d) v)) y
    rwa [hF]
  · rw [← hF,QG.Scalar.Scattering.free_norm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)

end QG.Scalar.Fields
