import QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice

/-! The exact centered first and second columns of an additive observable
after a physical ordinary coherent displacement. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

variable {H : Hilbert}

private theorem moving_additive_normalized_action {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w)
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hfw : Amplitude (weightAmp w f))
    (hfw₁ : Amplitude (weightAmp w (weightAmp (labelWeight 1) f)))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement
      (t • (Complex.I • weightAmp w f))))
    {ε β : ℝ} (hε : 0 < ε) {v z y ℓ : H.E}
    (hz : Graph ((S.fock h).energy.power 1) v z)
    (hy : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y)
    (hℓ : Graph X.operator v ℓ) :
    let A := (sharpAdditiveObservable w hw).spectral S
    let D := S.displacement (ε⁻¹ • f)
    let a := (pairAmp f (weightAmp w f)).re
    let d (t : ℝ) := ((β*(ε^2*t)-β*a : ℝ) : ℂ)
    Graph (A.mult d) (D v) (D (β • (ε^2 • y + ε • ℓ))) := by
  dsimp only
  let A := (sharpAdditiveObservable w hw).spectral S
  let q := ε⁻¹
  let D := S.displacement (q • f)
  let g := Complex.I • weightAmp w f
  let a := (pairAmp f (weightAmp w f)).re
  have hPhase : Complex.I • weightAmp w (q • f) = q • g := by
    rw [weightAmp_real_smul, smul_comm]
  have hf₁' : Amplitude (weightAmp (labelWeight 1) (q • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hf₁ _
  have hfw' : Amplitude (weightAmp w (q • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hfw _
  have hfw₁' : Amplitude (weightAmp w (weightAmp (labelWeight 1) (q • f))) := by
    rw [weightAmp_real_smul, weightAmp_real_smul]
    exact line_valid hfw₁ _
  obtain ⟨Y,hY⟩ := ordinaryStone_exists S (line_valid (amplitude_smul Complex.I hfw) q)
  have hY' : Stone Y (fun t => S.displacement
      (t • (Complex.I • weightAmp w (q • f)))) := by simpa only [hPhase] using hY
  have hℓ' := ordinary_graph_real_smul S q hX hY hℓ
  have h := sharpAdditiveObservable_graph_displacement hh S hw (line_valid hf q)
    hf₁' hfw' hfw₁' hY' hz hy hℓ'
  have hPair : (pairAmp (q • f) (weightAmp w (q • f))).re = q^2 * a := by
    rw [weightAmp_real_smul]
    change (pairAmp ((q : ℂ) • f) ((q : ℂ) • weightAmp w f)).re = _
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hPair] at h
  have hScaled := graphSmul freqMeas h ((ε^2 : ℝ) : ℂ)
  have hPlus := graphAdd (A := A) (freqMeas.const_smul _) measurable_const hScaled
    (graphConst A (D v) (-(a : ℂ)))
  have hs : ((ε^2 : ℝ) : ℂ) • freq + (fun _ : ℝ => -(a : ℂ)) =
      fun t : ℝ => ((ε^2*t-a : ℝ) : ℂ) := by
    funext t
    simp [freq, sub_eq_add_neg]
  rw [hs] at hPlus
  have hScaled' := graphSmul ((measurable_const.mul measurable_id).sub_const _ |>.complex_ofReal)
    hPlus (β : ℂ)
  have hs' : (β : ℂ) • (fun t : ℝ => ((ε^2*t-a : ℝ) : ℂ)) =
      fun t : ℝ => ((β*(ε^2*t)-β*a : ℝ) : ℂ) := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  change Graph (A.mult ((β : ℂ) • (fun t : ℝ => ((ε^2*t-a : ℝ) : ℂ)))) (D v)
    ((β : ℂ) • (((ε^2 : ℝ) : ℂ) • (D (y + q • ℓ + (q^2*a) • v)) + (-(a : ℂ)) • D v)) at hScaled'
  rw [hs', ← Complex.ofReal_neg] at hScaled'
  simp only [Complex.coe_smul, ← map_smul, ← map_add] at hScaled'
  have hq₁ : ε^2*q = ε := by dsimp [q]; field_simp
  have hq₂ : ε^2*(q^2*a) = a := by dsimp [q]; field_simp
  have hNorm : ε^2 • (y + q • ℓ + (q^2*a) • v) + (-a) • v =
      ε^2 • y + ε • ℓ := by
    rw [smul_add, smul_add, smul_smul, smul_smul, hq₁, hq₂, neg_smul, add_assoc, add_neg_cancel, add_zero]
  rwa [hNorm] at hScaled'

/-- The first two centered insertions of a measured additive energy are
the corresponding noncommutative powers of its measured Stone and
additive generator columns. The whole spectator sector is unchanged. -/
theorem movingCore_additive_centered_pair {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w) {f : Amp}
    (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hfw : Amplitude (weightAmp w f))
    (hfw₁ : Amplitude (weightAmp w (weightAmp (labelWeight 1) f)))
    {ε β : ℝ} (hε : 0 < ε) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • (Complex.I • weightAmp w f))))
    (G B : Module.End ℂ (movingEnergyCore (S.fock h).energy))
    (hG : ∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v.1 (G v).1)
    (hB : ∀ v, Graph X.operator v.1 (B v).1) :
    let A := (sharpAdditiveObservable w hw).spectral S
    let D := S.displacement (ε⁻¹ • f)
    let a := (pairAmp f (weightAmp w f)).re
    let d (t : ℝ) := ((β*(ε^2*t)-β*a : ℝ) : ℂ)
    let K := (β : ℂ) • ((ε : ℂ) • B + (ε : ℂ)^2 • G)
    ∀ v : movingEnergyCore (S.fock h).energy,
      Graph (A.mult d) (D v.1) (D (K v).1) ∧
      Graph (A.mult (d^2)) (D v.1) (D ((K*K) v).1) := by
  dsimp only
  let A := (sharpAdditiveObservable w hw).spectral S
  let D := S.displacement (ε⁻¹ • f)
  let a := (pairAmp f (weightAmp w f)).re
  let d (t : ℝ) := ((β*(ε^2*t)-β*a : ℝ) : ℂ)
  let K := (β : ℂ) • ((ε : ℂ) • B + (ε : ℂ)^2 • G)
  have hd : Measurable d := ((measurable_const.mul (measurable_const.mul measurable_id)).sub_const _).complex_ofReal
  have hFirst (v : movingEnergyCore (S.fock h).energy) : Graph (A.mult d) (D v.1) (D (K v).1) := by
    have hv : Graph ((S.fock h).energy.power 1) v.1 (movingCorePower (S.fock h).energy 1 v) := by
      exact_mod_cast movingCorePower_graph (S.fock h).energy 1 v
    have h := moving_additive_normalized_action S hh hw hf hf₁ hfw hfw₁ (β := β) hX hε hv (hG v) (hB v)
    convert h using 2
    change (β : ℂ) • ((ε : ℂ) • (B v).1 + (ε : ℂ)^2 • (G v).1) =
      β • (ε^2 • (G v).1 + ε • (B v).1)
    simp only [← Complex.ofReal_pow, Complex.coe_smul]
    rw [add_comm]
  intro v
  refine ⟨hFirst v, ?_⟩
  rw [pow_two, Module.End.mul_apply]
  exact (graphProduct (A := A) (f := d) (g := d) (y := D (K (K v)).1)
    hd hd (hFirst v)).mp (hFirst (K v))

end QG.Scalar.Fields
