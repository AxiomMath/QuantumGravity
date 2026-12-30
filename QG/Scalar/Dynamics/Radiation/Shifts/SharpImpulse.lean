import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseDrift

/-! The physical cut Weyl impulse preserves the full shifted free-energy graph. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {H : Hilbert} {c : Constants}

private theorem impulse_cut_factor (a : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (t : ℝ) (v : H.E) :
    let g := dilate L (L • f)
    let g' := (L*t) • f
    let P := a.form (shift g)
    let Q := responseLargeKickQuadratic a hL f
    let τ := -1/c.hbar
    let d := (dilationFrame hL).symm (t^2 • P.drift τ)
    a.W S B (dilate L g') (S.scaling L v) =
      wave τ (a.form (shift ((t : ℂ) • g))).r •
        S.scaling L (S.displacement g' (S.M d (Q.action S B (τ*t) v))) := by
  intro g g' P Q τ d
  have hg : Amplitude g := dilate_valid hL (line_valid hf _)
  have hg' : Amplitude g' := line_valid hf _
  have hArgs : dilate L g' = (t : ℂ) • g := by
    change dilate L (((L*t : ℝ) : ℂ) • f) = (t : ℂ) • dilate L ((L : ℂ) • f)
    rw [Complex.ofReal_mul, mul_comm (L : ℂ), ← smul_smul, dilate_smul_amp]
  have hQuad : P.quadraticPart.action S B (τ*t) (S.scaling L v) =
      S.scaling L (Q.action S B (τ*t) v) := by
    symm
    exact WickForm.action_dilation S B hL Q P.quadraticPart
      (fun _ _ => rfl) (fun _ => rfl) rfl (τ*t) v
  have hd : dilationFrame hL d = t^2 • P.drift τ := (dilationFrame hL).apply_symm_apply _
  rw [a.W_apply]
  change S.displacement (dilate L g')
    ((a.form (shift (dilate L g'))).action S B τ (S.scaling L v)) = _
  rw [hArgs, WickForm.action_split, map_smul,
    a.wick_drift_smul hg, a.wick_quadratic_smul S B hg, hQuad, ← hd,
    ← S.scaling_M hL, ← hArgs, ← S.scaling_displacement hL hg']

set_option maxHeartbeats 1000000 in
/-- The signed physical annular impulse, including the cut shear, preserves
the maximal graph for `(1 + L b² + E)^q` at cost `C L^ζ`. The same constant
works throughout the fixed bounds on `|b|` and `|t| / |b|`. -/
theorem shifted_impulse (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) {q ζ K M : ℝ}
    (hq : 0 ≤ q) (hζ : 0 < ζ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K* |b| →
      ∀ (B : WhiteBasis) {v z : H.E},
        Graph ((S.fock c.hbar).energy.mult fun e => powerSymbol q (L*b^2+e)) v z →
        ∃ y, Graph ((S.fock c.hbar).energy.mult fun e => powerSymbol q (L*b^2+e))
          (a.W S B (dilate L ((L*t) • f)) v) y ∧ ‖y‖ ≤ C*L^ζ*‖z‖ := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  let m := ⌈q⌉₊+1
  have hm : 0 < m := by dsimp [m]; omega
  have hqm : q ≤ (m : ℝ) := (Nat.le_ceil q).trans (by dsimp [m]; norm_cast; omega)
  let τ := -1/c.hbar
  let T := |τ| * (K*M)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨δ,hδ,C₀,hC₀,hQuad⟩ := shifted_annular_quadratic_integer a S hf m hT
  obtain ⟨I,hI,hLog⟩ := impulse_annular_log_bound hδ (2*(2*(m+2)+5)*m) (half_pos hζ)
  obtain ⟨C₁,hC₁,hDrift⟩ := shifted_cut_drift_comoving a S hf m hK hM (half_pos hζ)
  obtain ⟨C₂,hC₂,hWeyl⟩ := impulse_comoving_weyl_integer (c := c) S hf m hK
  let C := C₂*C₁*(C₀*I)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₂ hC₁)
    (one_le_mul_of_one_le_of_one_le hC₀ hI)
  refine ⟨C,hC,fun {L b t} hL hb ht B {v z} hz => ?_⟩
  have hLp := zero_lt_one.trans_le hL
  let s := L*b^2
  have hs : 0 ≤ s := mul_nonneg hLp.le (sq_nonneg b)
  let g := dilate L (L • f)
  let g' := (L*t) • f
  let P := a.form (shift g)
  let Q := responseLargeKickQuadratic a hLp f
  let d := (dilationFrame hLp).symm (t^2 • P.drift τ)
  let p := wave τ (a.form (shift ((t : ℂ) • g))).r
  let D := S.scaling L
  let V := a.W S B (dilate L g')
  let U := D.trans (V.trans D.symm)
  have hCov (w : H.E) : V (D w) = D (U w) := (D.apply_symm_apply _).symm
  have hFactor (w : H.E) : U w = p • S.displacement g' (S.M d (Q.action S B (τ*t) w)) := by
    apply D.injective
    rw [← hCov, map_smul]
    exact impulse_cut_factor a S B hLp hf.1 t w
  have hDate : |τ*t| ≤ T := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hb hK)) (abs_nonneg _)
  let J := impulseShiftedEnergy E (L*(1+s)-1)
  have hComoving (w y : H.E) (hy : Graph (J.power m) w y) :
      J.graphBound m (U w) (C*L^ζ*‖y‖) := by
    obtain ⟨y₀,hy₀,hy₀N⟩ := hQuad hLp B hDate
      (show 0 ≤ L*(1+s)-1 by nlinarith [mul_nonneg hLp.le hs]) hy
    obtain ⟨y₁,hy₁,hy₁N⟩ := hDrift hL B hb ht hy₀
    obtain ⟨y₂,hy₂,hy₂N⟩ := hWeyl hL ht hy₁
    refine ⟨p • y₂, ?_, ?_⟩
    · rw [hFactor]
      exact graphMem.mpr ((J.power m).graph.smul_mem p (graphMem.mp hy₂))
    · have hLogL := hLog L hL
      have hN₀ : ‖y₀‖ ≤ (C₀*I)*L^(ζ/2)*‖y‖ :=
        hy₀N.trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hLogL (zero_le_one.trans hC₀)).trans_eq (by ring))
          (norm_nonneg _))
      have hN₁ : ‖y₁‖ ≤ (C₁*L^(ζ/2))*((C₀*I)*L^(ζ/2)*‖y‖) :=
        hy₁N.trans (mul_le_mul_of_nonneg_left hN₀ (by positivity))
      have hp : ‖p‖ = 1 := waveNorm _ _
      rw [norm_smul, hp, one_mul]
      refine hy₂N.trans ((mul_le_mul_of_nonneg_left hN₁ (zero_le_one.trans hC₂)).trans_eq ?_)
      have hPow : L^(ζ/2)*L^(ζ/2) = L^ζ := by rw [← Real.rpow_add hLp]; congr 1; ring
      calc
        _ = C*(L^(ζ/2)*L^(ζ/2))*‖y‖ := by dsimp [C]; ring
        _ = _ := by rw [hPow]
  have hPhysical (w y : H.E)
      (hy : Graph ((impulseShiftedEnergy E s).power m) w y) :
      (impulseShiftedEnergy E s).graphBound m (V w) (C*L^ζ*‖y‖) :=
    impulse_dilation_preserves (c := c) S hL hs U V hCov hComoving hy
  have hC' : 1 ≤ C*L^ζ := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hL hζ.le)
  obtain ⟨y,hy,hyN⟩ := impulse_shift_interpolate hE hs hq hm hqm V hC' hPhysical
    ((impulseShiftedEnergy_graph E s q v z).mpr hz)
  exact ⟨y,(impulseShiftedEnergy_graph E s q _ _).mp hy,hyN⟩

/-- The adjoint satisfies the same bound by the exact signed inverse identity. -/
theorem shifted_impulse_adjoint (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) {q ζ K M : ℝ}
    (hq : 0 ≤ q) (hζ : 0 < ζ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K* |b| →
      ∀ (B : WhiteBasis) {v z : H.E},
        Graph ((S.fock c.hbar).energy.mult fun e => powerSymbol q (L*b^2+e)) v z →
        ∃ y, Graph ((S.fock c.hbar).energy.mult fun e => powerSymbol q (L*b^2+e))
          ((a.W S B (dilate L ((L*t) • f))).symm v) y ∧ ‖y‖ ≤ C*L^ζ*‖z‖ := by
  obtain ⟨C,hC,hW⟩ := shifted_impulse a S hf hq hζ hK hM
  refine ⟨C,hC,fun {L b t} hL hb ht B {v z} hz => ?_⟩
  let g := dilate L ((L*t) • f)
  have hg : Amplitude g := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf.1 _)
  have hNeg : dilate L ((L*(-t)) • f) = -g := by
    change dilate L (((L*(-t) : ℝ) : ℂ) • f) = -dilate L (((L*t : ℝ) : ℂ) • f)
    rw [mul_neg, Complex.ofReal_neg, neg_smul, ← neg_one_smul ℂ
      ((((L*t : ℝ) : ℂ)) • f), dilate_smul_amp, neg_one_smul]
  have hInv : (a.W S B g).symm v = a.W S B (-g) v := by
    apply (a.W S B g).injective
    rw [LinearIsometryEquiv.apply_symm_apply, a.W_inv S B hg]
  obtain ⟨y,hy,hyN⟩ := hW hL hb (t := -t) (by simpa only [abs_neg] using ht) B hz
  rw [hNeg] at hy
  exact ⟨y,hInv.symm ▸ hy,hyN⟩

end QG.Scalar.Dynamics.Radiation
