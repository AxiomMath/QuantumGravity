import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseDilation

/-! Exact transport of graph bounds between scaled and physical coordinates. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {H : Hilbert} {c : Constants}

theorem impulse_dilation_preserves (S : Sectors H) {L s p : ℝ}
    (hL : 1 ≤ L) (hs : 0 ≤ s) (U V : Unitary H H)
    (hCov : ∀ v : H.E, V (S.scaling L v) = S.scaling L (U v))
    {C : ℝ} (hU : ∀ v z,
      Graph ((impulseShiftedEnergy (S.fock c.hbar).energy (L*(1+s)-1)).power p) v z →
      (impulseShiftedEnergy (S.fock c.hbar).energy (L*(1+s)-1)).graphBound p (U v) (C*‖z‖))
    {v z : H.E} (hz : Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power p) v z) :
    (impulseShiftedEnergy (S.fock c.hbar).energy s).graphBound p (V v) (C*‖z‖) := by
  let D := S.scaling L
  let g := L^(-p)
  let v₀ := D.symm v
  let z₀ := D.symm (g⁻¹ • z)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hg : 0 < g := Real.rpow_pos_of_pos hLp _
  have hv : D v₀ = v := D.apply_symm_apply v
  have hz' : g • D z₀ = z := by
    simp only [z₀, D.apply_symm_apply, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have h0 := (impulse_dilation_shift_graph (c := c) S (p := p) hL hs v₀ z₀).mpr (by
    change Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power p) (D v₀) (g • D z₀)
    rwa [hv, hz'])
  obtain ⟨y,hy,hyN⟩ := hU v₀ z₀ h0
  have h1 := (impulse_dilation_shift_graph (c := c) S (p := p) hL hs (U v₀) y).mp hy
  have hCov' : V v = D (U v₀) := hv ▸ hCov v₀
  refine ⟨g • D y, ?_, ?_⟩
  · rw [hCov']
    exact h1
  · have hzN : ‖z‖ = g*‖z₀‖ := by
      rw [← hz', norm_smul, Real.norm_of_nonneg hg.le, D.norm_map]
    calc
      _ = g*‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hg.le, D.norm_map]
      _ ≤ g*(C*‖z₀‖) := mul_le_mul_of_nonneg_left hyN hg.le
      _ = C*‖z‖ := by rw [hzN]; ring

theorem impulse_strength_le_shift_sqrt {L b : ℝ} (hL : 1 ≤ L) :
    L*|b| ≤ Real.sqrt (L*(1+L*b^2)) := by
  have hL' : 0 ≤ L := zero_le_one.trans hL
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [mul_pow, sq_abs]
  nlinarith

theorem impulse_comoving_weyl_integer (S : Sectors H) {f : Amp} (hf : Annular f)
    (m : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |t| ≤ K*|b| →
      ∀ {v z : H.E},
        Graph ((impulseShiftedEnergy (S.fock c.hbar).energy (L*(1+L*b^2)-1)).power m) v z →
        (impulseShiftedEnergy (S.fock c.hbar).energy (L*(1+L*b^2)-1)).graphBound m
          (S.displacement ((L*t) • f) v) (C*‖z‖) := by
  obtain ⟨r,R,hr,hR,hsupp⟩ := hf.2.2
  have hR' := (hr.trans hR).le
  obtain ⟨C,hC,hDisp⟩ := shifted_displacement_annular_integer (c := c) S m
  let W := (1+R)^m * (1+r^(-3/4 : ℝ))
  let N := K*normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  let C' := (1+C*(c.hbar*R*W*N)+c.hbar*R*N^2)^m
  have hC' : 1 ≤ C' := by
    apply one_le_pow₀
    have h₁ : 0 ≤ C*(c.hbar*R*W*N) := by dsimp [W]; positivity [c.quantum]
    have h₂ : 0 ≤ c.hbar*R*N^2 := by positivity [c.quantum]
    linarith
  refine ⟨C',hC',fun {L b t} hL ht {v z} hz => ?_⟩
  let s := L*(1+L*b^2)-1
  let g := (L*t) • f
  have hL₀ := zero_lt_one.trans_le hL
  have hs : 0 ≤ s := by dsimp [s]; nlinarith [mul_nonneg hL₀.le (mul_nonneg hL₀.le (sq_nonneg b))]
  have hg : Amplitude g := line_valid hf.1 _
  have hBand : ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0 := by
    exact ae_of_all _ fun k hk => by
      have hk' : ‖k‖ ∉ Icc r R := hk
      simp [g, hsupp k hk']
  have hgN : normAmp g ≤ N*Real.sqrt (1+s) := by
    rw [normAmp_real_smul _ hf.1, abs_mul, abs_of_pos hL₀,
      show 1+s = L*(1+L*b^2) by dsimp [s]; ring]
    calc
      _ ≤ L*(K*|b|)*normAmp f := by gcongr; unfold normAmp; positivity
      _ = N*(L*|b|) := by dsimp [N]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (impulse_strength_le_shift_sqrt hL) hN
  exact hDisp hs hr hR' hN hg hBand hgN hz

/-- Pure Weyl displacement at the scaled annular label preserves the
same real shifted graph in physical coordinates, uniformly in either sign. -/
theorem shifted_ordinary_impulse (S : Sectors H) {f : Amp} (hf : Annular f)
    {q K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |t| ≤ K*|b| →
      ∀ {v z : H.E},
        Graph ((S.fock c.hbar).energy.mult fun e => powerSymbol q (L*b^2+e)) v z →
        ∃ y, Graph ((S.fock c.hbar).energy.mult fun e => powerSymbol q (L*b^2+e))
          (S.displacement (dilate L ((L*t) • f)) v) y ∧ ‖y‖ ≤ C*‖z‖ := by
  let E := (S.fock c.hbar).energy
  let m := ⌈q⌉₊+1
  have hm : 0 < m := by dsimp [m]; omega
  have hqm : q ≤ (m : ℝ) := (Nat.le_ceil q).trans (by dsimp [m]; norm_cast; omega)
  obtain ⟨C,hC,hInt⟩ := impulse_comoving_weyl_integer (c := c) S hf m hK
  refine ⟨C,hC,fun {L b t} hL ht {v z} hz => ?_⟩
  let g := (L*t) • f
  let s := L*b^2
  have hLp := zero_lt_one.trans_le hL
  have hs : 0 ≤ s := mul_nonneg hLp.le (sq_nonneg b)
  have hg : Amplitude g := line_valid hf.1 _
  have hBound (v₀ z₀ : H.E) (hz₀ : Graph ((impulseShiftedEnergy E s).power m) v₀ z₀) :
      (impulseShiftedEnergy E s).graphBound m (S.displacement (dilate L g) v₀) (C*‖z₀‖) :=
    impulse_dilation_preserves (c := c) S hL hs (S.displacement g) (S.displacement (dilate L g))
      (fun u => (S.scaling_displacement hLp hg u).symm)
      (fun u y hy => hInt hL ht hy) hz₀
  obtain ⟨y,hy,hyN⟩ := impulse_shift_interpolate (S.energyScale c.quantum).nonnegative
    hs hq hm hqm (S.displacement (dilate L g)) hC hBound
    ((impulseShiftedEnergy_graph E s q v z).mpr hz)
  exact ⟨y,(impulseShiftedEnergy_graph E s q _ _).mp hy,hyN⟩

end QG.Scalar.Dynamics.Radiation
