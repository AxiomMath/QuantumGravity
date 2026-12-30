import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeChargeFrame
import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialTransport

/-! Installed spatial charge insertions in the displaced spectral frame. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory
open private spatial_graph_of_characters from QG.Scalar.Fields.Newton.Cubic.NewtonSpatialTransport
open private chargeCoordinateGraph from QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts

variable {c : Constants} {x : Realized c}

/-- In the common assignment the physical frame first displaces and
dilates, then applies the oscillator calibration. The spectral charge
coordinates of this column have the full radial product on the left. -/
theorem particle_frame_eq (F : Factors x) (hF : Assigned x F) (U : Unitary x.H x.H) :
    (U.trans F.radial).trans x.energyMap.symm = U.trans F.particle := by
  ext v
  rw [hF.1]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

/-- The diagonal remainder of an installed spatial insertion has a strict
power saving throughout the upper clock range, for either sign of b. -/
theorem tangentClock_inverse_count_bound {L b : ℝ} (hL : 0 < L)
    (hUpper : L ^ (-(1/8 : ℝ)) < |b|) :
    (L * b ^ 2)⁻¹ ≤ L ^ (-(3/4 : ℝ)) := by
  have hAbs := pow_le_pow_left₀ (Real.rpow_nonneg hL.le (-(1/8 : ℝ))) hUpper.le 2
  rw [sq_abs] at hAbs
  have hS : L ^ (3/4 : ℝ) ≤ L * b ^ 2 := by
    calc
      _ = L * (L ^ (-(1/8 : ℝ))) ^ 2 := by
        nth_rw 2 [← Real.rpow_one L]
        rw [← Real.rpow_natCast (L ^ (-(1/8 : ℝ))) 2, ← Real.rpow_mul hL.le,
          ← Real.rpow_add hL]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hAbs hL.le
  rw [Real.rpow_neg hL.le]
  exact (inv_le_inv₀ ((Real.rpow_pos_of_pos hL _).trans_le hS)
    (Real.rpow_pos_of_pos hL _)).mpr hS

/-- The fitted coherent spatial coordinate is exact through the full radial
product. Its quadratic remainder is the free charge divided by
the count amplitude, plus the normalized discrepancy of the supplied centre. -/
theorem fitted_spatial_coordinate_installed
    (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (j : Fin 3) {L b : ℝ} (hL : 0 < L) (hb : b ≠ 0) (C : Four)
    {g : Amp} (hg : Amplitude g) (hgω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g))
    (hgq : Amplitude (weightAmp (fun k => at4 (quantum c k) j.succ) g))
    (hgq₁ : Amplitude (weightAmp (fun k => at4 (quantum c k) j.succ) (weightAmp (labelWeight 1) g)))
    (A : OneDateLadder S (weightAmp (fun k => at4 (quantum c k) j.succ) g))
    {v z f q : x.H.E} (hv : Graph ((S.fock c.hbar).energy.power 1) v z)
    (hf : Graph A.Y.operator v f)
    (hq : Graph ((S.fock c.hbar).charge.mult fun p => (at4 p j.succ : ℂ)) v q) :
    let s := L * b ^ 2
    let a := (pairAmp g (weightAmp (fun k => at4 (quantum c k) j.succ) g)).re
    let δ := s * a - (b ^ 2)⁻¹ * C.2 j
    let J := S.displacement (s • g) |>.trans (S.scaling L) |>.trans F.radial |>.trans x.energyMap.symm
    let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
    Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) j.succ).operator
      (J v) (J (f + ((s⁻¹ : ℝ) : ℂ) • q + (δ : ℂ) • v)) := by
  intro s a δ J T
  have hT : Measurable T := by dsimp [T]; fun_prop
  let U := (S.displacement (s • g)).trans (S.scaling L)
  let V := U.trans x.energyMap.symm
  let u := f + ((s⁻¹ : ℝ) : ℂ) • q + (δ : ℂ) • v
  have hOrd : Graph (chargeCoordinateSpectrum x.C.charge hT j.succ).operator (V v) (V u) :=
    freeClock_fitted_coordinate S hF j.succ hL hb C hg hgω hgq hgq₁ A hv hf hq
  let p (k : Space3) : ℂ := ((b ^ 2)⁻¹ * (k j - C.2 j) : ℝ)
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hSymbol : (fun z : Four => (at4 (T z) j.succ : ℂ)) = fun z : Four => p z.2 := rfl
  have hSpec := (chargeCoordinateGraph x.C.charge hT j.succ _ _).mp hOrd
  rw [hSymbol] at hSpec
  have hTransport := transportGraph (transportSymm x.Q.charges) (hp.comp measurable_snd) (U v) (U u)
  have hRadial := spatial_graph_of_characters F.radial
    (F.symmetries F.radial (by simp)).2.2.2.1 hp (U v) (U u) (hTransport.mpr hSpec)
  apply (chargeCoordinateGraph x.C.charge hT j.succ _ _).mpr
  rw [hSymbol]
  exact (transportGraph (transportSymm x.Q.charges) (hp.comp measurable_snd) _ _).mp hRadial

/-- The full normalized spatial coordinate and its linear field spend one
energy order. The price of their difference is exactly the inverse count
plus the absolute scalar defect of the same fitted centre. -/
theorem fitted_spatial_coordinate_installed_price
    (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ j : Fin 3, ∀ {L b : ℝ}, 0 < L → b ≠ 0 → ∀ C : Four,
      ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) →
      let p := fun k => at4 (quantum c k) j.succ
      Amplitude (weightAmp p g) → Amplitude (weightAmp p (weightAmp (labelWeight 1) g)) →
      Amplitude (weightAmp (labelWeight (m+1)) (weightAmp p g)) →
      ∀ (A : OneDateLadder S (weightAmp p g)) {v z : x.H.E},
        let E := (S.fock c.hbar).energy
        Graph (E.power ((m+1 : ℕ) : ℝ)) v z →
        let s := L * b ^ 2
        let δ := s * (pairAmp g (weightAmp p g)).re - (b ^ 2)⁻¹ * C.2 j
        let ε := s⁻¹ + |δ|
        let K := B * normAmp (weightAmp (labelWeight (m+1)) (weightAmp p g))
        let J := S.displacement (s • g) |>.trans (S.scaling L) |>.trans F.radial |>.trans x.energyMap.symm
        let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
        ∃ a f za zf zd : x.H.E,
          Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) j.succ).operator
            (J v) (J a) ∧ Graph A.Y.operator v f ∧
          Graph (E.power m) a za ∧ ‖za‖ ≤ (K + ε) * ‖z‖ ∧
          Graph (E.power m) f zf ∧ ‖zf‖ ≤ K * ‖z‖ ∧
          Graph (E.power m) (a-f) zd ∧ ‖zd‖ ≤ ε * ‖z‖ := by
  obtain ⟨B,hB,hField⟩ := free_vertical_graph_price S c.quantum m
  refine ⟨B,hB,?_⟩
  intro j L b hL hb C g hg hgω p hgq hgq₁ hgW A v z E hz s δ ε K J T
  have hs : 0 < s := mul_pos hL (sq_pos_of_ne_zero hb)
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨z₁,hz₁,_⟩ := powerMono hE
    (show (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) hz
  obtain ⟨zm,hzm,hzmN⟩ := powerMono hE
    (show (m : ℝ) ≤ ((m+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ m) hz
  obtain ⟨f,zf,hf,hzf,hzfN⟩ := hField hgq hgW A hz
  obtain ⟨q,zq,hq,hzq,hzqN⟩ := free_coordinate_graph_price S c.quantum m j.succ hz
  let d := ((s⁻¹ : ℝ) : ℂ) • q + (δ : ℂ) • v
  let zd := ((s⁻¹ : ℝ) : ℂ) • zq + (δ : ℂ) • zm
  have hd : Graph (E.power m) d zd := graphMem.mpr ((E.power m).graph.add_mem
    ((E.power m).graph.smul_mem _ (graphMem.mp hzq))
    ((E.power m).graph.smul_mem _ (graphMem.mp hzm)))
  have hdN : ‖zd‖ ≤ ε * ‖z‖ := by
    calc
      _ ≤ s⁻¹ * ‖zq‖ + |δ| * ‖zm‖ := by
        dsimp only [zd]
        simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
          Real.norm_eq_abs] using norm_add_le (((s⁻¹ : ℝ) : ℂ) • zq) ((δ : ℂ) • zm)
      _ ≤ s⁻¹ * ‖z‖ + |δ| * ‖z‖ := add_le_add
        (mul_le_mul_of_nonneg_left hzqN (inv_nonneg.mpr hs.le))
        (mul_le_mul_of_nonneg_left hzmN (abs_nonneg _))
      _ = _ := by rw [add_mul]
  have ha := fitted_spatial_coordinate_installed F S hF j hL hb C hg hgω hgq hgq₁ A hz₁ hf hq
  refine ⟨f+d,f,zf+zd,zf,zd,?_,hf,graphMem.mpr ((E.power m).graph.add_mem
    (graphMem.mp hzf) (graphMem.mp hd)),?_,hzf,hzfN,?_,hdN⟩
  · simpa only [d, ← add_assoc] using ha
  · exact (norm_add_le _ _).trans ((add_le_add hzfN hdN).trans_eq (by
      change K * ‖z‖ + ε * ‖z‖ = (K + ε) * ‖z‖
      dsimp only [ε]
      ring))
  · rwa [add_sub_cancel_left]

end QG.Scalar.Dynamics.Radiation
