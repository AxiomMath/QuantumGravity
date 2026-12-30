import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalCappedTail

/-! Upper and lower physical energy leakage of the actual annular impulse. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private impulse_active_graph_of_cap from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalCappedTail

variable {H : Hilbert} {c : Constants}

private theorem impulse_shell_projection_norm (E : Spectrum H) {J : Set ℝ}
    (hJ : MeasurableSet J) (v : H.E) : ‖E.P J v‖ ≤ ‖v‖ := by
  rw [← boundedInd E hJ, ← one_mul ‖v‖]
  exact (E.bounded (ind J)).le_of_opNorm_le (boundedNorm E (indBB hJ) zero_le_one
    (fun e => by by_cases he : e ∈ J <;> simp [ind, he])) v

private theorem impulse_shell_high_of_graph (E : Spectrum H) {J : Set ℝ}
    (hJ : MeasurableSet J) {s q d : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hFloor : J ⊆ Ici d) {v z : H.E}
    (hz : Graph (E.mult fun e => powerSymbol q (s+e)) v z) :
    ‖E.P J v‖ ≤ (1+s+d)^(-q)*‖z‖ := by
  let g (e : ℝ) := powerSymbol q (s+e)
  have hg : Measurable g := (powerMeas q).comp (by fun_prop)
  have hP := projectionGraph hJ hg hz
  have hSupp : ∀ᵐ e ∂E.law (E.P J v), e ∈ J := by
    rw [projLaw E hJ]
    exact ae_restrict_mem hJ
  have hBase : 0 < 1+s+d := by positivity
  have hPow : 0 ≤ (1+s+d)^(-q) := Real.rpow_nonneg hBase.le _
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (S := E) bbOne.1 hg hP hPow (by
    filter_upwards [hSupp] with e he
    have he' : d ≤ e := hFloor he
    have hB : 0 < 1+(s+e) := by linarith
    have hp : 0 < (1+s+d)^q := Real.rpow_pos_of_pos hBase _
    simp only [Pi.one_apply, norm_one, g, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hB.le q), Real.rpow_neg hBase.le]
    rw [← div_eq_inv_mul, le_div_iff₀ hp, one_mul]
    exact Real.rpow_le_rpow hBase.le (by linarith) hq)
  rw [graphUnique hy (graphOne E _)] at hyN
  exact hyN.trans (mul_le_mul_of_nonneg_left (impulse_shell_projection_norm E hJ z) hPow)

private theorem impulse_shell_high_block (E : Spectrum H) (hE : E.nonnegative) (U : Unitary H H)
    {s q A d M : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hA : 0 ≤ A) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hGraph : ∀ {v z}, Graph (E.mult fun e => powerSymbol q (s+e)) v z →
      ∃ y, Graph (E.mult fun e => powerSymbol q (s+e)) (U v) y ∧ ‖y‖ ≤ M*‖z‖)
    {J : Set ℝ} (hJ : MeasurableSet J) (hFloor : J ⊆ Ici d) :
    ‖(E.P J).comp ((unitaryOp U).comp (E.P (Iic A)))‖ ≤ M*((1+s+A)/(1+s+d))^q := by
  have hϕ : 0 ≤ M*((1+s+A)/(1+s+d))^q := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hϕ
  intro v
  let P := E.P (Iic A)
  have hv : P (P v) = P v := by
    change (P * P) v = P v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  obtain ⟨z, hz, hzN⟩ := impulse_active_graph_of_cap E hE hs hq hA hv
  obtain ⟨y, hy, hyN⟩ := hGraph hz
  have h := impulse_shell_high_of_graph E hJ hs hq hd hFloor hy
  change ‖E.P J (U (P v))‖ ≤ _
  calc
    _ ≤ (1+s+d)^(-q) * (M * ((1+s+A)^q * ‖v‖)) := by
      refine h.trans (mul_le_mul_of_nonneg_left (hyN.trans
        (mul_le_mul_of_nonneg_left ?_ hM)) (by positivity))
      exact hzN.trans (mul_le_mul_of_nonneg_left (impulse_shell_projection_norm E measurableSet_Iic v)
        (by positivity))
    _ = _ := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 1+s+d),
        Real.div_rpow (by positivity : 0 ≤ 1+s+A) (by positivity : 0 ≤ 1+s+d), div_eq_mul_inv]
      ring

private theorem impulse_shell_low_block (E : Spectrum H) (hE : E.nonnegative) (U : Unitary H H)
    {s q A d M : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hA : 0 ≤ A) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hGraph : ∀ {v z}, Graph (E.mult fun e => powerSymbol q (s+e)) v z →
      ∃ y, Graph (E.mult fun e => powerSymbol q (s+e)) (U.symm v) y ∧ ‖y‖ ≤ M*‖z‖) :
    ‖(E.P (Iic A)).comp ((unitaryOp U).comp (E.P (Ici d)))‖ ≤ M*((1+s+A)/(1+s+d))^q := by
  let T := (E.P (Ici d)).comp ((unitaryOp U.symm).comp (E.P (Iic A)))
  have hT : ‖T‖ ≤ M*((1+s+A)/(1+s+d))^q :=
    impulse_shell_high_block E hE U.symm hs hq hA hd hM hGraph measurableSet_Ici Subset.rfl
  have he : T.adjoint = (E.P (Iic A)).comp ((unitaryOp U).comp (E.P (Ici d))) := by
    simp only [T, ContinuousLinearMap.adjoint_comp, (E.symm _ measurableSet_Ici).adjoint_eq,
      (E.symm _ measurableSet_Iic).adjoint_eq,
      show (unitaryOp U.symm).adjoint = unitaryOp U from U.symm.adjoint_eq_symm,
      ContinuousLinearMap.comp_assoc]
  rw [← he, ContinuousLinearMap.adjoint.norm_map]
  exact hT

/-- For a column in the closed physical energy shell, the lower and upper
escape norms obey the two shifted ratios. The lower bound is obtained by
applying the graph estimate for the opposite orientation to the low cut. -/
theorem shifted_impulse_shell (a : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f)
    {q ζ K M : ℝ} (hq : 0 ≤ q) (hζ : 0 < ζ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K*|b| →
      ∀ (B : WhiteBasis),
        let E := (S.fock c.hbar).energy
        let U := a.W S B (dilate L ((L*t) • f))
        let s := L*b^2
        ∀ {Dmin Dmax Dmin' Dmax' : ℝ}, 0 ≤ Dmin → 0 ≤ Dmax → 0 ≤ Dmin' → 0 ≤ Dmax' →
          ∀ {v : H.E}, E.P (Icc Dmin Dmax) v = v →
          let small := C*L^ζ*((1+s+Dmin')/(1+s+Dmin))^q*‖v‖
          let large := C*L^ζ*((1+s+Dmax)/(1+s+Dmax'))^q*‖v‖
          (‖E.P (Iic Dmin') (U v)‖ ≤ small ∧ ‖E.P (Ioi Dmax') (U v)‖ ≤ large) ∧
          (‖E.P (Iic Dmin') (U.symm v)‖ ≤ small ∧ ‖E.P (Ioi Dmax') (U.symm v)‖ ≤ large) := by
  obtain ⟨C₁,hC₁,h₁⟩ := shifted_impulse a S hf hq hζ hK hM
  obtain ⟨C₂,hC₂,h₂⟩ := shifted_impulse_adjoint a S hf hq hζ hK hM
  let C := max C₁ C₂
  refine ⟨C,hC₁.trans (le_max_left _ _),?_⟩
  intro L b t hL hb ht B E U s Dmin Dmax Dmin' Dmax' hmin hmax hmin' hmax' v hv small large
  let g (e : ℝ) := powerSymbol q (s+e)
  have hs : 0 ≤ s := mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)
  have hE := (S.energyScale c.quantum).nonnegative
  have hC : 0 ≤ C*L^ζ := mul_nonneg
    (zero_le_one.trans (hC₁.trans (le_max_left _ _))) (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hUpper : E.P (Iic Dmax) v = v := by
    conv_lhs => rw [← hv]
    change (E.P (Iic Dmax) * E.P (Icc Dmin Dmax)) v = v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc,
      inter_eq_right.mpr (show Icc Dmin Dmax ⊆ Iic Dmax from fun _ he => he.2), hv]
  have hLower : E.P (Ici Dmin) v = v := by
    conv_lhs => rw [← hv]
    change (E.P (Ici Dmin) * E.P (Icc Dmin Dmax)) v = v
    rw [← E.inter _ _ measurableSet_Ici measurableSet_Icc,
      inter_eq_right.mpr (show Icc Dmin Dmax ⊆ Ici Dmin from fun _ he => he.1), hv]
  have hTransfer (W : Unitary H H) {C₀ : ℝ} (hC₀ : C₀ ≤ C)
      (hW : ∀ {w p}, Graph (E.mult g) w p →
        ∃ y, Graph (E.mult g) (W w) y ∧ ‖y‖ ≤ C₀*L^ζ*‖p‖)
      {w p} (hp : Graph (E.mult g) w p) :
      ∃ y, Graph (E.mult g) (W w) y ∧ ‖y‖ ≤ (C*L^ζ)*‖p‖ := by
    obtain ⟨y, hy, hyN⟩ := hW hp
    exact ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg (zero_le_one.trans hL) _)) (norm_nonneg _))⟩
  have hF : ∀ {w p}, Graph (E.mult g) w p →
      ∃ y, Graph (E.mult g) (U w) y ∧ ‖y‖ ≤ (C*L^ζ)*‖p‖ :=
    hTransfer U (le_max_left _ _) (h₁ hL hb ht B)
  have hB : ∀ {w p}, Graph (E.mult g) w p →
      ∃ y, Graph (E.mult g) (U.symm w) y ∧ ‖y‖ ≤ (C*L^ζ)*‖p‖ :=
    hTransfer U.symm (le_max_right _ _) (h₂ hL hb ht B)
  have hUp (W : Unitary H H) (hW : ∀ {w p}, Graph (E.mult g) w p →
      ∃ y, Graph (E.mult g) (W w) y ∧ ‖y‖ ≤ (C*L^ζ)*‖p‖) :
      ‖E.P (Ioi Dmax') (W v)‖ ≤ large := by
    have hn := impulse_shell_high_block E hE W hs hq hmax hmax' hC hW
      (measurableSet_Ioi (a := Dmax')) Ioi_subset_Ici_self
    have he := ((E.P (Ioi Dmax')).comp ((unitaryOp W).comp (E.P (Iic Dmax)))).le_of_opNorm_le hn v
    change ‖E.P (Ioi Dmax') (W (E.P (Iic Dmax) v))‖ ≤ large at he
    rwa [hUpper] at he
  have hLow (W : Unitary H H) (hW : ∀ {w p}, Graph (E.mult g) w p →
      ∃ y, Graph (E.mult g) (W.symm w) y ∧ ‖y‖ ≤ (C*L^ζ)*‖p‖) :
      ‖E.P (Iic Dmin') (W v)‖ ≤ small := by
    have hn := impulse_shell_low_block E hE W hs hq hmin' hmin hC hW
    have he := ((E.P (Iic Dmin')).comp ((unitaryOp W).comp (E.P (Ici Dmin)))).le_of_opNorm_le hn v
    change ‖E.P (Iic Dmin') (W (E.P (Ici Dmin) v))‖ ≤ small at he
    rwa [hLower] at he
  exact ⟨⟨hLow U hB, hUp U hF⟩, ⟨hLow U.symm hF, hUp U.symm hB⟩⟩

end QG.Scalar.Dynamics.Radiation
