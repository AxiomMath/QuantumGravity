import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberColour
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerOccupation

/-! Signed inverse-number transport through the installed two-colour rotation. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace Topology ContDiff

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering QG.Spectral
open private splitting_timeOne_inverse splitting_stagePrice_bound from
  QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

variable {H : Hilbert}

/-- The bounded inverse number symbol, extended to the whole real line. -/
def closingInverseNumberSymbol (j : ℕ) (n : ℝ) : ℂ :=
  (((1+|n|)^j : ℝ)⁻¹ : ℝ)

theorem closingInverseNumberSymbol_borel (j : ℕ) :
    IsBoundedBorel (closingInverseNumberSymbol j) := by
  refine ⟨by unfold closingInverseNumberSymbol; fun_prop, 1, fun n => ?_⟩
  rw [closingInverseNumberSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg n]))

/-- The bounded inverse of the maximal positive number power. -/
def closingInverseNumber (S : Sectors H) (h : ℝ) (j : ℕ) : Op H :=
  (S.fock h).number.bounded (closingInverseNumberSymbol j)

private theorem closing_inverseNumber_graph (S : Sectors H) (h : ℝ) (j : ℕ) (u v : H.E) :
    Graph ((S.fock h).number.power j) u v ↔ closingInverseNumber S h j v = u := by
  let G := closingInverseNumber S h j
  have hA : Measurable (powerSymbol (j : ℝ)) := powerMeas _
  have hG := closingInverseNumberSymbol_borel j
  have hRead (n : ℕ) :
      S.wave n (G v) =ᵐ[volume] fun k => closingInverseNumberSymbol j n • S.wave n v k :=
    (S.number_graph (hbar := h) hG.1 v (G v)).mp (graphBounded _ hG _) n
  have hInv (n : ℕ) :
      closingInverseNumberSymbol j n * powerSymbol (j : ℝ) n = 1 := by
    rw [closingInverseNumberSymbol, powerSymbol, abs_of_nonneg (Nat.cast_nonneg _),
      Real.rpow_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [show (S.fock h).number.power j = (S.fock h).number.mult (powerSymbol j) from rfl,
    S.number_graph hA]
  constructor
  · intro hu
    apply S.ext
    intro n
    filter_upwards [hRead n, hu n] with k hk hv
    rw [hk, hv, smul_smul, hInv, one_smul]
  · intro hu n
    have hInv' := hInv n
    rw [mul_comm] at hInv'
    filter_upwards [hRead n] with k hk
    rw [← hu, hk, smul_smul, hInv', one_smul]

/-- A positive number graph bound for the signed inverse transports the
inverse number norm of every input, by Hilbert space duality. -/
private theorem closing_inverseNumber_dual (S : Sectors H) (h : ℝ) (j : ℕ)
    (U : Unitary H H) {K : ℝ}
    (hU : ∀ {u v : H.E}, Graph ((S.fock h).number.power j) u v →
      (S.fock h).number.graphBound j (U.symm u) (K*‖v‖)) (v : H.E) :
    ‖closingInverseNumber S h j (U v)‖ ≤ K*‖closingInverseNumber S h j v‖ := by
  let G := closingInverseNumber S h j
  have hSelf : G.adjoint = G := by
    dsimp only [G, closingInverseNumber]
    rw [boundedAdj _ (closingInverseNumberSymbol_borel j)]
    congr 1
    ext n
    simp [closingInverseNumberSymbol]
  have hInner (a : H.E) : ‖⟪a, G (U v)⟫_ℂ‖ ≤ ‖a‖*(K*‖G v‖) := by
    obtain ⟨y,hy,hyN⟩ := hU ((closing_inverseNumber_graph S h j (G a) a).mpr rfl)
    have hy' : G y = U.symm (G a) :=
      (closing_inverseNumber_graph S h j _ _).mp hy
    rw [← G.adjoint_inner_left, hSelf, ← U.apply_symm_apply (G a), U.inner_map_map,
      ← hy', ← hSelf, G.adjoint_inner_left, hSelf]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hyN (norm_nonneg _)).trans_eq (by ring))
  by_cases hz : G (U v) = 0
  · have hK : 0 ≤ K := by
      obtain ⟨y,hy,hyN⟩ := hU ((closing_inverseNumber_graph S h j (G S.vac) S.vac).mpr rfl)
      exact by simpa only [S.vac_norm, mul_one] using (norm_nonneg y).trans hyN
    change ‖G (U v)‖ ≤ _
    rw [hz,norm_zero]
    exact mul_nonneg hK (norm_nonneg _)
  · have hh := hInner (G (U v))
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      pow_two] at hh
    exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hz)

/-- The literal two-colour rotation propagates inverse number norms. -/
theorem rareReturn_closing_inverseNumber_colour {N : ℕ} (C : WickVertexCubeFamily N)
    {c : Constants} (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z) (j : ℕ) :
    ∃ K > (0 : ℝ), ∀ v : H.E, ‖closingInverseNumber S c.hbar j (Z v)‖ ≤
      K*‖closingInverseNumber S c.hbar j v‖ := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  obtain ⟨B,hB,hPrice⟩ := splitting_stagePrice_bound 121
  obtain ⟨K,_,hFlow⟩ := wickVertexDyadic_physicalColour_numberGraph C c R hρ hρ₀ hρ₁ j
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ n := wickVertexDyadicStageLength (w.J n)
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hb (n : ℕ) : ℓ n^121*Real.sqrt ((w.cap n : ℝ)+1)/r n ≤ B := by
    have hr : 2 ≤ r n := by
      simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : 1 ≤ w.d+n)
    have hc := Nat.cast_le (α := ℝ).mpr (hcap n)
    push_cast at hc
    have hcap' : (w.cap n : ℝ) ≤ 2*(r n)^2*(w.J n)^(-1/8 : ℝ) := by
      refine hc.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity [Real.rpow_nonneg (by linarith [(w.stage n).1] : 0 ≤ w.J n) (-1/8)])) (by norm_num)
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (wickVertexDyadic_capStageBound hr (w.stage n).1 (w.stage n).2 hcap')
      (pow_nonneg (zero_le_one.trans (hℓ n)) _)).trans (hPrice _ (w.stage n).1)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  have hC₁ : 0 ≤ w.C₁ := (by positivity [c.quantum.le] : 0 ≤ 2*c.hbar).trans w.energy
  let P := Real.exp (K*B)
  have hP : 0 < P := Real.exp_pos _
  have hBound (i : Fin 2) (v : H.E) :
      ‖closingInverseNumber S c.hbar j (V i 1 v)‖ ≤ P*‖closingInverseNumber S c.hbar j v‖ := by
    apply closing_inverseNumber_dual S c.hbar j (V i 1) (K := P) _ v
    intro u z hz
    rw [splitting_timeOne_inverse C R hρ hρ₀ hρ₁ w hd S i
      (U i) (W i) (V i) (hU i) (hW i) (hV i)]
    simpa only [abs_neg, abs_one, mul_one, P] using
      hFlow S w.d ℓ w.I w.cap w.F D (fun k => by dsimp [D]; positivity [hC₁]) i (fun n => w.C₁/r n)
        (fun n => w.C₂/(r n)^2) hB.le hℓ w.meets w.bounded hb
        (U i) (hU i) (W i) (V i) (hW i) (hV i) (Nat.cast_nonneg j) le_rfl (-1) hz
  refine ⟨P*P, mul_pos hP hP, fun v => ?_⟩
  exact (hBound 1 (V 0 1 v)).trans
    ((mul_le_mul_of_nonneg_left (hBound 0 v) hP.le).trans_eq (by ring))

/-- Energy caps do not increase the inverse number norm. -/
theorem rareReturn_closing_inverseNumber_cap (S : Sectors H) (h : ℝ) (j : ℕ)
    (d : ℝ) (v : H.E) :
    ‖closingInverseNumber S h j ((S.fock h).energy.P (Iic d) v)‖ ≤
      ‖closingInverseNumber S h j v‖ := by
  change ‖(ShellObservable.number.spectral S).bounded (closingInverseNumberSymbol j)
      ((S.fock h).energy.P (Iic d) v)‖ ≤ _
  rw [← boundedInd _ measurableSet_Iic,
    wickVertexDyadic_energyShell_commute S h ShellObservable.number
      (closingInverseNumberSymbol_borel j) (indBB measurableSet_Iic), boundedInd _ measurableSet_Iic]
  exact reached_projection_contract _ measurableSet_Iic _

/-- Signed free flight preserves the inverse number norm. -/
theorem rareReturn_closing_inverseNumber_free {c : Constants} (S : Sectors H) (j : ℕ)
    (t : ℝ) (v : H.E) :
    ‖closingInverseNumber S c.hbar j ((S.fock c.hbar).free t v)‖ =
      ‖closingInverseNumber S c.hbar j v‖ := by
  change ‖(ShellObservable.number.spectral S).bounded (closingInverseNumberSymbol j)
      ((S.fock c.hbar).energy.bounded (forward c.hbar t) v)‖ = _
  rw [wickVertexDyadic_energyShell_commute S c.hbar ShellObservable.number
    (closingInverseNumberSymbol_borel j) (forwardBB _ _)]
  rw [show (S.fock c.hbar).energy.bounded (forward c.hbar t) _ =
    (freeOrbit (S.fock c.hbar) c.quantum).V (-t,0) _ from (translations_time _ _ _).symm]
  exact ((freeOrbit (S.fock c.hbar) c.quantum).V (-t,0)).norm_map _

end QG.Scalar.Fields
