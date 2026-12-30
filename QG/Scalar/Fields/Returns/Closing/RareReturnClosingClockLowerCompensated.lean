import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockKickedOccupation
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerBudget
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCompensated

/-! The soft dressed graph input to the undifferentiated closing clock. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering QG.Spectral
open private lowerOccupation_vacuum_bounded from
  QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerOccupation
open private markedEnergyOccupation_cut_support from QG.Scalar.Fields.Operators.MarkedNumberSaving
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {H : Hilbert} {c : Constants}

/-- A bounded operator annihilating every compensated remainder and the
vacuum also annihilates the full kicked curve, by its global unit norm. -/
private theorem closing_kicked_annihilation (S : Sectors H) (A : Shear c)
    (B : WhiteBasis) (g : Amp) (a : H.E) (D : Op H) (hVac : D S.vac = 0)
    (hD : ∀ b : ℝ, D (A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • a) = 0) :
    ∀ b : ℝ, D (A.W S B ((b : ℂ) • g) S.vac) = 0 := by
  have hEq (b : ℝ) : D (A.W S B ((b : ℂ) • g) S.vac) = (b : ℂ) • D a := by
    simpa only [map_sub,map_smul,hVac,sub_zero,sub_eq_zero] using hD b
  have ha : D a = 0 := by
    by_contra h
    let t := (‖D‖+1)/‖D a‖
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hp : 0 < ‖D a‖ := norm_pos_iff.mpr h
    have hBound := D.le_opNorm (A.W S B ((t : ℂ) • g) S.vac)
    rw [hEq, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht,
      (A.W S B ((t : ℂ) • g)).norm_map, S.vac_norm, mul_one] at hBound
    have ht' : t*‖D a‖ = ‖D‖+1 := div_mul_cancel₀ _ hp.ne'
    linarith
  intro b
  rw [hEq,ha,smul_zero]

private theorem closing_number_exterior_wave (S : Sectors H) (r : ℝ) (v : H.E) :
    let N := relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ Ioi r}
      (measurableSet_Ioi.preimage continuous_norm.measurable)
    (N.spectral S).P (Ici 1) v = 0 ↔
      ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, r < ‖k j‖) → S.wave n v k = 0 := by
  intro N
  let J := (N.spectral S).P (Ici 1)
  have hI (n : ℕ) (k : Fin n → Space3) : N.value n k ∈ Ici 1 ↔
      (∃ i : Fin n, r < ‖k i‖) := by
    change 1 ≤ ∑ i : Fin n, (if r < ‖k i‖ then (1 : ℝ) else 0) ↔ _
    constructor
    · intro h
      by_contra! hn
      simp only [ite_eq_right (not_lt.mpr (hn _)), Finset.sum_const_zero] at h
      norm_num at h
    · rintro ⟨i,hi⟩
      have h := Finset.single_le_sum (f := fun i : Fin n => if r < ‖k i‖ then (1 : ℝ) else 0)
        (fun i _ => by split <;> norm_num) (Finset.mem_univ i)
      simpa only [ite_eq_left hi] using h
  have hZero (n : ℕ) : S.wave n (0 : H.E) =ᵐ[volume] 0 := by
    simpa using S.wave_smul n (0 : ℂ) v
  constructor
  · intro h n
    filter_upwards [N.spectral_event S (Ici 1) measurableSet_Ici n v, hZero n] with k hk hz
    intro hi
    change S.wave n (J v) k = _ at hk
    rw [show J v = 0 from h, hz, ite_eq_left ((hI n k).mpr hi)] at hk
    exact hk.symm
  · intro h
    apply S.ext
    intro n
    filter_upwards [N.spectral_event S (Ici 1) measurableSet_Ici n v, hZero n, h n]
      with k hk hz hs
    rw [hz,hk,Pi.zero_apply]
    by_cases hi : N.value n k ∈ Ici 1
    · rw [ite_eq_left hi, hs ((hI n k).mp hi)]
    · exact ite_eq_right hi

private theorem closing_lower_cap_erases (S : Sectors H) (h : ℝ) (O : Unitary H H)
    (b₀ : ℝ) (hO : ∀ v, (S.fock h).energy.P (Iic b₀) v = v → O v = v) (u : H.E) :
    (S.fock h).energy.P (Iic b₀) (O u) = (S.fock h).energy.P (Iic b₀) u := by
  let E := (S.fock h).energy
  let J := E.P (Iic b₀)
  have hJ : J.adjoint = J := (E.symm _ measurableSet_Iic).adjoint_eq
  have hFix (v : H.E) : J (J v) = J v :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_refl b₀)).1 v
  change J (O u) = J u
  apply ext_inner_left ℂ
  intro v
  rw [← J.adjoint_inner_left, hJ, ← J.adjoint_inner_left, hJ]
  have hInner := O.inner_map_map (J v) u
  rw [hO (J v) (hFix v)] at hInner
  exact hInner

private theorem closing_soft_weight (S : Sectors H) {h B p : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (j q : ℕ) (hj : p+(q : ℝ) ≤ j)
    {v : H.E} (hSupport : ∀ n, ∀ᵐ k ∂volume,
      (∃ i : Fin n, B < h*‖k i‖) → S.wave n v k = 0) :
    ∃ z, Graph (((markedEnergyOccupation h).spectral S).mult
      (fun x => ((x.1^p/(1+x.2)^j : ℝ) : ℂ))) v z ∧
      ‖z‖ ≤ B^p * ‖closingInverseNumber S h q v‖ := by
  let M := markedEnergyOccupation h
  let f (x : ℝ × ℝ) : ℂ := ((x.1^p/(1+x.2)^j : ℝ) : ℂ)
  let g (x : ℝ × ℝ) : ℂ := closingInverseNumberSymbol q x.2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := (closingInverseNumberSymbol_borel q).1.comp measurable_snd
  have hGraph : Graph ((M.spectral S).mult g) v (closingInverseNumber S h q v) :=
    (M.spectral_graph S hg _ _).mpr fun n =>
      (S.number_graph (hbar := h) (closingInverseNumberSymbol_borel q).1 _ _).mp
        (graphBounded _ (closingInverseNumberSymbol_borel q) _) n
  refine graphOfDomination hf hg hGraph (Real.rpow_nonneg hB _) ?_
  filter_upwards [markedEnergyOccupation_cut_support S hh hSupport] with x hx
  obtain ⟨he,hn,hE⟩ := hx
  have hx₁ : 1 ≤ 1+x.2 := by linarith
  have hx₀ : 0 < 1+x.2 := by positivity
  have hFactor : (1+x.2)^p * (1+x.2)^q ≤ (1+x.2)^j := by
    rw [← Real.rpow_natCast (1+x.2) q, ← Real.rpow_natCast (1+x.2) j,
      ← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ hj
  rw [show ‖f x‖ = x.1^p/(1+x.2)^j from by
      simp only [f,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ x.1^p/(1+x.2)^j)],
    show ‖g x‖ = ((1+x.2)^q)⁻¹ from by
      simp only [g,closingInverseNumberSymbol,abs_of_nonneg hn,Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ((1+x.2)^q)⁻¹)]]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos hx₀ _) (pow_pos hx₀ _)).mpr
  calc
    _ ≤ (B*(1+x.2))^p*(1+x.2)^q := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow he (hE.trans (mul_le_mul_of_nonneg_left (by linarith) hB)) hp) (by positivity)
    _ = B^p*((1+x.2)^p*(1+x.2)^q) := by rw [Real.mul_rpow hB hx₀.le,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hFactor (Real.rpow_nonneg hB _)

/-- The dressed full kick has the lower input graph at every fixed real energy
order. The free date is signed and the weight pays the inverse displacement.
The estimate uses the exact physical caps and installed two-colour rotation. -/
theorem rareReturn_closing_dressed_kicked_weight {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (Z P O : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    (A : Shear c) {δ M J η : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hη : 0 < η) (hη₁ : η < 1)
    {d dMax b₀ edge : ℝ} (hd₀ : 0 ≤ d) (hdMax : d ≤ dMax)
    (hb₀ : 0 ≤ b₀) (hEdge : b₀ < edge)
    (hPrefix : ∀ v, (S.fock c.hbar).energy.P (Iic dMax) v = v → P v = v)
    (hOuter : ∀ v, (S.fock c.hbar).energy.P (Iic b₀) v = v → O v = v)
    (m : ℕ) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
      (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ J →
      let g := L • dilate L f
      ∀ {a : H.E}, HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) a 0 →
      ∀ (b T σ : ℝ), L*b^2 ≤ 1 →
      let E := (S.fock c.hbar).energy
      let u := A.W S B ((b : ℂ) • g) S.vac
      let v := E.P (Iic b₀) (O (Z (P (E.P (Iic d) ((S.fock c.hbar).free (L*T*σ) u)))))
      E.P (Iio edge) v = v ∧
      (∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, L^(-1+η) < ‖k i‖) → S.wave n v k = 0) ∧
      ∀ {p : ℝ}, 0 ≤ p → ∀ j : ℕ, p+(m : ℝ) ≤ j →
      ∃ z, Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun x => ((x.1^p/(1+x.2)^j : ℝ) : ℂ))) v z ∧
        (1+(normAmp (((L*b : ℝ) : ℂ) • f))^2)^m * ‖z‖ ≤
          G L * (c.hbar * L^(-1+η))^p := by
  obtain ⟨K,hK,hColour⟩ := rareReturn_closing_inverseNumber_colour C R hρ hρ₀ hρ₁ w hd hcap S Z hZ m
  obtain ⟨G,hG,hG₀,hKick⟩ := rareReturn_closing_kicked_inverseNumber A S hδ hM hJ m
  refine ⟨fun L => K*G L, radialSubpower_mul (radialSubpower_const K) hG,
    fun L => mul_nonneg hK.le (hG₀ L), ?_⟩
  filter_upwards [hKick, eventually_gt_atTop (0 : ℝ),
    rareReturn_closing_dressed_lower_one_leg C R w hd S Z P O hZ A hδ hM hη hη₁
      hdMax hEdge hPrefix hOuter] with L hKick hL hSoft
  intro B f hf hfBand hfN g a ha b T σ hb E u v
  let F := (freeOrbit (S.fock c.hbar) c.quantum).V (-(L*T*σ),0)
  let J₀ : Op H := (E.P (Iic b₀)).comp
    ((unitaryOp O).comp ((unitaryOp Z).comp ((unitaryOp P).comp
      ((E.P (Iic d)).comp (unitaryOp F)))))
  have hJ₀ (v : H.E) : J₀ v = E.P (Iic b₀) (Z (E.P (Iic d) ((S.fock c.hbar).free (L*T*σ) v))) := by
    change E.P (Iic b₀) (O (Z (P (E.P (Iic d) (F v))))) = _
    have hpFix : P (E.P (Iic d) (F v)) = E.P (Iic d) (F v) :=
      hPrefix _ (DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hdMax).1 (F v))
    rw [closing_lower_cap_erases S c.hbar O b₀ hOuter, hpFix,
      show F v = (S.fock c.hbar).free (L*T*σ) v from translations_time _ _ _]
  have hv : v = J₀ u := by
    change _ = E.P (Iic b₀) (O (Z (P (E.P (Iic d) (F u)))))
    rw [show F u = (S.fock c.hbar).free (L*T*σ) u from translations_time _ _ _]
  have hCapVac {s : ℝ} (hs : 0 ≤ s) : E.P (Iic s) S.vac = S.vac := by
    rw [← boundedInd E measurableSet_Iic,
      lowerOccupation_vacuum_bounded S c.hbar (indBB measurableSet_Iic)]
    change (Iic s).indicator (1 : ℝ → ℂ) 0 • S.vac = S.vac
    rw [indicator_of_mem (mem_Iic.mpr hs),Pi.one_apply,one_smul]
  have hFVac (s : ℝ) : (S.fock c.hbar).free s S.vac = S.vac := by
    rw [← translations_time (S.fock c.hbar)]
    exact vacuum_character (S.fock c.hbar) (-s,0)
  have hJVac : J₀ S.vac = S.vac := by
    rw [hJ₀, hFVac,
      hCapVac hd₀, rareReturn_closing_colour_fixes_vacuum C R w S Z hZ, hCapVac hb₀]
  let r := L^(-1+η)
  let N := relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ Ioi r}
    (measurableSet_Ioi.preimage continuous_norm.measurable)
  let Q := (N.spectral S).P (Ici 1)
  let D := Q.comp J₀
  have hDVac : D S.vac = 0 := by
    change Q (J₀ S.vac) = 0
    rw [hJVac]
    apply (closing_number_exterior_wave S r S.vac).mpr
    intro n
    by_cases hn : n = 0
    · subst n
      exact ae_of_all _ fun _ h => False.elim (by simp at h)
    · exact (vacuum_positive (S.fock c.hbar) hn).mono fun _ h _ => h
  have hD (b' : ℝ) : D (A.W S B ((b' : ℂ) • g) S.vac - S.vac - (b' : ℂ) • a) = 0 := by
    let rem := A.W S B ((b' : ℂ) • g) S.vac - S.vac - (b' : ℂ) • a
    change Q (E.P (Iic b₀) (O (Z (P (E.P (Iic d) (F rem)))))) = 0
    rw [show F rem = (S.fock c.hbar).free (L*T*σ) rem from translations_time _ _ _]
    exact (closing_number_exterior_wave S r _).mpr (hSoft B hf hfBand ha b' T σ).2
  have hQ : Q v = 0 := by
    rw [hv]
    exact closing_kicked_annihilation S A B g a D hDVac hD b
  let K₀ := c.hbar * r
  have hSupport (n : ℕ) : ∀ᵐ k ∂volume,
      (∃ i : Fin n, K₀ < c.hbar*‖k i‖) → S.wave n v k = 0 := by
    filter_upwards [(closing_number_exterior_wave S r v).mp hQ n] with k hk
    rintro ⟨i,hi⟩
    exact hk ⟨i,lt_of_mul_lt_mul_left hi c.quantum.le⟩
  have hvN : ‖closingInverseNumber S c.hbar m v‖ ≤ K*‖closingInverseNumber S c.hbar m u‖ := by
    rw [hv,hJ₀]
    exact (rareReturn_closing_inverseNumber_cap S c.hbar m _ _).trans
      ((hColour _).trans (mul_le_mul_of_nonneg_left
        ((rareReturn_closing_inverseNumber_cap S c.hbar m _ _).trans_eq
          (rareReturn_closing_inverseNumber_free S m _ _)) hK.le))
  have hPrice := hKick B hf hfBand hfN ha b hb
  refine ⟨?_, (closing_number_exterior_wave S r v).mp hQ, ?_⟩
  · change (E.P (Iio edge)*E.P (Iic b₀)) _ = _
    have hSub : Iic b₀ ⊆ Iio edge := fun _ ht => (mem_Iic.mp ht).trans_lt hEdge
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_right.mpr hSub]
  · intro p hp j hjm
    obtain ⟨z,hz,hzN⟩ := closing_soft_weight S c.quantum.le
      (mul_nonneg c.quantum.le (Real.rpow_nonneg hL.le _)) hp j m hjm hSupport
    refine ⟨z,hz,?_⟩
    let a₀ := (1+(normAmp (((L*b : ℝ) : ℂ) • f))^2)^m
    change a₀*‖z‖ ≤ K*G L*K₀^p
    have h₀ : 0 ≤ a₀ := by dsimp [a₀]; positivity
    have h₁ : 0 ≤ K₀^p := Real.rpow_nonneg (mul_nonneg c.quantum.le (Real.rpow_nonneg hL.le _)) _
    calc
      _ ≤ a₀*(K₀^p*‖closingInverseNumber S c.hbar m v‖) := mul_le_mul_of_nonneg_left hzN h₀
      _ ≤ a₀*(K₀^p*(K*‖closingInverseNumber S c.hbar m u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvN h₁) h₀
      _ = K₀^p*K*(a₀*‖closingInverseNumber S c.hbar m u‖) := by ring
      _ ≤ K₀^p*K*G L := mul_le_mul_of_nonneg_left hPrice (by positivity)
      _ = _ := by ring

end QG.Scalar.Fields
