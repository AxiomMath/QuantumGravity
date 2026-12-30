import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBoundSupport
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBoundPolar

/-! Uniform contact and polarized velocity bounds on each original shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private idealColourCut_row_price from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm
open private idealColourContact_operator_compressions from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBoundSupport

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants} {N : ℕ}

/-- A uniform norm bound on every actual projected zero-spectator contact.
The finite reference here needs only the count cap of the energy window
containing the two active bra legs and the one active ket leg. -/
theorem idealColourContact_physical_norm
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) :
    ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) (B : Op H),
      (∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))) →
      ‖wickVertexDyadic_physicalSymmetry S B‖ ≤
        K * wickVertexDyadicStageLength (w.J n)^122 / idealColourCutRadius w n := by
  obtain ⟨C, hC, hRows⟩ := idealColourCut_row_price P R hρ hρ₀ hρ₁ w S
  refine ⟨2*C*Real.sqrt 50*(2*c.hbar), by positivity [c.quantum], ?_⟩
  intro n B hB
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  let e := idealColourCutEdge w n
  let d := 2*c.hbar/r
  let k := ⌈d/e⌉₊
  let F (j : ℕ) : ℝ := if j ≤ k then 1 else 0
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w n).1
  have hℓPos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have he : 0 < e := idealColourCut_edge_pos w n
  have hd : 0 ≤ d := by dsimp only [d]; positivity [c.quantum]
  have hF (j : ℕ) : |F j| ≤ 1 := by dsimp only [F]; split <;> simp
  have hCap (j : ℕ) (hj : k < j) : F j = 0 := ite_eq_right (not_le.mpr hj)
  have hOne (j : ℕ) (hj : (j : ℝ) < (k : ℝ)+1) : F j = 1 := by
    have hj' : j < k+1 := by exact_mod_cast hj
    exact ite_eq_left (Nat.lt_succ_iff.mp hj')
  have hFloor : d < e*((k : ℝ)+1+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp ((Nat.le_ceil (d/e)).trans_lt (by linarith))
  obtain ⟨U, hU, hPrice, _⟩ := hRows n d hd k F hF hCap
  obtain ⟨L, hL, hBlocks⟩ :=
    wickVertexDyadic_projectedReferencePlane P c R hρ hρ₀ hρ₁ hr hℓ (w.I n)
      (w.meets n) (w.covers n) S 0 k F hF hCap ((k : ℝ)+1) hOne w.energy w.square d hFloor U hU
  have hSame : L = B := by
    ext y
    apply ext_inner_left ℂ
    intro x
    exact (hL x y).trans (hB x y).symm
  subst L
  let M := idealColourCutShell w S n U
  let A := wickVertexDyadic_physicalSymmetry S B
  let Q := (S.fock c.hbar).energy.P (Iic d)
  let J (a : ℕ) := countNumberSector S a
  obtain ⟨hQ, hCounts⟩ := idealColourContact_operator_compressions P R ρ hρ₀ hρ₁ w S n
    (d := d) le_rfl B hB
  have hBlock (a b : ℕ) (hab : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) :
      (J a).comp (M.comp (J b)) = (J a).comp (A.comp (J b)) := by
    have h := hBlocks a b hab
    change (J a).comp (M.comp (J b)) = (J a).comp ((Q.comp (A.comp Q)).comp (J b)) at h
    rw [hQ] at h
    exact h
  have hEqual : (J 2).comp (M.comp (J 1)) + (J 1).comp (M.comp (J 2)) = A := by
    rw [hBlock 2 1 (Or.inl ⟨rfl, rfl⟩), hBlock 1 2 (Or.inr ⟨rfl, rfl⟩)]
    exact hCounts
  have hJ (a : ℕ) (z : H.E) : ‖J a z‖ ≤ ‖z‖ :=
    (fromSpectral (ShellObservable.number.spectral S)).contract (measurableSet_singleton (a : ℝ)) z
  have hBlockNorm (a b : ℕ) : ‖(J a).comp (M.comp (J b))‖ ≤ ‖M‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖J a (M (J b z))‖ ≤ ‖M‖ * ‖z‖
    exact (hJ a _).trans ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hJ b z) (norm_nonneg M)))
  have hRatio : d/e = 48*ℓ := by
    change (2*c.hbar/r)/(c.hbar/(24*r*ℓ)) = _
    field_simp [hr.ne', hℓPos.ne', c.quantum.ne']; ring
  have hCeil : (k : ℝ)+1 ≤ 50*ℓ := by
    have h := Nat.ceil_lt_add_one (div_nonneg hd he.le)
    change (k : ℝ) < d/e+1 at h
    rw [hRatio] at h
    linarith
  have hRoot : Real.sqrt ((k : ℝ)+1) ≤ Real.sqrt 50 * ℓ := by
    calc
      _ ≤ Real.sqrt (50*ℓ) := Real.sqrt_le_sqrt hCeil
      _ = Real.sqrt 50 * Real.sqrt ℓ := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨hℓPos.le, by nlinarith [mul_nonneg hℓPos.le (sub_nonneg.mpr hℓ)]⟩)
        (Real.sqrt_nonneg _)
  calc
    ‖A‖ = ‖(J 2).comp (M.comp (J 1)) + (J 1).comp (M.comp (J 2))‖ := congrArg norm hEqual.symm
    _ ≤ ‖(J 2).comp (M.comp (J 1))‖ + ‖(J 1).comp (M.comp (J 2))‖ := norm_add_le _ _
    _ ≤ ‖M‖ + ‖M‖ := add_le_add (hBlockNorm 2 1) (hBlockNorm 1 2)
    _ ≤ 2*(C*ℓ^121*Real.sqrt ((k : ℝ)+1)*d) := by linarith [hPrice]
    _ ≤ 2*(C*ℓ^121*(Real.sqrt 50*ℓ)*d) := by gcongr
    _ = _ := by
      change _ = (2*C*Real.sqrt 50*(2*c.hbar))*ℓ^122/r
      rw [show ℓ^122 = ℓ^121*ℓ by rw [← pow_succ]]
      dsimp only [d]
      ring

/-- The polarized shell velocity is supported in the same annulus and
agrees with the velocity polarized on the two restricted centres. -/
theorem idealColourVelocityPolar_shell_local
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) (B : Op H)
    (hB : ∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x)))
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y) :
    let A := wickVertexDyadic_physicalSymmetry S B
    let g := idealColourVelocityPolar S c A hX hY
    (∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w n → g k = 0) ∧
      g =ᵐ[volume] idealColourVelocityPolar S c A (idealColourLocalCenter_amplitude w n hX).1
        (idealColourLocalCenter_amplitude w n hY).1 := by
  intro A g
  obtain ⟨hPlus, hEqPlus, _⟩ := idealColourVelocity_shell_local P R ρ hρ₀ hρ₁ w S n B hB
    (amplitude_add hX hY)
  obtain ⟨hMinus, hEqMinus, _⟩ := idealColourVelocity_shell_local P R ρ hρ₀ hρ₁ w S n B hB
    (amplitude_sub hX hY)
  constructor
  · filter_upwards [hPlus, hMinus] with k hp hm hk
    change (1/4 : ℂ) •
      (idealColourVelocity S c A (amplitude_add hX hY) k -
        idealColourVelocity S c A (amplitude_sub hX hY) k) = 0
    rw [hp hk, hm hk, sub_self, smul_zero]
  · have hPlusCut : idealColourLocalCenter w n (X+Y) =
        idealColourLocalCenter w n X + idealColourLocalCenter w n Y := by
      funext k
      by_cases hk : k ∈ idealColourLocalRegion w n <;> simp [idealColourLocalCenter, hk]
    have hMinusCut : idealColourLocalCenter w n (X-Y) =
        idealColourLocalCenter w n X - idealColourLocalCenter w n Y := by
      funext k
      by_cases hk : k ∈ idealColourLocalRegion w n <;> simp [idealColourLocalCenter, hk]
    have hVelocityCongr {U V : Amp} (hU : Amplitude U) (hV : Amplitude V) (h : U = V) :
        idealColourVelocity S c A hU = idealColourVelocity S c A hV := by
      subst V
      rfl
    let hLX := (idealColourLocalCenter_amplitude w n hX).1
    let hLY := (idealColourLocalCenter_amplitude w n hY).1
    have he₁ := hEqPlus.trans (Eventually.of_forall
      (congrFun (hVelocityCongr _ (amplitude_add hLX hLY) hPlusCut)))
    have he₂ := hEqMinus.trans (Eventually.of_forall
      (congrFun (hVelocityCongr _ (amplitude_sub hLX hLY) hMinusCut)))
    exact (he₁.sub he₂).const_smul (1/4 : ℂ)

/-- The polarized velocity has the same uniform shell rate using the product
of the two screened amplitude norms restricted to the physical annulus. -/
theorem idealColourVelocityPolar_shell_norm
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) :
    ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) (B : Op H),
      (∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))) →
      ∀ {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y),
        let A := wickVertexDyadic_physicalSymmetry S B
        normAmp (idealColourVelocityPolar S c A hX hY) ≤
          (K * wickVertexDyadicStageLength (w.J n)^122 / idealColourCutRadius w n) *
            normAmp (idealColourLocalCenter w n X) * normAmp (idealColourLocalCenter w n Y) := by
  obtain ⟨C, hC, hContact⟩ := idealColourContact_physical_norm P R hρ hρ₀ hρ₁ w S
  refine ⟨(3/c.hbar)*C, by positivity [c.quantum], ?_⟩
  intro n B hB X Y hX hY A
  let hLX := (idealColourLocalCenter_amplitude w n hX).1
  let hLY := (idealColourLocalCenter_amplitude w n hY).1
  have he := (idealColourVelocityPolar_shell_local P R ρ hρ₀ hρ₁ w S n B hB hX hY).2
  have hg := idealColourVelocityPolar_amplitude S c A hX hY
  have hg' := idealColourVelocityPolar_amplitude S c A hLX hLY
  rw [← ampLp_norm hg, ampLp_congr hg hg' he, ampLp_norm hg']
  refine (idealColourVelocityPolar_norm S c A hLX hLY).trans ?_
  calc
    _ ≤ (3/c.hbar)*(C*wickVertexDyadicStageLength (w.J n)^122/idealColourCutRadius w n) *
          normAmp (idealColourLocalCenter w n X) * normAmp (idealColourLocalCenter w n Y) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hContact n B hB) (by positivity [c.quantum]))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
