import QG.Scalar.Integration.Calibration.RegisteredPrincipalCharge

/-! Uniformity of the signed comparison at one fixed prior stage on both references. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

private theorem charge_poly_add {a b C D R : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {i j : ℕ} (ha : a ≤ C * R^i) (hb : b ≤ D * R^j) :
    a + b ≤ (C + D) * R^(i+j) := by
  rw [add_mul]
  exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hR (Nat.le_add_right _ _)) hC)) (hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (Nat.le_add_left _ _)) hD))

private theorem charge_poly_absorb (c : Constants) {M C d R : ℝ}
    (hR : 1 ≤ R) (hC : c.length * C ≤ R) (hd : 0 ≤ d) {e : ℕ} (h : M ≤ C * R^e) :
    length c R * (d * M) ≤ R^(e+2) * d := by
  have hp := zero_le_one.trans hR
  calc
    _ ≤ length c R * (d * (C * R^e)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h hd) (mul_nonneg hp (Real.sqrt_nonneg _))
    _ = c.length * C * (R * R^e * d) := by unfold length; ring
    _ ≤ R * (R * R^e * d) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [pow_add]; ring

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)}
  {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
  {o s : OperatingData completedHilbert} {J : ℝ} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
  (reg : ∀ (i : Bool) (a : ℝ) (n : ℕ), ∀ j : Fin (Geometry.prior.count n),
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Geometry.prior.e j))) ∧
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Complex.I • Geometry.prior.e j))))
  (h : RegisteredPair F p q o s)

local notation "x₀" => finalCut F p o
local notation "F₀" => registeredFactors F p o
local notation "T₀" => RegisteredPair.selectedReceiverControls B reg h
local notation "s₀" => RegisteredPair.selectedReceiverRecentering B reg h

/-- Both literal inverse quadratures on one compact set, at a specified order. -/
def registeredInversePrice (n : ℕ) (i : Bool) (K : Set ℝ) (l : ℕ) : Prop :=
  ∃ X ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (Geometry.prior.count n),
    xNorm l (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Geometry.prior.e j))) ≤ X ∧
    xNorm l (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Complex.I • Geometry.prior.e j))) ≤ X

private theorem registeredInversePrice_both (n : ℕ) (K : Bool → Set ℝ) (l : ℕ)
    (hPrice : ∀ i, registeredInversePrice B n i (K i) l) :
    ∃ X ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ j : Fin (Geometry.prior.count n),
      xNorm l (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Geometry.prior.e j))) ≤ X ∧
      xNorm l (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e j))) ≤ X := by
  unfold registeredInversePrice at hPrice
  choose X hX hPrice using hPrice
  let M := max (X false) (X true)
  have hMax (i : Bool) : X i ≤ M := by cases i <;> simp [M]
  refine ⟨M, (hX false).trans (hMax false), ?_⟩
  intro i a ha j
  exact ⟨(hPrice i a ha j).1.trans (hMax i), (hPrice i a ha j).2.trans (hMax i)⟩

/-- One power absorbs all four graph prices and the physical length.
The Gaussian, recentering and dates are fixed before either product. -/
theorem RegisteredPair.selectedReceiverLatePrice
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ)
    (hSix : ∀ i, registeredInversePrice B n i (K i) 6)
    (hPower : ∀ l i, registeredInversePrice B n i (K i) (2*l+1)) :
    ∃ m : ℕ, ∀ᶠ R in atTop, ∀ i a, a ∈ K i →
      let T := T₀ i a n
      let z := s₀ i a n R
      |calibrationComovingFittedError T (lateShear c) completedSectors whiteBasis R z -
        calibrationPrincipalError F₀ T (lateShear c) completedSectors whiteBasis R z| ≤
        R ^ m * calibrationLateDefect F₀ T (lateShear c) completedSectors whiteBasis R z := by
  obtain ⟨U, hU, hInv⟩ := registeredInversePrice_both B n K 6 hSix
  obtain ⟨κ, _, hAll⟩ := RegisteredPair.selectedReceiverControlledGraphs B reg h K hK n hU hInv
    (fun l => registeredInversePrice_both B n K (2*l+1) (hPower l))
  have hA : Assigned x₀ F₀ := h.1.2.2
  have hAssigned := registeredSpectralProduct_control hA
  have hPrincipal := registeredPrincipal_graphControl F₀ h.2.1
  obtain ⟨ez, Cz, hz, hm⟩ := hAll _ hAssigned
  obtain ⟨ey, Cy, hy, hm'⟩ := hAll _ hPrincipal
  obtain ⟨ev, Cv, hv, hf⟩ := RegisteredPair.selectedReceiverFreshControlledGraph B _ hAssigned K hK
  obtain ⟨eu, Cu, hu, hf'⟩ := RegisteredPair.selectedReceiverFreshControlledGraph B _ hPrincipal K hK
  have hl : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨(ez+ey)+(ev+eu)+2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop c.length⁻¹,
    eventually_ge_atTop (c.length * ((Cz+Cy)+(Cv+Cu)))] with R hR hL hCost i a ha
  have hLen : 1 ≤ length c R := by
    change 1 ≤ R * c.length
    exact (div_le_iff₀ hl).mp (by simpa only [one_div] using hL)
  let T := T₀ i a n
  let shift := s₀ i a n R
  let ρ := installCarrierDensity (x₀).F (carrier T.diff) (κ i a) (length c R)
  obtain ⟨hSame, hMove⟩ := hm i a ha hR hLen
  obtain ⟨z, _, hzG, _, hzN⟩ := hMove 0
  obtain ⟨y, _, hyG, _, hyN⟩ := (hm' i a ha hR hLen).2 0
  obtain ⟨v, hvG, hvN⟩ := hf i a ha hR hLen
  obtain ⟨u, huG, huN⟩ := hf' i a ha hR hLen
  have hCharge := calibrationLateCharge_le F₀ T (lateShear c) completedSectors whiteBasis hA
    (zero_lt_one.trans_le hR) shift ρ hSame z y v u hzG hyG hvG huG
  have hDef : 0 ≤ calibrationLateDefect F₀ T (lateShear c) completedSectors whiteBasis R shift :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact hCharge.trans (charge_poly_absorb c hR hCost hDef
    (charge_poly_add hR (add_nonneg hz hy) (add_nonneg hv hu)
      (charge_poly_add hR hz hy ((le_add_of_nonneg_right (norm_nonneg _)).trans hzN)
        ((le_add_of_nonneg_right (norm_nonneg _)).trans hyN))
      (charge_poly_add hR hv hu hvN huN)))

/-- For the four late actions a rapid *input* estimate suffices. The
signed comparison for the other three maps stays on the same Gaussian
and vacuum at each fixed stage. -/
theorem RegisteredPair.selectedReceiverFittedError_of_principal
    (hInverse : ∀ n i (K : Set ℝ), IsCompact K → registeredInversePrice B n i K 6 ∧
      ∀ l, registeredInversePrice B n i K (2*l+1))
    (hLate : ∀ n i (K : Set ℝ), IsCompact K → ∀ m : ℕ, ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K, R ^ m *
        calibrationLateDefect F₀ (T₀ i a n) (lateShear c) completedSectors whiteBasis R
          (s₀ i a n R) ≤ ε)
    (hPrincipal : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K,
        |calibrationPrincipalError F₀ (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R)| ≤ ε) :
    ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      |calibrationComovingFittedError (T₀ i a n) (lateShear c) completedSectors whiteBasis
        R (s₀ i a n R)| ≤ ε := by
  intro n i K hK ε hε
  obtain ⟨m, hPrice⟩ := RegisteredPair.selectedReceiverLatePrice B reg h
    (fun _ => K) (fun _ => hK) n (fun j => (hInverse n j K hK).1)
    (fun l j => (hInverse n j K hK).2 l)
  filter_upwards [hPrice, hLate n i K hK m (ε / 2) (half_pos hε),
    hPrincipal n i K hK (ε / 2) (half_pos hε)] with R hC hD hP a ha
  have hSub := (hC i a ha).trans (hD a ha)
  have hTotal := (abs_add_le _ _).trans ((add_le_add hSub (hP a ha)).trans_eq (add_halves ε))
  rwa [sub_add_cancel] at hTotal

end QG.Scalar.Integration
