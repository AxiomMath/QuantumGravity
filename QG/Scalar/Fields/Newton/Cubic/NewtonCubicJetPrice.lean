import QG.Scalar.Fields.Newton.Cubic.NewtonCubicInsertion

/-! Uniform graph prices of the two nonconstant coefficients of the
single Newton profile jet. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private profile_additive_count profile_linear_count count_cut_mono from
  QG.Scalar.Fields.Newton.Profiles.NewtonProfileCount

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Both nonconstant coefficients cost at most a constant times the square
of the stage parameter, on the original joint graph. -/
theorem newton_cubic_jet_price (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (n : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {L B t : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      normAmp (weightAmp (labelWeight (n+8)) f) ≤ R →
      ∀ (V : NewtonProfileInsertion completedSectors c L B t f),
        let S := completedSectors
        let J := S.jointEnergy c.hbar 1
        let U := newtonJointToFree S c
        ∀ (A R₁ : Module.End ℂ (movingEnergyCore J)),
          (∀ v, U (A v) = V.additive (U v)) → (∀ v, U (R₁ v) = V.linear (U v)) →
          ∀ j ≥ (2:ℝ), ∀ y : ℝ, let ψ := newtonColourAffineFactor δ j
          ∀ m ≤ n, movingCoreBound (newtonProfileLinearCoefficient ψ y R₁) m (m+47) (K*j^2) ∧
            movingCoreBound (newtonProfileQuadraticCoefficient ψ y A R₁) m (m+47) (K*j^2) := by
  obtain ⟨C, hC, columns⟩ := newton_charge_columns completedSectors c (n+5)
  obtain ⟨D, hD, derivatives⟩ := newtonColourFactor_jet_bound hδ (a := 1) one_pos 2
  choose price hPrice lift using fun p => newton_cubic_lift p 2
  let orders := Finset.range (n+5+1)
  have hOrders (p : ℕ) (hp : p ≤ n+5) : p ∈ orders :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hp)
  let maxPrice := orders.sup' ⟨0, hOrders 0 (Nat.zero_le _)⟩ price
  have hMax (p : ℕ) (hp : p ≤ n+5) : price p ≤ maxPrice :=
    Finset.le_sup' price (hOrders p hp)
  have hMax₀ : 0 ≤ maxPrice := (hPrice 0).trans (hMax 0 (Nat.zero_le _))
  let freePrice := C*(1+R)
  have hC₀ := zero_le_one.trans hC
  have hFree : 0 ≤ freePrice := by dsimp only [freePrice]; positivity
  let jointPrice := maxPrice * freePrice
  have hJointPrice : 0 ≤ jointPrice := mul_nonneg hMax₀ hFree
  let K := D*(jointPrice + jointPrice*jointPrice)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro L B t hL f hf hw hNorm V S J U A R₁ hA hR₁ j hj y ψ m hm
  let E := (S.fock c.hbar).energy
  let N := (S.fock c.hbar).number
  obtain ⟨A₀, X, R₀, hX, hA₀, hR₀, hColumns⟩ := columns hL B t hf hw
  have hSameA : A₀ = V.additive := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (graphUnique (hA₀ v) (V.additive_graph v))
  have hSameR : R₀ = V.linear := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    apply smul_right_injective completedHilbert.E Complex.I_ne_zero
    exact ((hX.2 _ _).mpr (hR₀ v)).unique ((V.stone.2 _ _).mpr (V.linear_graph v))
  have free (p : ℕ) (hp : p ≤ n+5) :
      movingCoreBound V.additive p (p+2) freePrice ∧
        movingCoreBound V.linear p (p+2) freePrice := by
    rw [← hSameA, ← hSameR]
    have hPrice₀ : C ≤ freePrice :=
      le_mul_of_one_le_right hC₀ (by linarith)
    have hPrice₁ : C * normAmp (weightAmp (labelWeight (n+5+3)) f) ≤ freePrice :=
      mul_le_mul_of_nonneg_left (hNorm.trans (le_add_of_nonneg_left zero_le_one)) hC₀
    exact ⟨movingCoreBound_mono hPrice₀ (hColumns p hp).1,
      movingCoreBound_mono hPrice₁ (hColumns p hp).2⟩
  have hAdd (a : ℝ) (_ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) (V.additive u).val = (V.additive u).val :=
    count_cut_mono N (by linarith) (profile_additive_count V a u hu)
  have hLin (a : ℝ) (_ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) (V.linear u).val = (V.linear u).val :=
    count_cut_mono N (by linarith) (profile_linear_count V hf hw a u hu)
  have bound (T : Module.End ℂ (movingEnergyCore E)) (W : Module.End ℂ (movingEnergyCore J))
      (hW : ∀ v, U (W v) = T (U v))
      (hN : ∀ a ≥ (0:ℝ), ∀ u : movingEnergyCore E, N.P (Iic a) u.val = u.val →
        N.P (Iic (a+11)) (T u).val = (T u).val)
      (hFreeT : ∀ p ≤ n+5, movingCoreBound T p (p+2) freePrice)
      (p : ℕ) (hp : p ≤ n+5) : movingCoreBound W p (p+5) jointPrice := by
    intro v
    have hv : Graph (J.power (↑(p+2+3) : ℝ)) (U v).val (movingCorePower J (p+5) v) :=
      movingCorePower_graph J (p+5) v
    obtain ⟨z, hz, hzN⟩ := lift p c T hFree (hFreeT 0 (Nat.zero_le _)) (hFreeT p hp) hN (U v) hv
    have he : (W v).val = (T (U v)).val := congrArg Subtype.val (hW v)
    rw [← he] at hz
    rw [graphUnique (movingCorePower_graph J p (W v)) hz]
    exact hzN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hMax p hp) hFree) (norm_nonneg _))
  have hAa := bound V.additive A hA hAdd (fun p hp => (free p hp).1) m (by omega)
  have hRa (p : ℕ) (hp : p ≤ n+5) := bound V.linear R₁ hR₁ hLin (fun p hp => (free p hp).2) p hp
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  have hR2 : movingCoreBound (R₁*R₁) m (m+10) (jointPrice*jointPrice) :=
    movingCoreBound_mul hJointPrice (hRa m (by omega)) (hRa (m+5) (by omega))
  have hD₁ : ‖((deriv ψ y : ℝ) : ℂ)‖ ≤ D*j^2 := by
    simpa only [ψ, Complex.norm_real, iteratedDeriv_one] using (derivatives j hj 1 (by norm_num) y).2
  have hD₂ : ‖((iteratedDeriv 2 ψ y / 2 : ℝ) : ℂ)‖ ≤ D*j^2 := by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans (derivatives j hj 2 le_rfl y).2
  have hTotal : 0 ≤ K*j^2 := mul_nonneg hK (sq_nonneg _)
  constructor
  · apply movingCoreBound_mono_input hJ (by omega : m+5 ≤ m+47) hTotal
    apply movingCoreBound_mono _ (movingCoreBound_smul ((deriv ψ y : ℝ) : ℂ) (hRa m (by omega)))
    calc
      _ ≤ (D*j^2)*jointPrice := mul_le_mul_of_nonneg_right hD₁ hJointPrice
      _ ≤ (D*j^2)*(jointPrice+jointPrice*jointPrice) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hJointPrice hJointPrice))
          (mul_nonneg hD (sq_nonneg _))
      _ = _ := by dsimp only [K]; ring
  · apply movingCoreBound_mono_input hJ (by omega : m+10 ≤ m+47) hTotal
    have hAa' := movingCoreBound_mono_input hJ (by omega : m+5 ≤ m+10) hJointPrice hAa
    apply movingCoreBound_mono _ (movingCoreBound_add
      (movingCoreBound_smul ((deriv ψ y : ℝ) : ℂ) hAa')
      (movingCoreBound_smul ((iteratedDeriv 2 ψ y / 2 : ℝ) : ℂ) hR2))
    calc
      _ ≤ (D*j^2)*jointPrice + (D*j^2)*(jointPrice*jointPrice) :=
        add_le_add (mul_le_mul_of_nonneg_right hD₁ hJointPrice)
          (mul_le_mul_of_nonneg_right hD₂ (mul_nonneg hJointPrice hJointPrice))
      _ = _ := by dsimp only [K]; ring

end QG.Scalar.Fields
