import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTransfer
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShell

/-! Joint transfer on the scaled free-energy and ordinary number cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open private orderedCount_wave orderedCount_wave_other orderedCount_wave_same from
  QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false

variable {H : Hilbert}

private theorem joint_cap_wave (S : Sectors H) (c : Constants) (L t : ℝ)
    (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((S.jointEnergy (L * c.hbar) 1).P (Iic t) v) k =
      if L * (freeTotal c.hbar k).1 + (n : ℝ) ≤ t then S.wave n v k else 0 := by
  have hScale (k : Shell n) :
      (freeTotal (L*c.hbar) k).1 = L * (freeTotal c.hbar k).1 := by
    simp only [freeTotal_time, Finset.mul_sum, mul_assoc]
  simpa only [Sectors.jointEnergy, shellEnergy_value, mul_one, hScale, mem_Iic] using
    (shellEnergy (L*c.hbar) 1).spectral_event S (Iic t) measurableSet_Iic n v

private theorem energy_cap_wave (S : Sectors H) (c : Constants) (D : ℝ)
    (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((S.fock c.hbar).energy.P (Iic D) v) k =
      if (freeTotal c.hbar k).1 ≤ D then S.wave n v k else 0 := by
  let F := S.fock c.hbar
  change ∀ᵐ k ∂volume, F.wave n (F.energy.P (Iic D) v) k =
    (if (freeTotal c.hbar k).1 ≤ D then F.wave n v k else 0)
  rw [F.totalEnergy (Iic D) measurableSet_Iic]
  simpa only [mem_preimage, mem_Iic] using
    F.particles (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n v

private theorem joint_cap_of_marginals (S : Sectors H) (c : Constants) {L D b : ℝ}
    (hL : 0 ≤ L) {v : H.E}
    (hE : (S.fock c.hbar).energy.P (Iic D) v = v)
    (hN : (S.fock c.hbar).number.P (Iic b) v = v) :
    (S.jointEnergy (L*c.hbar) 1).P (Iic (L*D+b)) v = v := by
  apply S.ext
  intro n
  have he := energy_cap_wave S c D n v
  have hn := (S.fock c.hbar).count (Iic b) measurableSet_Iic n v
  rw [hE] at he
  rw [hN] at hn
  filter_upwards [joint_cap_wave S c L (L*D+b) n v, he, hn] with k hj he hn
  rw [hj]
  by_cases hE' : (freeTotal c.hbar k).1 ≤ D
  · by_cases hN' : (n : ℝ) ≤ b
    · exact ite_eq_left (add_le_add (mul_le_mul_of_nonneg_left hE' hL) hN')
    · change S.wave n v k = (if (n : ℝ) ≤ b then S.wave n v k else 0) at hn
      rw [ite_eq_right hN'] at hn
      rw [hn, ite_self]
  · rw [ite_eq_right hE'] at he
    rw [he, ite_self]

private theorem joint_slice_energy_cap (S : Sectors H) (c : Constants) {L t : ℝ}
    (hL : 0 < L) {v : H.E} (hv : (S.jointEnergy (L*c.hbar) 1).P (Iic t) v = v)
    (n : ℕ) :
    (S.fock c.hbar).energy.P (Iic ((t - (n : ℝ))/L)) (orderedCount S n v) =
      orderedCount S n v := by
  apply S.ext
  intro j
  have hj := joint_cap_wave S c L t j v
  rw [hv] at hj
  filter_upwards [energy_cap_wave S c ((t - (n : ℝ))/L) j (orderedCount S n v),
    orderedCount_wave S n j v, hj] with k he hn hj
  rw [he, hn]
  by_cases hCount : j = n
  · subst j
    rw [ite_eq_left rfl]
    by_cases hEnergy : (freeTotal c.hbar k).1 ≤ (t - (n : ℝ))/L
    · rw [ite_eq_left hEnergy]
    · have hOutside : ¬ L * (freeTotal c.hbar k).1 + (n : ℝ) ≤ t := by
        intro hInside
        exact hEnergy ((le_div_iff₀ hL).mpr (by linarith))
      rw [ite_eq_right hEnergy, hj, ite_eq_right hOutside]
  · rw [ite_eq_right hCount, ite_self]

private theorem joint_slice_zero (S : Sectors H) (c : Constants) {L t : ℝ}
    (hL : 0 ≤ L) {v : H.E} (hv : (S.jointEnergy (L*c.hbar) 1).P (Iic t) v = v)
    {n : ℕ} (hn : t < (n : ℝ)) : orderedCount S n v = 0 := by
  apply S.ext
  intro j
  by_cases hj : j = n
  · subst j
    have hWave := joint_cap_wave S c L t n v
    rw [hv] at hWave
    apply (orderedCount_wave_same S n v).trans
    refine EventuallyEq.trans ?_ (wave_zero S n).symm
    change ∀ᵐ k ∂volume, S.wave n v k = (0 : Spins n → ℂ)
    filter_upwards [hWave] with k hk
    have hE : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i))
    have hOutside : ¬ L * (freeTotal c.hbar k).1 + (n : ℝ) ≤ t :=
      not_le_of_gt (hn.trans_le (le_add_of_nonneg_left (mul_nonneg hL hE)))
    exact hk.trans (ite_eq_right hOutside)
  · exact (orderedCount_wave_other S hj v).trans (wave_zero S j).symm

/-- Free energy transfer by `w` and ordinary number transfer by two give
joint transfer by `L*w+2` at energy scale `L`. -/
theorem newton_cubic_joint_transfer (S : Sectors H) (c : Constants) {L w : ℝ}
    (hL : 0 < L) (_hw : 0 ≤ w)
    (Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hEnergy : ∀ D (v : (idealColourEnergyPower S c).domain),
      (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).energy.P (Iic (D+w)) (Q v) = Q v)
    (hNumber : ∀ (D : ℝ) (m : ℕ) (v : (idealColourEnergyPower S c).domain),
      (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).number.P (Iic ((m+2 : ℕ) : ℝ)) (Q v) = Q v)
    {t : ℝ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.jointEnergy (L*c.hbar) 1).P (Iic t) (v : H.E) = (v : H.E)) :
    (S.jointEnergy (L*c.hbar) 1).P (Iic (t+L*w+2)) (Q v) = Q v := by
  classical
  let F := S.fock c.hbar
  let I : Finset ℕ := (Finset.range (⌊t⌋₊ + 1)).filter fun (n : ℕ) => (n : ℝ) ≤ t
  have hvGraph : Graph (F.energy.power 253) (v : H.E) (idealColourEnergyPower S c v) :=
    ⟨v.property, rfl⟩
  let V (n : ℕ) : (idealColourEnergyPower S c).domain :=
    ⟨orderedCount S n (v : H.E), (QG.Scalar.Integration.fockNumber_project_energyPowerGraph F
      (measurableSet_singleton (n : ℝ)) hvGraph).1⟩
  have hSum : (∑ n ∈ I, V n) = v := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change (∑ n ∈ I, orderedCount S n (v : H.E)) = (v : H.E)
    apply (hasSum_sum_of_ne_finset_zero (s := I) (f := fun n => orderedCount S n (v : H.E)) ?_).unique
      (wickVertexDyadic_numberSector_sum S (v : H.E))
    intro n hn
    apply joint_slice_zero S c hL.le hv
    apply lt_of_not_ge
    intro hLe
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (Nat.le_floor hLe), hLe⟩)
  have hEach (n : ℕ) :
      (S.jointEnergy (L*c.hbar) 1).P (Iic (t+L*w+2)) (Q (V n)) = Q (V n) := by
    have hE := joint_slice_energy_cap S c hL hv n
    have hN : F.number.P (Iic (n : ℝ)) (V n : H.E) = (V n : H.E) := by
      change (F.number.P (Iic (n : ℝ)) * F.number.P {(n : ℝ)}) (v : H.E) =
        F.number.P {(n : ℝ)} (v : H.E)
      have hSubset : ({(n : ℝ)} : Set ℝ) ⊆ Iic (n : ℝ) :=
        singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)
      rw [← F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _),
        inter_eq_right.mpr hSubset]
    have hOut := joint_cap_of_marginals S c hL.le
      (hEnergy ((t - (n : ℝ))/L) (V n) hE)
      (hNumber ((t - (n : ℝ))/L) n (V n) hE hN)
    have hCancel : L * ((t - (n : ℝ))/L) = t - (n : ℝ) := by field_simp
    have hWidth : L * ((t - (n : ℝ))/L+w) + ((n+2 : ℕ) : ℝ) = t+L*w+2 := by
      rw [mul_add, hCancel, Nat.cast_add, Nat.cast_ofNat]
      ring
    rwa [hWidth] at hOut
  rw [← hSum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => hEach n

/-- The joint cap for a Theorem 4 pulse band with the two-step occupation transfer. -/
theorem newton_cubic_band_joint (S : Sectors H) (c : Constants) {L r d C : ℝ} (hL : 0 < L)
    {Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E}
    (hBand : PulseQuadraticBand S c Q r d C)
    (hNumber : ∀ (D : ℝ) (m : ℕ) (v : (idealColourEnergyPower S c).domain),
      (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).number.P (Iic ((m+2 : ℕ) : ℝ)) (Q v) = Q v)
    {t : ℝ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.jointEnergy (L*c.hbar) 1).P (Iic t) (v : H.E) = (v : H.E)) :
    (S.jointEnergy (L*c.hbar) 1).P (Iic (t + L*((d-1)/r) + 2)) (Q v) = Q v :=
  newton_cubic_joint_transfer S c hL (div_nonneg (sub_nonneg.mpr hBand.width) hBand.radius.le)
    Q hBand.transfer hNumber v hv

/-- The local Theorem 4 reference quadratic transfers both the scaled energy and the
ordinary number on the same joint band. -/
theorem newton_cubic_reference_joint {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k i : ℕ, let D := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow C R ρ w S D i
        (idealColourCutReferenceCap w D i) (idealColourCutReferenceProfile w D i) (V k i))
    (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ i (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutShell w S i (V k i) (v : H.E)) atTop (𝓝 (T i v)))
    (i : ℕ) {A : Op H} (hGraph : IdealColourGraphBound S c (T i))
    (hSymbol : IdealColourCoherentSymbol S (T i) A)
    {X : Amp} (hX : Amplitude X) {L t : ℝ} (hL : 0 < L) (v : (idealColourEnergyPower S c).domain)
    (hv : (S.jointEnergy (L*c.hbar) 1).P (Iic t) (v : H.E) = (v : H.E)) :
    let hLocal := idealColourLocalCenter_amplitude w i hX
    let Q := idealColourQuadratic S c (T i) hLocal.1 hLocal.2
    let r := idealColourCutRadius w i
    (S.jointEnergy (L*c.hbar) 1).P (Iic (t + L*(2*w.C₁/r + c.hbar*(6/r)) + 2)) (Q v) =
      Q v := by
  intro hLocal Q r
  obtain ⟨hSym, hEnergy⟩ := pulse_contact_transfer C R hρ hρ₀ hρ₁ w S V hV i (T i) (hT i)
  have hw₀ : 0 ≤ w.C₁ := by linarith [w.energy, c.quantum]
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hw : 0 ≤ 2*w.C₁/r + c.hbar*(6/r) := by positivity [c.quantum]
  refine newton_cubic_joint_transfer S c hL hw Q ?_ ?_ v hv
  · intro D u hu
    rw [show D + (2*w.C₁/r + c.hbar*(6/r)) = D + 2*w.C₁/r + c.hbar*(6/r) by ring]
    exact idealColourQuadratic_localCenter_energy_transfer S w i hGraph hSymbol hSym hEnergy hX u hu
  · intro D m u hu hNum
    exact newton_cubic_reference_quadratic_count C R hρ hρ₀ hρ₁ w S V hV T hT i
      hGraph hSymbol hX u hu hNum

end QG.Scalar.Fields
