import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellForm
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

/-! The measured strong guard and the exterior localization of the
two-copy soft contribution on the original upper dyads. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition QG.Spectral
open scoped Polynomial InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.CellFrame Canonical.CellRegion Canonical.RadialDelay
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private weightedEnergy_measurable from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private trialSoftSymbol trialSoftSymbol_borel trialSoftSymbol_bound
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private trialSoftEnergyProjection_selfAdjoint trialSoft_active_sandwich
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell

private def trialOrderedGuardWeight (c : Constants) (a r : ℝ) (ζ : ℝ → ℝ)
    {n : ℕ} (k : Shell n) : ℝ :=
  Real.smoothTransition ((64 - weightedEnergy c r (fun z => (1+z^2)^2 * ζ z ^ 2) k / a)/39)

private theorem trialOrderedGuardWeight_measurable (c : Constants) (a r : ℝ)
    {ζ : ℝ → ℝ} (hζ : Measurable ζ) (n : ℕ) :
    Measurable (trialOrderedGuardWeight c a r ζ : Shell n → ℝ) := by
  unfold trialOrderedGuardWeight
  have hw : Measurable (fun z : ℝ => (1+z^2)^2 * ζ z ^ 2) := by fun_prop
  exact Real.smoothTransition.continuous.measurable.comp
    (((weightedEnergy_measurable c r hw n).div_const _).const_sub _ |>.div_const _)

private def trialOrderedGuardObservable (c : Constants) (a r : ℝ) {ζ : ℝ → ℝ}
    (hζ : Measurable ζ) : ShellObservable ℝ where
  value := fun _ => trialOrderedGuardWeight c a r ζ
  measurable := trialOrderedGuardWeight_measurable c a r hζ
  perm := fun _ σ k => by
    unfold trialOrderedGuardWeight weightedEnergy
    have h := Fintype.sum_equiv σ
      (fun i => legEnergy c (k (σ i)) * (1+(omega c r (k (σ i)))^2)^2 * ζ (omega c r (k (σ i)))^2)
      (fun i => legEnergy c (k i) * (1+(omega c r (k i))^2)^2 * ζ (omega c r (k i))^2)
      (fun _ => rfl)
    simp only [Function.comp_apply, ← mul_assoc, h]

variable {c : Constants} (x : Realized c) (a r : ℝ)
  {ζ : ℝ → ℝ} (hζ : Measurable ζ)

/-- The original strong guard tests all momenta in the occupation
against the enlarged support. Its flat core ends at 25 and its support
ends at 64 in the normalized strong energy. -/
def trialOrderedStrongGuard : Op x.H :=
  ((trialOrderedGuardObservable c a r hζ).spectral (realizedSectors x)).bounded
    (trialSoftSymbol 1)

theorem trialOrderedStrongGuard_wave (n : ℕ) (v : x.H.E) :
    x.F.wave n (trialOrderedStrongGuard x a r hζ v) =ᵐ[volume] fun k =>
      (trialOrderedGuardWeight c a r ζ k : ℂ) • x.F.wave n v k := by
  filter_upwards [(trialOrderedGuardObservable c a r hζ).spectral_bounded (realizedSectors x)
    (trialSoftSymbol_borel zero_le_one) n v] with k hk
  change x.F.wave n (trialOrderedStrongGuard x a r hζ v) k = _ at hk
  rw [hk]
  have hlo := Real.smoothTransition.nonneg
    ((64 - weightedEnergy c r (fun z => (1+z^2)^2 * ζ z ^ 2) k / a)/39)
  have hhi := Real.smoothTransition.le_one
    ((64 - weightedEnergy c r (fun z => (1+z^2)^2 * ζ z ^ 2) k / a)/39)
  have hlow : - (1 : ℝ) ≤ trialOrderedGuardWeight c a r ζ k :=
    (by norm_num : -(1 : ℝ) ≤ 0).trans hlo
  change trialSoftSymbol 1 (trialOrderedGuardWeight c a r ζ k) • _ = _
  have hhigh : trialOrderedGuardWeight c a r ζ k ≤ 1 := hhi
  rw [trialSoftSymbol, min_eq_left hhigh, max_eq_right hlow]
  rfl

theorem trialOrderedStrongGuard_bound : ‖trialOrderedStrongGuard x a r hζ‖ ≤ 1 :=
  boundedNorm _ (trialSoftSymbol_borel zero_le_one) zero_le_one (trialSoftSymbol_bound zero_le_one)

theorem trialOrderedStrongGuard_selfAdjoint : IsSelfAdjoint (trialOrderedStrongGuard x a r hζ) := by
  change (trialOrderedStrongGuard x a r hζ).adjoint = _
  rw [trialOrderedStrongGuard, boundedAdj _ (trialSoftSymbol_borel zero_le_one)]
  congr 1
  funext t
  exact Complex.conj_ofReal _

theorem trialOrderedStrongGuard_free (t : ℝ) :
    Commute (trialOrderedStrongGuard x a r hζ) (x.F.free t : Op x.H) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  let G := trialOrderedStrongGuard x a r hζ
  filter_upwards [trialOrderedStrongGuard_wave x a r hζ n (x.F.free t v),
    trialOrderedStrongGuard_wave x a r hζ n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (G v)] with k h₁ h₂ h₃ h₄
  change x.F.wave n (G (x.F.free t v)) k = x.F.wave n (x.F.free t (G v)) k
  rw [h₁]
  change _ • x.F.wave n (x.F.energy.bounded (forward c.hbar t) v) k =
    x.F.wave n (x.F.energy.bounded (forward c.hbar t) (G v)) k
  rw [h₄, h₃, h₂, smul_comm]

theorem trialOrderedStrongGuard_charge (V : Set Four) (hV : MeasurableSet V) :
    Commute (trialOrderedStrongGuard x a r hζ) (x.F.charge.P V) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  let L := trialOrderedStrongGuard x a r hζ
  let P := x.F.charge.P V
  filter_upwards [trialOrderedStrongGuard_wave x a r hζ n (P v),
    trialOrderedStrongGuard_wave x a r hζ n v,
    x.F.particles V hV n (L v), x.F.particles V hV n v] with k h₁ h₂ h₃ h₄
  change x.F.wave n (L (P v)) k = x.F.wave n (P (L v)) k
  rw [h₁, h₃, h₄, h₂]
  split_ifs <;> simp

section Shell

variable {M : UpperMesh} (d : Design c M) {a : ℝ} {m : ℕ}
    (A : Canonical.CellRegion.Data x d.windows a m) (i : ℕ)

private def trialOrderedExterior : Op x.H :=
  trialSoftMultiplier x d A.profiles a A.carrierStart i * trialOrderedStrongGuard x a (scale i) hζ

private theorem trialOrderedExterior_commute :
    Commute (trialSoftMultiplier x d A.profiles a A.carrierStart i)
      (trialOrderedStrongGuard x a (scale i) hζ) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
  let G := trialOrderedStrongGuard x a (scale i) hζ
  filter_upwards [trialOrderedStrongGuard_wave x a (scale i) hζ n (L v),
    trialOrderedStrongGuard_wave x a (scale i) hζ n v,
    trialSoftMultiplier_wave x d A.profiles A.a_pos A.carrierStart i n (G v),
    trialSoftMultiplier_wave x d A.profiles A.a_pos A.carrierStart i n v] with k h₁ h₂ h₃ h₄
  change x.F.wave n (L (G v)) k = x.F.wave n (G (L v)) k
  rw [h₃, h₁, h₂, h₄, smul_comm]

private theorem trialOrderedExterior_selfAdjoint :
    IsSelfAdjoint (trialOrderedExterior x hζ d A i) := by
  let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
  let G := trialOrderedStrongGuard x a (scale i) hζ
  have hL := trialSoftMultiplier_selfAdjoint x d A.profiles A.a_pos A.carrierStart i
  have hG := trialOrderedStrongGuard_selfAdjoint x a (scale i) hζ
  show star (L * G) = L * G
  rw [star_mul, hL.star_eq, hG.star_eq, (trialOrderedExterior_commute x hζ d A i).eq]

/-- The exterior strong guard and both factors of the original dyadic
profile enclose the signed middle on the same physical Fock space. -/
def trialOrderedGramShell (T : Op x.H) : Op x.H :=
  let L := trialOrderedExterior x hζ d A i
  scale i • (L * T * L)

set_option maxHeartbeats 1200000 in
theorem trialOrderedGramShell_spec {T : Op x.H} (hT : IsSelfAdjoint T)
    (hdecay : decaysOnFree x T) (hi : m ≤ i) {ε : ℝ} (hε : 0 ≤ ε)
    (hprice : ‖T‖ ≤ ε*a^3) :
    let C := trialOrderedGramShell x hζ d A i T
    let P := trialSoftEnergyProjection x a i
    IsSelfAdjoint C ∧ P*C = C ∧ C*P = C ∧ A.active*C = C ∧ C*A.active = C ∧
      ‖C‖ ≤ 4*ε*a*scale i ∧ decaysOnFree x C := by
  let L := trialOrderedExterior x hζ d A i
  let P := trialSoftEnergyProjection x a i
  have hL := trialOrderedExterior_selfAdjoint x hζ d A i
  have hE : P*L = L := by
    unfold L trialOrderedExterior
    rw [← mul_assoc, trialSoftMultiplier_energy_support x d A.profiles A.a_pos A.carrierStart i]
  have hA : A.active*L = L := by
    unfold L trialOrderedExterior
    rw [← mul_assoc, trialSoftMultiplier_active_support x d A hi]
  have hEr := trialSoft_active_sandwich (trialSoftEnergyProjection_selfAdjoint x a i) hL hE
  have hAr := trialSoft_active_sandwich A.projection.1 hL hA
  have hi₀ : 0 ≤ scale i := by unfold scale; positivity
  have hnorm : ‖L‖ ≤ 2/a := by
    refine (norm_mul_le _ _).trans ?_
    simpa only [mul_one] using mul_le_mul
      (trialSoftMultiplier_bound x d A.profiles A.a_pos A.carrierStart i)
      (trialOrderedStrongGuard_bound x a (scale i) hζ) (norm_nonneg _)
      (div_nonneg (by norm_num) A.a_pos.le)
  have hfree (t : ℝ) : Commute L (x.F.free t : Op x.H) :=
    (trialSoftMultiplier_free x d A.profiles A.a_pos A.carrierStart i t).mul_left
      (trialOrderedStrongGuard_free x a (scale i) hζ t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show star (scale i • (L*T*L)) = _
    rw [star_smul, star_trivial, star_mul, star_mul, hL.star_eq, hT.star_eq, ← mul_assoc]
    rfl
  · change P * (scale i • (L*T*L)) = _
    rw [mul_smul_comm, ← mul_assoc P (L*T) L, ← mul_assoc P L T, hE]
    rfl
  · change (scale i • (L*T*L)) * P = _
    rw [smul_mul_assoc, mul_assoc (L*T), hEr]
    rfl
  · change A.active * (scale i • (L*T*L)) = _
    rw [mul_smul_comm, ← mul_assoc A.active (L*T) L, ← mul_assoc A.active L T, hA]
    rfl
  · change (scale i • (L*T*L)) * A.active = _
    rw [smul_mul_assoc, mul_assoc (L*T), hAr]
    rfl
  · change ‖scale i • (L*T*L)‖ ≤ _
    have ha := A.a_pos
    rw [norm_smul, Real.norm_of_nonneg hi₀]
    calc
      _ ≤ scale i * ((‖L‖*‖T‖)*‖L‖) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) hi₀
      _ ≤ scale i * ((2/a * (ε*a^3))*(2/a)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hnorm hprice (norm_nonneg _) (by positivity))
            hnorm (norm_nonneg _) (by positivity)) hi₀
      _ = _ := by field_simp; ring
  · intro out v
    have h := ((scale i • L : Op x.H).continuous.tendsto 0).comp (hdecay out (L v))
    rw [map_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    have ht := DFunLike.congr_fun (hfree t).eq v
    change L (x.F.free t v) = x.F.free t (L v) at ht
    change scale i • L (T (x.F.free t (L v))) = scale i • L (T (L (x.F.free t v)))
    rw [ht]

theorem trialOrderedGramShell_transfer {T : Op x.H} {Δ : ℝ}
    (hT : TrialTransferUp x.F.energy T Δ) :
    TrialTransferUp x.F.energy (trialOrderedGramShell x hζ d A i T) Δ := by
  have hL : TrialTransferUp x.F.energy (trialOrderedExterior x hζ d A i) 0 := by
    apply TrialTransferUp.of_commutes
    intro u
    rw [x.F.totalEnergy _ measurableSet_Iic]
    apply Commute.mul_left
    · apply ContinuousLinearMap.ext
      intro v
      apply wave_extensionality x.F
      intro n
      let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
      let V : Set Four := Prod.fst ⁻¹' Iic u
      let P := x.F.charge.P V
      have hV : MeasurableSet V := measurable_fst measurableSet_Iic
      filter_upwards [trialSoftMultiplier_wave x d A.profiles A.a_pos A.carrierStart i n (P v),
        trialSoftMultiplier_wave x d A.profiles A.a_pos A.carrierStart i n v,
        x.F.particles V hV n (L v), x.F.particles V hV n v] with k h₁ h₂ h₃ h₄
      change x.F.wave n (L (P v)) k = x.F.wave n (P (L v)) k
      rw [h₁, h₃, h₄, h₂]
      split_ifs <;> simp
    · exact trialOrderedStrongGuard_charge x a (scale i) hζ _ (measurable_fst measurableSet_Iic)
  simpa only [trialOrderedGramShell, zero_add, add_zero] using ((hL.mul hT).mul hL).smulReal (scale i)


/-- Assemble the guarded ordered soft dyads into the graph on the
original free-energy domain, with the same price for operator and
diagonal form bounds. The input bounds are evaluated at every active
dyad on the single selected geometry. -/
theorem trialOrderedGramShell_family (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))
    (T : ℕ → Op x.H) (hT : ∀ i ≥ m, IsSelfAdjoint (T i))
    (hdecay : ∀ i ≥ m, decaysOnFree x (T i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hprice : ∀ i ≥ m, ‖T i‖ ≤ ε*a^3) :
    let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i (T i) else 0
    TrialShellBounds x.F.energy C (c.mass*a) (24*ε/c.mass) ∧
      ∀ i, A.active*C i = C i ∧ C i*A.active = C i ∧ decaysOnFree x (C i) := by
  let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i (T i) else 0
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hδ : 0 ≤ 24*ε/c.mass := by positivity
  have hit (i : ℕ) (hi : m ≤ i) :=
    trialOrderedGramShell_spec x (hζ i) d A i (hT i hi) (hdecay i hi) hi hε (hprice i hi)
  refine ⟨⟨mul_pos hm A.a_pos, hδ, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : m ≤ i
    · simpa only [C, ite_eq_left hi, trialSoftEnergyProjection] using ⟨(hit i hi).2.1, (hit i hi).2.2.1⟩
    · simp [hi]
  · intro i
    by_cases hi : m ≤ i
    · change ‖C i‖ ≤ _
      rw [show C i = _ from ite_eq_left hi]
      refine ((hit i hi).2.2.2.2.2.1).trans_eq ?_
      unfold scale
      field_simp
      ring
    · change ‖C i‖ ≤ _
      rw [show C i = 0 from ite_eq_right hi, norm_zero]
      positivity [A.a_pos]
  · intro i
    change IsSelfAdjoint (C i)
    by_cases hi : m ≤ i
    · simpa only [C, ite_eq_left hi] using (hit i hi).1
    · simpa only [C, ite_eq_right hi] using (IsSelfAdjoint.zero (Op x.H))
  · intro i
    by_cases hi : m ≤ i
    · simpa only [C, ite_eq_left hi] using
        And.intro (hit i hi).2.2.2.1 (And.intro (hit i hi).2.2.2.2.1 (hit i hi).2.2.2.2.2.2)
    · simp only [ite_eq_right hi, mul_zero, zero_mul, true_and]
      intro out v
      simpa only [zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : x.H.E)) _ _)

/-- The exact ordered soft contribution defines a self-adjoint
perturbation on the full free-energy domain, with a two-sided relative
form lower and upper bound on that domain. -/
theorem trialOrderedGramShell_graph (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))
    (T : ℕ → Op x.H) (hT : ∀ i ≥ m, IsSelfAdjoint (T i))
    (hdecay : ∀ i ≥ m, decaysOnFree x (T i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hprice : ∀ i ≥ m, ‖T i‖ ≤ ε*a^3) (hsmall : 24*ε/c.mass < 1) :
    let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i (T i) else 0
    ∃ D : TrialShellBounds x.F.energy C (c.mass*a) (24*ε/c.mass),
      IsSelfAdjoint D.operator ∧
      ∀ v : x.F.energy.operator.domain,
        ‖D.operator v - x.F.energy.operator v‖ ≤ (24*ε/c.mass)*‖x.F.energy.operator v‖ ∧
        (1-24*ε/c.mass)*(⟪(v : x.H.E), x.F.energy.operator v⟫_ℂ).re ≤
          (⟪(v : x.H.E), D.operator v⟫_ℂ).re ∧
        (⟪(v : x.H.E), D.operator v⟫_ℂ).re ≤
          (1+24*ε/c.mass)*(⟪(v : x.H.E), x.F.energy.operator v⟫_ℂ).re := by
  obtain ⟨D, _⟩ := trialOrderedGramShell_family x d A ζ hζ T hT hdecay hε hprice
  exact ⟨D, D.operator_selfAdjoint hsmall,
    fun v => ⟨D.operator_relative v, D.operator_form_bounds (fockEnergy_nonnegative x.F) v⟩⟩

end Shell

end QG.Scalar.Scattering
