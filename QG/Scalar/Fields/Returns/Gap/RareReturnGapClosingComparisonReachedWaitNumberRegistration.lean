import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumber
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! The joint graph supplies both tails of the original registration estimate. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants} {x : Realized c}

private abbrev RegistrationShell := {a : ℝ × ℝ // 0 ≤ a.1 ∧ 0 ≤ a.2}

private def registrationShell (h : ℝ) (hh : 0 ≤ h) : ShellObservable RegistrationShell where
  value n k := ⟨((freeTotal h k).1, n), by
    refine ⟨?_, Nat.cast_nonneg n⟩
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg hh (norm_nonneg _)⟩
  measurable n := ((measurable_fst.comp ((ShellObservable.charge h).measurable n)).prodMk
    measurable_const).subtype_mk
  perm n σ k := Subtype.ext (Prod.ext
    (congrArg (fun a : Four => a.1) ((ShellObservable.charge h).perm n σ k)) rfl)

/-- Both registration-tail moments are bounded by the same joint graph of
the original vector. The occupation moment is taken after the exact physical
energy projection. -/
theorem rareReturn_reached_registration_joint_moments (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R m d p : ℝ} (hL : 0 < L)
    (hd : 0 ≤ d) (hdm : d ≤ m) (hp : 0 ≤ p) (hpm : p ≤ m)
    {w z : x.H.E}
    (hz : Graph ((S.jointEnergy c.hbar 1).power m) ((x.F.scaling L).symm w) z) :
    x.F.energy.graphBound d ((x.F.scaling L).symm w) ‖z‖ ∧
      x.F.number.graphBound p (x.F.energy.P (Iic (R/L)) w) ‖z‖ := by
  have hCap := rareReturn_reached_comoving_cap S hF hL R w
  rw [hF] at hz hCap ⊢
  let F := S.fock c.hbar
  let V := F.scaling L
  let v := V.symm w
  let A := registrationShell c.hbar c.quantum.le
  let j (a : RegistrationShell) := powerSymbol m (a.1.1 + a.1.2)
  let e (a : RegistrationShell) := powerSymbol d a.1.1
  let n (a : RegistrationShell) := powerSymbol p a.1.2
  have hj : Measurable j := (powerMeas m).comp (by fun_prop)
  have he : Measurable e := (powerMeas d).comp (by fun_prop)
  have hn : Measurable n := (powerMeas p).comp (by fun_prop)
  have hY : Graph ((A.spectral S).mult j) v z := by
    apply (A.spectral_graph S hj v z).mpr
    intro k
    have hWave := ((shellEnergy c.hbar 1).spectral_graph S (powerMeas m) v z).mp hz k
    simpa only [A, j, registrationShell, shellEnergy_value, mul_one] using hWave
  have hdom (a : RegistrationShell) {s t : ℝ} (hs : 0 ≤ s)
      (ht : t ≤ a.1.1 + a.1.2) (ht₀ : 0 ≤ t) (hsm : s ≤ m) :
      ‖powerSymbol s t‖ ≤ 1 * ‖j a‖ := by
    have ha := add_nonneg a.2.1 a.2.2
    simp only [j, one_mul, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + t) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + (a.1.1 + a.1.2)) _)]
    exact (Real.rpow_le_rpow (by positivity) (by gcongr : 1 + t ≤ 1 + (a.1.1 + a.1.2)) hs).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hsm)
  obtain ⟨y, hy, hyN⟩ := graphOfDomination he hj hY zero_le_one
    (ae_of_all _ fun a => hdom a hd (le_add_of_nonneg_right a.2.2) a.2.1 hdm)
  refine ⟨⟨y, (S.energy_graph (powerMeas d) v y).mpr ((A.spectral_graph S he v y).mp hy),
    by simpa only [one_mul] using hyN⟩, ?_⟩
  let gate : Set RegistrationShell := (fun a => a.1.1) ⁻¹' Iic R
  have hgate : MeasurableSet gate := measurable_fst.comp measurable_subtype_coe measurableSet_Iic
  let f := ind gate * n
  have hf : Measurable f := (indBB hgate).1.mul hn
  obtain ⟨u, hu, huN⟩ := graphOfDomination hf hj hY zero_le_one
    (ae_of_all _ fun a => by
      by_cases ha : a ∈ gate
      · simpa only [f, Pi.mul_apply, ind, indicator_of_mem ha, Pi.one_apply, one_mul] using
          hdom a hp (le_add_of_nonneg_left a.2.1) a.2.2 hpm
      · simp [f, ind, ha])
  let v₀ := F.energy.P (Iic R) v
  have hu' : Graph (F.number.power p) v₀ u := by
    apply (S.number_graph (powerMeas p) v₀ u).mpr
    intro k
    have hCut := F.particles (Prod.fst ⁻¹' Iic R) (measurable_fst measurableSet_Iic) k v
    rw [← F.totalEnergy (Iic R) measurableSet_Iic] at hCut
    filter_upwards [(A.spectral_graph S hf v u).mp hu k, hCut] with a h₁ h₂
    change S.wave k v₀ a = (if (freeTotal c.hbar a).1 ∈ Iic R then S.wave k v a else 0) at h₂
    rw [h₁, h₂]
    have ha : A.value k a ∈ gate ↔ (freeTotal c.hbar a).1 ∈ Iic R := Iff.rfl
    by_cases hMem : (freeTotal c.hbar a).1 ∈ Iic R
    · simp only [f, Pi.mul_apply, ind, indicator_of_mem (ha.mpr hMem), Pi.one_apply,
        one_mul, hMem, ite_true]
      rfl
    · simp only [f, Pi.mul_apply, ind, indicator_of_notMem (fun h => hMem (ha.mp h)),
        zero_mul, zero_smul, hMem, ite_false, smul_zero]
  have hTransport : Transported F.number F.number V :=
    fun I hI v => (QG.Scalar.Integration.fock_number_scaling F hL hI v).symm
  change V v₀ = F.energy.P (Iic (R/L)) w at hCap
  refine ⟨V u, ?_, ?_⟩
  · rw [← hCap]
    exact (transportGraph hTransport (powerMeas p) v₀ u).mp hu'
  · rw [V.norm_map]
    simpa only [one_mul] using huN


/-- The energy-capped registration column has an exact active-band count
cap even with arbitrarily soft spectators outside the annulus. -/
theorem rareReturn_reached_active_count_cap (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {ann : Set Space3} (ha : MeasurableSet ann)
    {e D N : ℝ} (he : 0 < e) (hAnn : ∀ k ∈ ann, e ≤ c.hbar * ‖k‖)
    (hCut : D ≤ e * N) (w : x.H.E) :
    let u := x.F.energy.P (Iic D) w
    ((relativeEntry_countBandNumber ann ha).spectral S).P (Iic N) u = u := by
  rw [hF]
  intro u
  let C := relativeEntry_countBandNumber ann ha
  let F := S.fock c.hbar
  apply S.ext
  intro n
  have hEnergy := F.particles (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n w
  rw [← F.totalEnergy (Iic D) measurableSet_Iic] at hEnergy
  filter_upwards [C.spectral_event S (Iic N) measurableSet_Iic n u, hEnergy] with k hc hk
  change S.wave n u k = (if (freeTotal c.hbar k).1 ≤ D then S.wave n w k else 0) at hk
  rw [hc]
  by_cases h : (freeTotal c.hbar k).1 ≤ D
  · have hCount : C.value n k ≤ N := (mul_le_mul_iff_of_pos_left he).mp
      ((relativeEntry_countBand_energy c.quantum.le ha hAnn k).trans (h.trans hCut))
    exact ite_eq_left hCount
  · rw [hk, ite_eq_right h, ite_self]


/-- Propagate the centered incident joint moment through the physical closing
kick and use it for both high parts of the registration defect. Only the
defect on the exact jointly capped post-kick vector is required separately. -/
theorem rareReturn_closing_reached_postKick_registration (A : Shear c) {f : Factors x}
    (hAssigned : Assigned x f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ (mEnergy mCount : ℕ) (CEnergy CCount : ℝ), 0 < CEnergy ∧ 0 < CCount ∧
      ∀ (m p : ℕ) {d : ℝ}, 0 ≤ d → (mEnergy : ℝ) + 1 + d ≤ m → p ≤ m →
        ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
          ∀ (B : WhiteBasis) {q : Amp}, Amplitude q →
            (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
            ‖shift q‖ ≤ L*N →
            ∀ (b : ℝ), L*b^2 ≤ 1 → ∀ (K : ℕ) {R : ℝ}, 0 ≤ R →
              ∀ {v y : x.H.E} {J : ℝ},
                let w := A.W S B (-((b : ℂ) • q))
                  (S.displacement ((b : ℂ) • q) (S.scaling L v))
                let w₀K := x.F.number.P (Iic (K : ℝ)) (x.F.energy.P (Iic (R/L)) w)
                Graph ((S.jointEnergy c.hbar 1).power m) v y →
                x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w₀K) J →
                x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w)
                  (J + (Real.sqrt L * CCount * (1+R)^(mCount : ℝ) + (1+R)^(1/2 : ℝ)) *
                    (1+(K : ℝ))^(-(p : ℝ)) * (G L * ‖y‖) +
                    (Real.sqrt L * CEnergy + 1) * (1+R)^(-d) * (G L * ‖y‖)) := by
  obtain ⟨mEnergy, mCount, CEnergy, CCount, hCE, hCC, hCap⟩ :=
    rareReturn_closing_reached_registration_capped hAssigned S hF
  refine ⟨mEnergy, mCount, CEnergy, CCount, hCE, hCC, ?_⟩
  intro m p d hd hdm hpm
  obtain ⟨G, hG, hKick⟩ := rareReturn_closing_reached_postKick_joint_graph A S m hδ hM hN
  refine ⟨G, hG, ?_⟩
  filter_upwards [hKick, eventually_ge_atTop (1 : ℝ)] with L hKickL hL
  intro B q hq hBand hNorm b hb K R hR v y J w w₀K hy hLow
  obtain ⟨z, hz, hzN⟩ := hKickL B hq hBand hNorm b hb hy
  have hz' : Graph ((S.jointEnergy c.hbar 1).power m) ((x.F.scaling L).symm w) z := by
    rwa [hF]
  have hDegree : 0 ≤ (mEnergy : ℝ)+1+d := by positivity
  obtain ⟨⟨zE, hzE, hzEN⟩, zN, hzN', hzNN⟩ :=
    rareReturn_reached_registration_joint_moments S hF (zero_lt_one.trans_le hL)
      (R := R) hDegree hdm (Nat.cast_nonneg p) (Nat.cast_le.mpr hpm) hz'
  obtain ⟨u, hu, huN⟩ := hCap hL hR hd K p (w := w) hzE ⟨zN, hzN', hzNN.trans hzN⟩ hLow
  refine ⟨u, hu, huN.trans ?_⟩
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (hzEN.trans hzN) (by positivity)

end QG.Scalar.Fields
