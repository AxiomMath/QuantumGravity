import QG.Scalar.Laboratory.Newton.Flow.NewtonMassLow
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowSlope
import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddlePair
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturationJets

/-! Low-frequency variations on one actual copy after saturation,
guard subtraction and removal of the weighted reserve. -/

noncomputable section

open Set MeasureTheory
open scoped Polynomial

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.CellRegion Geometry.Dirichlet
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- Use the same low test on all three arguments of the physical copy.
The bound is uniform in the choice of the saturation polynomial. -/
theorem newton_copy_low (c : Constants) :
    ∃ r K M : ℝ, 0 < r ∧ 0 < K ∧ 0 < M ∧
      ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b ℓ S t : ℝ}
        (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 1 ≤ ℓ),
        t ≤ r → M*t^7 ≤ S → S ≤ 1 → trialOrderedStageBeta a j ≤ t → b⁻¹ ≤ t →
        ∀ p : ℝ[X], (∀ n ≤ j, ∀ z ∈ Icc (-S) S,
          |iteratedDeriv n p.eval z - iteratedDeriv n id z| ≤ Real.exp (-8*(j:ℝ)^4)*S) →
        ∀ {q : ℝ}, 1 ≤ q →
        ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
        ‖newtonPoint y‖ ≤ t →
          let f := fun z => newtonPlateauCopy c a j p
            (newtonPhysicalEdge c a hj hb hbj (zero_lt_one.trans_le hℓ) z q)
          NewtonLowSlope (newtonPoint y) (newtonPoint v) f (K * newtonLowPrice u y v) := by
  obtain ⟨r₁,P,hr₁,hP,mass⟩ := newton_mass_low c
  obtain ⟨r₂,Q,hr₂,hQ,gram⟩ := newton_gram_low c
  obtain ⟨r₃,M,hr₃,hM,massJets⟩ := newton_edge_mass_jets c
  obtain ⟨_,_,massJet⟩ := massJets 0
  obtain ⟨_,_,gramJets⟩ := newton_edge_gram_jets
  obtain ⟨_,_,gramJet⟩ := gramJets 0
  let σ := c.mass⁻¹ ^ 2
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < |σ| := abs_pos.mpr (pow_ne_zero _ (inv_ne_zero hm.ne'))
  refine ⟨min r₁ (min r₂ (min r₃ (1/12))), |σ| * (2*P+Q+Q), M,
    lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (by norm_num))),by positivity,hM,?_⟩
  intro a j hj b ℓ S t hb hbj hℓ htr hMS hS hβt hbt p hp q hq u hu y v hy hw hv hs hY
  simp only [le_min_iff] at htr
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := htr
  have ht := ht₄.trans (by norm_num : (1:ℝ)/12 ≤ 1)
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hβ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
  let L := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ₀
  let f := trialEinsteinCenterMass L c (j^4-2) (trialOrderedStageBeta a j)
  let z := newtonPoint y
  let x := newtonPoint v
  let A := newtonLowPrice u y v
  have hA : 0 ≤ A := newton_low_price_nonneg u y v
  have hf := (massJet trialProfiles j hj hq ℓ hℓ₀ hℓ (j^4-2) hβ hβt ht₃ z hY).1
  have hMass : NewtonLowSlope z x f (P*A) := by
    refine ⟨hf.derivative.differentiableAt,?_⟩
    exact (mass trialProfiles j hj hq ℓ hℓ₀ hℓ hu hy hw hv hs (hY.trans ht₁) hβ
      (hβt.trans ht₁)).trans_eq (by unfold A newtonLowPrice; ring)
  have hInside : f z ∈ Icc (-S) S :=
    abs_le.mp ((Real.norm_eq_abs (f z)).symm.trans_le (hf.value.value.trans hMS))
  have hp' : |deriv p.eval (f z)| ≤ 2 := by
    simpa only [iteratedDeriv_one,Real.norm_eq_abs] using
      (newton_saturation_outer_jets (k := 0) (m := 1) hS (by omega) hp hInside).value
  have hSat := hMass.comp p.differentiableAt hp'
  have hGram {w : Space3 → ℝ} {D : ℝ} (hw' : Measurable w) (hD : ∀ k, |w k| ≤ D) (hd : D ≤ 1) :
      NewtonLowSlope z x (newtonCenterGram L hw' hD) (Q*A) := by
    refine ⟨(gramJet c trialProfiles j hj hq ℓ hℓ₀ hℓ hw' hD ht₄ z hY).1.derivative.differentiableAt,?_⟩
    have hW : 0 ≤ normAmp (weightAmp newtonInverseFrequency y) := Real.sqrt_nonneg _
    refine (gram trialProfiles j hj hq ℓ hℓ₀ hℓ hu hy hw hv hs (hY.trans ht₂) hw' hD).trans ?_
    rw [show Q*A = Q * (1 + normAmp (weightAmp newtonInverseFrequency y)) *
        Real.sqrt u * normAmp v by unfold A newtonLowPrice; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_of_le_one_right hQ.le hd)
        (le_add_of_nonneg_left zero_le_one) hW hQ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hUnit := hGram (w := fun _ => 1) (D := 1) measurable_const (fun _ => abs_one.le) le_rfl
  have hGuard : |trialOrderedGuard a j| ≤ 1 := by
    change |trialOrderedStageBeta a j| ≤ 1
    rw [abs_of_nonneg hβ]
    exact hβt.trans ht
  have hUnit' := (hUnit.const_mul (trialOrderedGuard a j)).mono
    (mul_le_of_le_one_left (mul_nonneg hQ.le hA) hGuard)
  let w (k : Space3) := trialReserveWeight j b (omega c 1 k)
  have hw' : Measurable w :=
    (trialReserveWeight_measurable j b).comp trialOmega_continuous.measurable
  have hD (k : Space3) : |w k| ≤ b⁻¹ := by
    have h := trialReserveWeight_bound hj hb hbj (omega c 1 k)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hReserve := hGram hw' hD (hbt.trans ht)
  have hcopy := ((hSat.sub hUnit').sub hReserve).const_mul σ
  unfold newtonPlateauCopy newtonPhysicalEdge
  simp only [dite_eq_left hq]
  apply hcopy.mono
  change |σ| * (2 * (P*A) + Q*A + Q*A) ≤ |σ| * (2*P+Q+Q) * A
  exact le_of_eq (by ring)

end QG.Scalar.Laboratory
