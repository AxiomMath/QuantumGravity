import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
import QG.Canonical.CellFrame
import QG.Scalar.Scattering.Collision.Generators.Core

/-! The symmetric active region defines its exact multiplication projection. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical

namespace QG.Canonical.CellRegion
open ScalarModel RadialDelay QG.Scalar.Scattering

open private delayEnergy_perm delayWindow_perm_forward from QG.Scalar.Scattering.Delay.DelayPieceProjection

private theorem window_perm (c : Constants) (W : Windows) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ windowSet c W n ↔ k ∈ windowSet c W n := by
  refine ⟨fun h => ?_, delayWindow_perm_forward c W σ k⟩
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
    delayWindow_perm_forward c W σ.symm (k ∘ σ) h

private theorem carrier_perm (c : Constants) (W : Windows) (start : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    carrier c W start (k ∘ σ) ↔ carrier c W start k := by
  have h (lo hi : ℝ) :
      (∑ i ∈ Finset.univ.filter (fun i => legEnergy c ((k ∘ σ) i) ∈ Icc lo hi),
        legEnergy c ((k ∘ σ) i)) =
      ∑ i ∈ Finset.univ.filter (fun i => legEnergy c (k i) ∈ Icc lo hi),
        legEnergy c (k i) := by
    simp only [Finset.sum_filter]
    exact Equiv.sum_comp σ (fun i => if legEnergy c (k i) ∈ Icc lo hi then
      legEnergy c (k i) else 0)
  simp only [carrier, delayEnergy_perm, h]

private theorem weightedEnergy_perm (c : Constants) (r : ℝ) (f : ℝ → ℝ)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    weightedEnergy c r f (k ∘ σ) = weightedEnergy c r f k := by
  simp only [weightedEnergy, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => legEnergy c (k i) * f (omega c r (k i)))]

private theorem vectorV_perm (c : Constants) (F : Profiles) (j : ℕ) (r : ℝ)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    vectorV c F j r (k ∘ σ) = vectorV c F j r k := by
  simp only [vectorV, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i =>
    (legEnergy c (k i) * theta F j (omega c r (k i)) ^ 2) • unitDirection (k i))]

theorem activeSet_perm (c : Constants) (W : Windows) (F : Profiles)
    (a carrierStart : ℝ) (trialPower : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ activeSet c W F a carrierStart trialPower n ↔
      k ∈ activeSet c W F a carrierStart trialPower n := by
  simp only [activeSet, mem_ofPred_eq, dyadRegion, window_perm, carrier_perm, delayEnergy_perm,
    U, D, V, weightedEnergy_perm, vectorV_perm]

theorem activeSet_excludes (c : Constants) (W : Windows) (F : Profiles)
    (a carrierStart : ℝ) (trialPower : ℕ) {n : ℕ} {k : Shell n}
    (h : k ∈ activeSet c W F a carrierStart trialPower n) :
    k ∉ windowSet c W n ∧ ¬carrier c W carrierStart k := by
  obtain ⟨i, _, hi⟩ := h
  exact ⟨hi.1, hi.2.1⟩

private def realizedSectors {c : Constants} (x : Realized c) : Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- The realized diagonal observable of a measurable symmetric shell set. -/
def shellSetObservable (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n) :
    Boson.ShellObservable ℝ where
  value n := (S n).indicator (fun _ => 1)
  measurable n := measurable_const.indicator (hS n)
  perm n σ k := by simp only [Set.indicator, hσ n σ k]

def shellSetProjection {c : Constants} (x : Realized c)
    (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n) : Op x.H :=
  ((shellSetObservable S hS hσ).spectral (realizedSectors x)).P {1}

theorem shellSetProjection_projection {c : Constants} (x : Realized c)
    (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n) :
    CellFrame.IsProjection (shellSetProjection x S hS hσ) := by
  let A := (shellSetObservable S hS hσ).spectral (realizedSectors x)
  have h : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  exact ⟨A.symm _ h, (A.inter _ _ h h).symm.trans (congrArg A.P (inter_self _))⟩

theorem shellSetProjection_wave {c : Constants} (x : Realized c)
    (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    (n : ℕ) (v : x.H.E) :
    x.F.wave n (shellSetProjection x S hS hσ v) =ᵐ[volume]
      fun k => if k ∈ S n then x.F.wave n v k else 0 := by
  filter_upwards [(shellSetObservable S hS hσ).spectral_event (realizedSectors x)
    {1} (measurableSet_singleton _) n v] with k hk
  have he : (shellSetObservable S hS hσ).value n k ∈ ({1} : Set ℝ) ↔ k ∈ S n := by
    by_cases h : k ∈ S n <;> simp [shellSetObservable, Set.indicator, h]
  exact hk.trans (if_congr he rfl rfl)

/-- The exact shell projection commutes with every physical joint-charge
projection. In particular it reduces every free energy cell. -/
theorem shellSetProjection_charge {c : Constants} (x : Realized c)
    (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    {A : Set Four} (hA : MeasurableSet A) :
    Commute (shellSetProjection x S hS hσ) (x.F.charge.P A) := by
  apply ContinuousLinearMap.ext
  intro v
  let P := shellSetProjection x S hS hσ
  change P (x.F.charge.P A v) = x.F.charge.P A (P v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [shellSetProjection_wave x S hS hσ n (x.F.charge.P A v),
    shellSetProjection_wave x S hS hσ n v, x.F.particles A hA n v,
    x.F.particles A hA n (P v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  split <;> split <;> rfl

/-- Realize the exact canonical active-set projection, using the original
windows and carrier predicate on every occupation. -/
def activeProjectionData {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
    (F : Profiles) {a carrierStart : ℝ} (ha : 0 < a) (hC : 0 < carrierStart)
    (trialPower : ℕ) (hstage : ∀ t > (0 : ℝ), 3 ≤ d.windows.stage t) :
    Data x d.windows a trialPower where
  a_pos := ha
  profiles := F
  stage_min := hstage
  carrierStart := carrierStart
  carrierStart_pos := hC
  measurable := activeSet_measurable d F a carrierStart trialPower
  active := shellSetProjection x _ (activeSet_measurable d F a carrierStart trialPower)
    (fun _ => activeSet_perm c d.windows F a carrierStart trialPower)
  projection := shellSetProjection_projection x _ _ _
  wave := shellSetProjection_wave x _ _ _

end QG.Canonical.CellRegion
