import QG.Boson.Coherent
import QG.Scalar.Fields.Operators.Continuity
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin

/-! The product amplitudes in the Cartesian spin fibres of the trial rows. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

private theorem newton_spin_product_memLp (j : ℕ) {f : Amp} (hf : Amplitude f) :
    MemLp (fun k : Shell j => (WithLp.toLp 2 (productSector (fun _ => f) k) :
      EuclideanSpace ℂ (Spins j))) 2 volume := by
  exact (EuclideanSpace.equiv (Spins j) ℂ).symm.toContinuousLinearMap.comp_memLp'
    (MemLp.of_eval (product_mem (fun _ : Fin j => hf)))

/-- The product amplitude at occupation j in the Cartesian spin fibre. -/
def newtonSpinProduct (j : ℕ) {f : Amp} (hf : Amplitude f) :
    Lp (EuclideanSpace ℂ (Spins j)) 2 (volume : Measure (Shell j)) :=
  (newton_spin_product_memLp j hf).toLp _

theorem newtonSpinProduct_ae_eq (j : ℕ) {f : Amp} (hf : Amplitude f) :
    ∀ᵐ k : Shell j ∂volume, ∀ i : Spins j, newtonSpinProduct j hf k i = ∏ a, f (k a) (i a) :=
  (newton_spin_product_memLp j hf).coeFn_toLp.mono fun _ hk i => congrArg (· i) hk

/-- The spin-fibre inner product factors into the original one-body pairing. -/
theorem newtonSpinProduct_inner (j : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪newtonSpinProduct j hf, newtonSpinProduct j hg⟫_ℂ = pairAmp f g ^ j := by
  calc
    _ = sectorInner (productSector (fun _ : Fin j => f)) (productSector (fun _ => g)) := by
      rw [L2.inner_def, sectorInner]
      apply integral_congr_ae
      filter_upwards [newtonSpinProduct_ae_eq j hf, newtonSpinProduct_ae_eq j hg] with k hkf hkg
      simp only [PiLp.inner_apply, RCLike.inner_apply', hkf, hkg, productSector]
    _ = _ := by
      rw [product_inner]
      simp

theorem newtonSpinProduct_smul (j : ℕ) {f : Amp} (hf : Amplitude f) (L : ℝ) :
    newtonSpinProduct j (line_valid hf L) = L ^ j • newtonSpinProduct j hf := by
  apply Lp.ext
  filter_upwards [newtonSpinProduct_ae_eq j (line_valid hf L), newtonSpinProduct_ae_eq j hf,
    Lp.coeFn_smul (L ^ j) (newtonSpinProduct j hf)] with k hLine hBase hSmul
  apply PiLp.ext
  intro i
  rw [hLine i, hSmul]
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow, hBase]

/-- A measurable momentum restriction preserves square integrability and the screen equations. -/
theorem newton_indicator_amp {V : Set Space3} (hV : MeasurableSet V) {f : Amp}
    (hf : Amplitude f) : Amplitude (V.indicator f) := by
  refine ⟨fun i => ?_, hf.2.mono fun k hk => ?_⟩
  · convert (hf.1 i).indicator (s := V) hV.nullMeasurableSet using 1
    funext k
    by_cases hm : k ∈ V <;> simp [hm]
  · by_cases hm : k ∈ V
    · simpa only [Set.indicator_of_mem hm] using hk
    · rw [Set.indicator_of_notMem hm]
      exact screen_zero k

end QG.Scalar.Fields
