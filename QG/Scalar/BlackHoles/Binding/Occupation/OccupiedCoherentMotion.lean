import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentBlocks
import QG.Boson.Actions
import QG.Recognition.Total
import QG.ScalarModel.BlackHoles.LaunchPair

/-! Travelling displacement on a coherent pairing with an off-band residual. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedCoherentMotion

open OccupiedCoherentBlocks (residual)

variable {c : Constants} {R : ℝ} {h l : ℕ}

/-- A travelling amplitude does not change its coherent pairing with the residual. -/
theorem residual_add (g f : Amp)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)
    (d : Shell h × Shell l → Spins l → ℂ)
    (hd : ∀ q r, d q r ≠ 0 →
      (∀ j, ¬ outerBand R (frequency c (q.1 j))) ∧ (∀ j, ¬ outerBand R (frequency c (q.2 j)))) :
    residual (g + f) d = residual f d := by
  have hcoord (n : ℕ) : ∀ᵐ p : Shell n ∂volume, ∀ j,
      ¬ outerBand R (frequency c (p j)) → g (p j) = 0 :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) j).ae hs
  unfold OccupiedCoherentBlocks.residual
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hcoord h),
    Measure.quasiMeasurePreserving_snd.ae (hcoord l)] with q hhard hfilling
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : d q r = 0
  · simp [hr]
  · obtain ⟨hh, hl⟩ := hd q r hr
    have hzeroHard (j : Fin h) : g (q.1 j) = 0 := hhard j (hh j)
    have hzeroFilling (j : Fin l) : g (q.2 j) = 0 := hfilling j (hl j)
    simp only [exponentialSector, Pi.add_apply, hzeroHard, hzeroFilling, Pi.zero_apply, zero_add]

/-- The physical displacement acts on the travelling factor of the coherent read. -/
theorem movingProduct (x : Realized c) (g : Amp) (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)
    (d : Shell h × Shell l → Spins l → ℂ)
    (hd : ∀ q r, d q r ≠ 0 →
      (∀ j, ¬ outerBand R (frequency c (q.1 j))) ∧ (∀ j, ¬ outerBand R (frequency c (q.2 j))))
    {t u v : x.H.E}
    (hu : ∀ f, Amplitude f → ⟪x.F.expVec f, u⟫_ℂ = ⟪x.F.expVec f, t⟫_ℂ * residual f d)
    (hv : ∀ f, Amplitude f → ⟪x.F.expVec f, v⟫_ℂ = ⟪x.F.expVec f, x.F.D g t⟫_ℂ * residual f d) :
    x.F.D g u = v := by
  have hshift (f : Amp) (hf : Amplitude f) :
      ⟪x.F.expVec (g + f), x.F.D g u⟫_ℂ = ⟪x.F.expVec (g + f), v⟫_ℂ := by
    let z := Complex.exp (-pairAmp g g / 2 - pairAmp g f)
    have ho : x.F.D g (x.F.expVec f) = z • x.F.expVec (g + f) := x.F.ordinary g f hg hf
    have hunit (s : x.H.E) : conj z * ⟪x.F.expVec (g + f), x.F.D g s⟫_ℂ = ⟪x.F.expVec f, s⟫_ℂ := by
      rw [← inner_smul_left, ← ho, (x.F.D g).inner_map_map]
    apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero _))
    calc
      _ = ⟪x.F.expVec f, u⟫_ℂ := hunit u
      _ = ⟪x.F.expVec f, t⟫_ℂ * residual f d := hu f hf
      _ = conj z * ⟪x.F.expVec (g + f), v⟫_ℂ := by
        rw [hv _ (QG.Boson.amplitude_add hg hf), residual_add g f hs d hd, ← mul_assoc, hunit]
  have htotal : QG.Recognition.Total (fun f : QG.Boson.ValidAmp => x.F.expVec f) := by
    rw [QG.Recognition.totalSpan, QG.Boson.coherent_range]
    exact x.F.total
  apply QG.Recognition.eqByTotal htotal
  intro a
  let f : Amp := -g + a.val
  have hf : Amplitude f := QG.Boson.amplitude_add (QG.Boson.amplitude_neg hg) a.property
  have he : g + f = a.val := by simp [f, ← add_assoc]
  simpa only [he] using hshift f hf

end QG.Scalar.Binding.OccupiedCoherentMotion
