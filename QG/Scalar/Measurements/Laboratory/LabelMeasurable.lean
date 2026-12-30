import QG.ScalarModel.LabFrame
import QG.Boson.Sectors
import QG.Registration.Complement
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability of the labelled sectors yields the Hilbert-valued read. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants}

/-- The sector readback determines an almost everywhere strongly measurable family. -/
theorem splitHigh_measurable {x : Realized c} {j : ℕ} (v : x.H.E) (u : Forty → x.H.E)
    (hread : ∀ m, ∀ᵐ p : Forty ∂volume,
      x.F.wave m (u p) =ᵐ[volume] splitHigh x j v p m)
    (hjoint : ∀ m (a : Spins m),
      MemLp (fun y : Forty × Shell m => splitHigh x j v y.1 m y.2 a) 2 (volume.prod volume)) :
    AEStronglyMeasurable u volume := by
  have hPair (w : x.H.E) : AEMeasurable (fun p => ⟪w, u p⟫_ℂ) volume := by
    have hSector (m : ℕ) : AEStronglyMeasurable
        (fun p : Forty => sectorInner (x.F.wave m w) (splitHigh x j v p m)) volume := by
      have hKernel : AEStronglyMeasurable (fun y : Forty × Shell m =>
          ∑ a : Spins m, conj (x.F.wave m w y.2 a) * splitHigh x j v y.1 m y.2 a)
          (volume.prod volume) := by
        apply Finset.aestronglyMeasurable_fun_sum
        intro a _
        have hw : AEStronglyMeasurable (fun k : Shell m => x.F.wave m w k a) volume :=
          ((x.F.valid m w).1 a).aestronglyMeasurable
        exact (Complex.continuous_conj.comp_aestronglyMeasurable hw.comp_snd).mul
          (hjoint m a).aestronglyMeasurable
      exact hKernel.integral_prod_right'
    have hSum : AEMeasurable (fun p : Forty =>
        ∑' m : ℕ, sectorInner (x.F.wave m w) (splitHigh x j v p m)) volume :=
      AEMeasurable.tsum fun m => (hSector m).aemeasurable
    refine hSum.congr ?_
    filter_upwards [ae_all_iff.mpr hread] with p hp
    calc
      _ = ∑' m, sectorInner (x.F.wave m w) (x.F.wave m (u p)) :=
        tsum_congr fun m => Boson.sectorInner_congr Filter.EventuallyEq.rfl (hp m).symm
      _ = _ := (x.F.inner w (u p)).tsum_eq
  borelize x.H.E
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ x.H.E
  let : Countable ι := Registration.countableBasisIndex b
  have hSeries (p : Forty) : (∑' i, ⟪b i, u p⟫_ℂ • b i) = u p := by
    simpa only [b.repr_apply_apply] using (b.hasSum_repr (u p)).tsum_eq
  have hMeas : AEMeasurable (fun p : Forty => ∑' i, ⟪b i, u p⟫_ℂ • b i) volume :=
    AEMeasurable.tsum fun i => (hPair (b i)).smul aemeasurable_const
  exact hMeas.aestronglyMeasurable.congr (ae_of_all _ hSeries)

end QG.Scalar.Measurements.Laboratory
