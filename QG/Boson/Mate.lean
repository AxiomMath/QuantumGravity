import QG.Boson.Actions

/-! The real structure on the very same direct sum. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel

variable {n : ℕ} {H : Hilbert}

local instance shell_neg : (volume : Measure (Shell n)).IsNegInvariant :=
  ⟨(volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)).map_eq⟩

def mateSector (v : Sector n) : Sector n := fun k i => conj (v (-k) i)

theorem mateSector_valid {v : Sector n} (hv : SymmetricSector v) :
    SymmetricSector (mateSector v) := by
  have h := Measure.measurePreserving_neg (volume : Measure (Shell n))
  refine ⟨fun i => ((hv.1 i).comp_measurePreserving h).star, fun σ => ?_, ?_⟩
  · filter_upwards [h.quasiMeasurePreserving.ae (hv.2.1 σ)] with k hk i
    exact congrArg (starRingEnd ℂ) (hk i)
  · filter_upwards [h.quasiMeasurePreserving.ae hv.2.2] with k hk i j
    obtain ⟨hs, ht, hp⟩ := hk i j
    refine ⟨fun a b => congrArg (starRingEnd ℂ) (hs a b), ?_, fun b => ?_⟩
    · simp only [mateSector, ← map_sum, ht, map_zero]
    · have he : ∑ a, (k j a : ℂ) * v (-k) (Function.update i j (tt a b)) = 0 := by
        simpa only [Pi.neg_apply, PiLp.neg_apply, Complex.ofReal_neg, neg_mul,
          Finset.sum_neg_distrib, neg_eq_zero] using hp b
      simpa only [mateSector, map_sum, map_mul, Complex.conj_ofReal, map_zero] using
        congrArg (starRingEnd ℂ) he

theorem mateSector_pair (v w : Sector n) :
    sectorInner (mateSector v) (mateSector w) = conj (sectorInner v w) := by
  rw [sectorInner, sectorInner, ← integral_conj]
  simpa only [mateSector, map_sum, map_mul] using integral_neg_eq_self
    (fun k => conj (∑ i, conj (v k i) * w k i)) volume

theorem mateSector_congr {v w : Sector n} (h : v =ᵐ[volume] w) :
    mateSector v =ᵐ[volume] mateSector w := by
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h] with k hk
  funext i
  rw [mateSector, mateSector, hk]

namespace Sectors
variable (S : Sectors H)

private theorem mate_exists (v : H.E) :
    ∃ w, ∀ n, S.wave n w =ᵐ[volume] mateSector (S.wave n v) := by
  apply S.full _ (fun n => mateSector_valid (S.valid n v))
  simpa only [mateSector_pair, Complex.conj_re] using (Complex.hasSum_re (S.inner v v)).summable

def mate (v : H.E) : H.E := (S.mate_exists v).choose

theorem wave_mate (v : H.E) (n : ℕ) :
    S.wave n (S.mate v) =ᵐ[volume] mateSector (S.wave n v) := (S.mate_exists v).choose_spec n

theorem mate_sq : Function.Involutive S.mate := by
  intro v
  apply S.ext
  intro n
  apply (S.wave_mate _ n).trans
  apply (mateSector_congr (S.wave_mate _ n)).trans
  exact ae_of_all _ fun k => funext fun i => by simp [mateSector]

theorem anti (v w : H.E) : ⟪S.mate v, S.mate w⟫_ℂ = conj ⟪v,w⟫_ℂ := by
  apply (S.inner _ _).unique
  apply ((S.inner v w).mapL Complex.conjCLE.toContinuousLinearMap).congr_fun
  intro n
  rw [sectorInner_congr (S.wave_mate v n) (S.wave_mate w n), mateSector_pair]
  rfl

theorem onMate (f : Amp) (hf : Amplitude f) : S.mate (S.expVec f) = S.expVec (realMate f) := by
  apply S.ext
  intro n
  apply (S.wave_mate _ n).trans
  apply (mateSector_congr (S.exponential hf n)).trans
  apply EventuallyEq.trans _ (S.exponential (mate_valid hf) n).symm
  exact ae_of_all _ fun k => funext fun i => by
    simp [mateSector, exponentialSector, realMate, map_prod]

end Sectors
end QG.Boson
