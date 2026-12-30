import QG.Scalar.Dynamics.Einstein.Transport.OrbitInverseNet
import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedPull

/-! Total boundedness of the exact suffix directions. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (AmpCore TangentBound)
open QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false

/-- Inverse step maps with totally bounded core ranges propagate total
boundedness backward from the end of a family of bounded-length histories. -/
theorem orbit_suffix_net {c : Constants} {T : History → Tangent} {h : ℕ → History}
    {N : ℕ} (hLen : ∀ n, (h n).length ≤ N) {K : ℝ} {R : ℕ → ℕ → Tangent}
    (hR : ∀ i n, TangentBound K (R i n))
    (hInv : ∀ i n f, Amplitude f →
      (R i n).inverse (suffixLabel T h (i+1) n f) =ᵐ[volume] suffixLabel T h i n f)
    (hCore : ∀ i v, AmpCore c v →
      TotallyBounded (Set.range fun n => ampLp ((R i n).inverse (toAmp c v))))
    (i : ℕ) (f : Amp) (hf : Amplitude f) :
    TotallyBounded (Set.range fun n => ampLp (suffixLabel T h i n f)) := by
  have hSuffix (j n : ℕ) : Amplitude (suffixLabel T h j n f) :=
    mapValid (T ((h n).take j)).continuous.1 (mapValid (T (h n)).continuous.2 hf)
  have hEnd (j : ℕ) (hj : N ≤ j) :
      TotallyBounded (Set.range fun n => ampLp (suffixLabel T h j n f)) := by
    apply (totallyBounded_singleton (ampLp f)).subset
    rintro _ ⟨n, rfl⟩
    have hEq : suffixLabel T h j n f =ᵐ[volume] f := by
      simpa only [suffixLabel, List.take_of_length_le ((hLen n).trans hj)] using
        ((T (h n)).onto f hf).1
    exact Set.mem_singleton_iff.mpr (ampLp_congr (hSuffix j n) hf hEq)
  by_cases hi : N ≤ i
  · exact hEnd i hi
  refine Nat.decreasingInduction' (n := N) (m := i)
    (P := fun j => TotallyBounded (Set.range fun n => ampLp (suffixLabel T h j n f)))
    (fun j _ _ hNext => ?_) (le_of_not_ge hi) (hEnd N le_rfl)
  have hImage := orbit_inverse_net (hR j) (hCore j) (hSuffix (j+1)) hNext
  have hEq :
      (fun n => ampLp ((R j n).inverse (suffixLabel T h (j+1) n f))) =
        (fun n => ampLp (suffixLabel T h j n f)) :=
    funext fun n => ampLp_congr
      (mapValid (R j n).continuous.2 (hSuffix (j+1) n)) (hSuffix j n) (hInv j n f hf)
  simpa only [hEq] using hImage

end QG.Scalar.Dynamics.Einstein
