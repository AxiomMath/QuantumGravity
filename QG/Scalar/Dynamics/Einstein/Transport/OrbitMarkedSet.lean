import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Dynamics.Einstein.Transport.OrbitCompactSize

/-! Smooth representatives of the marked orbit under a closed size bound. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Canonical.SmallBranch (coordinates_congr)
open QG.Scalar.Fields (mark_bound)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_zero x_zero)

set_option autoImplicit false

/-- The smooth amplitudes of order-six size at most `δ` that agree almost
everywhere with zero or an exact mark of the family. -/
def orbitMarkedSet {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (U : Set History) (δ : ℝ) : Set Amp :=
  {z | SmoothEnergy z ∧ xNorm 6 z ≤ δ ∧
    ∃ y ∈ insert (0 : Amp) {y | ∃ d ∈ U, ∃ h, Mark d h ∧ Canonical.follow e h = y},
      y =ᵐ[volume] z}

/-- The marked representatives have compact order-two coordinates and
uniform bounds at every weighted order. -/
theorem orbit_marked_set {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {U : Set History} (he : OrbitStability e) (hU : Canonical.GoodFamily e U) (δ : ℝ) :
    IsCompact (coordinates 2 '' orbitMarkedSet e U δ) ∧
      ∃ M : ℕ → ℝ, ∀ y ∈ orbitMarkedSet e U δ, ∀ m, xNorm m y ≤ M m := by
  let K : Set Amp := insert 0 {y | ∃ d ∈ U, ∃ h, Mark d h ∧ Canonical.follow e h = y}
  have hSmooth : ∀ y ∈ K, SmoothEnergy y := by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | ⟨d, hd, h, hm, rfl⟩
    · exact x_zero
    · exact (mark_bound e hU hd hm).1
  have hImage : coordinates 2 '' orbitMarkedSet e U δ =
      coordinates 2 '' {y ∈ K | xNorm 6 y ≤ δ} := by
    ext p
    constructor
    · rintro ⟨z, ⟨hz, hzSize, y, hy, hyz⟩, rfl⟩
      exact ⟨y, ⟨hy, (xNorm_eq_of_ae 6 hyz).trans_le hzSize⟩,
        coordinates_congr (hSmooth y hy 2) (hz 2) hyz⟩
    · rintro ⟨y, ⟨hy, hySize⟩, rfl⟩
      exact ⟨y, ⟨hSmooth y hy, hySize, y, hy, EventuallyEq.rfl⟩, rfl⟩
  refine ⟨hImage.symm ▸ isCompact_marked_size he hU δ, ?_⟩
  choose M hM₀ hM using fun m => marked_follow_xNorm_bound e hU m
  refine ⟨M, ?_⟩
  rintro z ⟨_, _, y, hy, hyz⟩ m
  rw [← xNorm_eq_of_ae m hyz]
  rcases mem_insert_iff.mp hy with rfl | ⟨d, hd, h, hm, rfl⟩
  · simpa only [xNorm_zero] using hM₀ m
  · exact hM m d hd h hm

end QG.Scalar.Dynamics.Einstein
