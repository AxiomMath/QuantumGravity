import QG.Approximation.Symbols.Fourier
import QG.Approximation.Symbols.Separable
import QG.Approximation.Symbols.Shapes

/-! Reduction of projection control to bounded higher moments. The site Hilbert space is
the full complex L² with Lebesgue measure. -/

noncomputable section
open Set
namespace QG.Approximation
open ScalarModel Construction

/-- Interpolate the zeroth and eighth moments. The smallness parameter
can be chosen before either of the two mode counts. -/
theorem small_loss {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {g s : ℕ}
    (B : Resolution g s) (v : Slice)
    (h8 : sliceMoment 8 (v - reconstruct B v) ≤ C)
    (h0 : ‖inL2 (v - reconstruct B v)‖ < Real.sqrt (ε / C * ε)) :
    resolutionLoss B v < ε := by
  rw [loss_eq]
  let t := ε / C
  have ht : 0 < t := div_pos hε hC
  have hl := (Real.lt_sqrt (norm_nonneg _)).mp h0
  have hu := mul_le_mul_of_nonneg_left h8 (sq_nonneg t)
  have he : t ^ 2 * C = t * ε := by
    rw [sq, mul_assoc, show t * C = ε from div_mul_cancel₀ _ hC.ne']
  rw [he] at hu
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * t by positivity)
  linarith only [hl, hu, moment_interpolate (v - reconstruct B v) t]

namespace ShapeAction

variable {D : ShapeFlow} (A : ShapeAction D) (m : Modes) (h : SplitOrtho m)

/-- The remaining list bound can be uniform without any rate of
convergence for the eighth moment. -/
def EighthMomentBound : Prop :=
  ∀ bg bs : ℕ, ∀ K : Set Slice, IsCompact K →
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ g s, M ≤ g → M ≤ s →
      ∀ t : Shape bg × Shape bs, ∀ v ∈ K,
      sliceMoment 8 (v - reconstruct (A.basis m h g s (boxParameters t)) v) ≤ C

def OriginalBound : Prop :=
  ∀ K : Set Slice, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ,
    ∀ g s, M ≤ g → M ≤ s → ∀ v ∈ K,
      sliceMoment 8 (v - reconstruct (splitResolution m h g s) v) ≤ C

theorem bound_of_original (h0 : OriginalBound m h)
    (hc : ∀ bg bs, Continuous fun z : (Shape bg × Shape bs) × Slice =>
      (A.change (boxParameters z.1)).symm z.2) :
    A.EighthMomentBound m h := by
  intro bg bs K hK
  obtain ⟨L, hL, hA⟩ := A.moment_bound 8 bg bs
  obtain ⟨C, hC, M, hM⟩ := h0 _ ((isCompact_univ.prod hK).image (hc bg bs))
  have hl : 0 < L := zero_lt_one.trans_le hL
  refine ⟨L*C, mul_pos hl hC, M, fun g s hg hs t v hv => ?_⟩
  let U := A.change (boxParameters t)
  have hb := hM g s hg hs (U.symm v) ⟨(t,v), ⟨mem_univ _, hv⟩, rfl⟩
  rw [A.reconstruct_eq]
  have he : v - U (reconstruct (splitResolution m h g s) (U.symm v)) =
      U (U.symm v - reconstruct (splitResolution m h g s) (U.symm v)) := by
    rw [map_sub, U.apply_symm_apply]
  rw [he]
  exact (hA t _).trans (mul_le_mul_of_nonneg_left hb hl.le)

theorem projection (h8 : A.EighthMomentBound m h) (J : ℕ → ℕ → ℕ)
    (bg bs : ℕ) (K : Set Slice) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ i : Setting bg bs J, N ≤ i.g → N ≤ i.s →
      ∀ v ∈ K, resolutionLoss (A.atSite m h (site i)) v < ε := by
  obtain ⟨C, hC, M, hM⟩ := h8 bg bs K hK
  obtain ⟨N, hN⟩ := A.compactL2 m h bg bs K hK (Real.sqrt (ε / C * ε)) (by positivity)
  refine ⟨max M N, fun i hg hs v hv => small_loss hC hε _ _ ?_ ?_⟩
  · exact hM _ _ (le_of_max_le_left hg) (le_of_max_le_left hs) (i.shapeG, i.shapeS) v hv
  · exact hN _ _ (le_of_max_le_right hg) (le_of_max_le_right hs) (i.shapeG, i.shapeS) v hv

/-- One chart, one series, actual shaped resolutions, and one carrier at
each site, fixed independently of levels and of ambient box bounds. -/
def plan {c : Constants} (C : Chart c) (b : Series) (h8 : A.EighthMomentBound m h)
    (germs : ∀ a, AnalyticData C b (A.atSite m h a)) : Plan c where
  chart := C
  flow := D
  original := m
  series := b
  H a := oscillatorSpace (a.g + a.s)
  basis := A.atSite m h
  coordinates _ := LinearIsometryEquiv.refl ℂ _
  shapes := A.shaped m
  analytic := germs
  pairing bg bs := A.pairing m h bg bs b.threshold
  projection := A.projection m h h8 b.threshold

end ShapeAction
end QG.Approximation
