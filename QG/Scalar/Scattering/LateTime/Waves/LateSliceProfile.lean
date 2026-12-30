import QG.Scalar.Scattering.LateTime.Waves.LateMassTrim
import QG.Scalar.Scattering.LateTime.Waves.LateSliceSmooth
import QG.Scalar.Scattering.LateTime.Waves.LateSliceWave

/-! The same trimmed active family works for all spectator values
of every smooth Bose trial. -/

noncomputable section
open Filter Set MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

variable {c : Constants} {r n : ℕ} {P : Set (Shell (r+n))} {F : Set (Sector (r+n))}

/-- A fixed spectator section and its smoothly trimmed active label. -/
def LateSliceProfile (P : Set (Shell (r+n))) (z : Shell n) (μ : ℝ)
    (f v : Sector r) : Prop :=
  ∀ k, (f k ≠ 0 → Fin.append k z ∈ permutedShellSet P) ∧
    (f k = 0 → symmetrize v k = 0) ∧
    (μ ≤ invariantMass (total k) → symmetrize v k = f k)

theorem late_slice_profile (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ p ∈ permutedShellSet P, ∀ i, δ ≤ ‖p i‖)
    (hF : SmoothPackets c F P) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (Q : Set (Shell r)) (G : Set (Sector r)), IsCompact Q ∧
      (∀ k ∈ Q, (∀ i, min δ (μ/2) ≤ ‖k i‖) ∧ min δ (μ/2) ≤ invariantMass (total k)) ∧
      SmoothPackets c G Q ∧ ∀ u ∈ F, ∀ᵐ z : Shell n ∂volume, ∀ j : Spins n,
        let f := lateSlice (symmetrize u) z j
        Ordered (cartesian c f) ∧ ∃ v ∈ G, LateSliceProfile P z μ f v := by
  have hc := compact_permutedShellSet hP
  have hs := late_smooth_symmetrize hP hF
  let X := (fun q : Shell (r+n) => fun i => q (Fin.castAdd n i)) '' permutedShellSet P
  have hx : IsCompact X := hc.image (continuous_pi fun i => continuous_apply (Fin.castAdd n i))
  have hl : ∀ k ∈ X, ∀ i, δ ≤ ‖k i‖ := by
    rintro _ ⟨p,hp',rfl⟩ i
    exact hp p hp' (Fin.castAdd n i)
  obtain ⟨G,hG,hg⟩ := late_slice_smooth (r := r) (n := n) hc hs
  obtain ⟨Q,H,hQ,hq,hH,hh⟩ := late_mass_trim hx hδ hl hG hμ
  refine ⟨Q,H,hQ,hq,hH,fun u hu => ?_⟩
  have hu' : symmetrize u ∈ symmetrize '' F := mem_image_of_mem _ hu
  filter_upwards [hg _ hu'] with z hz j
  let f := lateSlice (symmetrize u) z j
  obtain ⟨v,hv,he⟩ := hh f (hz j) (late_slice_symmetrize u z j)
  refine ⟨(hG.1 _ (hz j)).2.1,v,hv,fun k => ⟨fun h => ?_,he k⟩⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact fastFive_mem_of_smooth_ne_zero hc.isClosed hs hu'
    (i := Fin.append i j) hi

namespace LateSliceProfile
variable {z : Shell n} {μ : ℝ} {f v : Sector r}

theorem mem (h : LateSliceProfile P z μ f v) {q : Shell r} (hq : symmetrize v q ≠ 0) :
    Fin.append q z ∈ permutedShellSet P := (h q).1 (mt (h q).2.1 hq)

theorem timed_mem (h : LateSliceProfile P z μ f v) {a : ℝ} (ha : 0 < a) {t : ℝ}
    {q : Shell r} (hq : lateTimed c a t f q ≠ 0 ∨ lateTimed c a t (symmetrize v) q ≠ 0) :
    Fin.append q (a • z) ∈ (fun p => a • p) '' permutedShellSet P := by
  have hne : f (a⁻¹ • q) ≠ 0 := by
    intro hz
    exact hq.elim (fun h' => h' (by ext i; simp [lateTimed,labTimedSector,rescalePacket,hz]))
      (fun h' => h' (by ext i; simp [lateTimed,labTimedSector,rescalePacket,(h _).2.1 hz]))
  refine ⟨_,(h _).1 hne,?_⟩
  funext i
  exact Fin.addCases (fun j => by simp [smul_inv_smul₀ ha.ne']) (fun j => by simp) i

theorem timed_eq (h : LateSliceProfile P z μ f v) {a : ℝ} (ha : 0 < a) (t : ℝ)
    {q : Shell r} (hq : a * μ ≤ invariantMass (total q)) :
    lateTimed c a t f q = lateTimed c a t (symmetrize v) q := by
  have hm : μ ≤ invariantMass (total (a⁻¹ • q)) := by
    rw [total_smul _ (by positivity),invariantMass_smul _ (by positivity)]
    exact (le_inv_mul_iff₀ ha).mpr hq
  funext i
  simp only [lateTimed,labTimedSector,rescalePacket,(h _).2.2 hm]

end LateSliceProfile

end QG.Scalar.Scattering
