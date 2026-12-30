import QG.Scalar.Scattering.Clustering.FastCubicTrial
import QG.Scalar.Scattering.DatedPackets.FastTensorKernel
import QG.Scalar.Scattering.DatedPackets.FastTensorFock

/-! Join two tensor daughters at the tensor-triple date. The time
multiplies their own frequency deficit, with the opposite sign
from a raising. The third tensor is the spectator. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Fields

variable {c : Constants} {x : Realized c} {cut : ShearCut} {D : RareGapCut}
    {δ R : ℝ} {a t : ℕ → ℝ}

/-- Comoving occupation-two column after division by the dilation parameter. -/
def FastTensorJoin (x : Realized c) (cut : ShearCut) (D : RareGapCut)
    (a t : ℕ → ℝ) (v : ℕ → Sector 3) (V : ℕ → x.H.E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → Fin 2) (π : ι → Equiv.Perm (Fin 3))
    (i : ι → Spins 2 → Spins 3) (j k h : ι → Spins 2 → Axis × Axis)
    (α β : ι → Spins 2 → ℂ),
    (∀ d s, (∃ l, s l = sc) → α d s = 0 ∧ β d s = 0) ∧
    ∀ l, ∀ᵐ q ∂volume, ∀ s, x.F.wave 2 (V l) q s =
      ∑ d, ∫ y : Space3, cis (-(a l * t l) * rareSplitGap (y,q (b d) - y)) *
        fastTensorBranch (b d)
          (fastTensorKernel c cut D (j d s) (k d s) (h d s) (α d s) (β d s) (a l)⁻¹)
          (fastCubicTrial c (π d) (v l)) (i d s) (q,y)

set_option maxHeartbeats 800000 in
theorem FastTensorJoin.limit {Q : Set (Shell 3)} {G : Set (Sector 3)}
    (hc : IsCompact Q) (hG : SmoothPackets c G Q) (hδ : 0 < δ) (hR : 0 < R)
    (hp : ∀ p ∈ Q, ∀ j, ‖p j‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * R))
    (ha : Tendsto a atTop (𝓝[>] 0)) (ht : Tendsto (fun l => -(a l * t l)) atTop (cocompact ℝ))
    {v : ℕ → Sector 3} (hv : ∀ l, v l ∈ G)
    {V : ℕ → x.H.E} (hn : ∀ l, x.F.number.P {2} (V l) = V l)
    (ho : FastTensorJoin x cut D a t v V) :
    (∀ l, boundedEnergy x (4 * c.hbar * R) (V l)) ∧
      (∀ l, ∀ᵐ q ∂volume, ∀ s, x.F.wave 2 (V l) q s ≠ 0 → ∀ j, s j ≠ sc) ∧
      Tendsto V atTop (𝓝 0) := by
  obtain ⟨ι,fi,b,π,i,j,k,h,α,β,hs,hw⟩ := ho
  obtain ⟨B,hB,hg⟩ := fastCubic_trial hc hG hδ hp v hv
  obtain ⟨C,hC,hW⟩ := fastTensorKernel_price c cut D hδ hR
  let W (d : ι) (s : Spins 2) (l : ℕ) :=
    fastTensorKernel c cut D (j d s) (k d s) (h d s) (α d s) (β d s) (a l)⁻¹
  let phase (d : ι) (_ : Spins 2) (l : ℕ) (q : Shell 2) := a l * t l * ‖q (b d)‖
  have hm : ∀ d s l, Measurable (phase d s l) :=
    fun d _ _ => (measurable_pi_apply (b d)).norm.const_mul _
  refine fastTensor_fock x V hn _ ht hδ hR b i phase hm W
    (fun d s => (‖α d s‖ + ‖β d s‖) * C) (by intros; positivity)
    (fun _ _ _ => fastTensorKernel_measurable _ _ _ _ _ _ _ _ _)
    (fun _ _ _ => hW _ _ _ _ _ _) ?_ ?_ (fun d l => fastCubicTrial c (π d) (v l))
    (fun _ => B) (fun _ => hB) (fun d => (hg (π d)).1) (fun d => (hg (π d)).2.1)
    (fun d => (hg (π d)).2.2.1) (fun d => (hg (π d)).2.2.2) ?_
  · intro d s
    exact ⟨_, fastTensorKernel_limit c cut D (j d s) (k d s) (h d s) (α d s) (β d s)
      (fun l => (a l)⁻¹) (tendsto_inv_nhdsGT_zero.comp ha)⟩
  · intro d s he l p
    simp [W, fastTensorKernel, (hs d s he).1, (hs d s he).2]
  · intro l
    filter_upwards [hw l] with q hq s
    rw [hq s]
    refine Finset.sum_congr rfl fun d _ => integral_congr_ae (ae_of_all _ fun y => ?_)
    have he : -(a l * t l) * rareSplitGap (y,q (b d) - y) =
        -(a l * t l) * (‖y‖ + ‖q (b d) - y‖) + phase d s l q := by
      simp only [phase, rareSplitGap, add_sub_cancel]
      ring
    simp only [he, W]

end QG.Scalar.Scattering
