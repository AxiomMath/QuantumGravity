import QG.Cutoffs.Closure
import QG.Oscillator.Sites
import QG.Spectral.Forms

/-! The limiting vacuum before installing the infinite oscillator.
Only the empty word and an energy after a displacement enter here.
Testing against the Hermite core avoids assuming invariance of the
infinite diagonal domain under translations. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {H : Hilbert} {hbar : ℝ} {n g s : ℕ} {ι : Type} {l : Filter ι}

/-- Unsubtracted graph convergence on each polynomial input. -/
def OnPolynomials (l : Filter ι) (A : ι → ScalarModel.Oscillator H hbar g s)
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (L : CorePoly n →ₗ[ℂ] H.E) : Prop :=
  ∀ p, ∃ y : ι → H.E, (∀ᶠ i in l, Graph (A i).raw (core hh U p) (y i)) ∧
    Tendsto y l (𝓝 (L p))

namespace OnPolynomials

variable {A : ι → ScalarModel.Oscillator H hbar g s} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    {L : CorePoly n →ₗ[ℂ] H.E} {T : PartialOp H}
    (h : OnPolynomials l A hh U L) (hc : HermiteClosure hh U L T)

include h in
theorem resolvents {B : ScalarModel.Oscillator H hbar g s} (hb : HermiteClosure hh U L B.raw) :
    ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)) := by
  apply rawResolventOfCore (fun v w hg => (hb v w).mp hg)
  rintro _ ⟨p,rfl⟩
  exact h p

variable [l.NeBot] {b : ℝ} {v : H.E}

include h hc in
theorem closedLimit (hs : IsSelfAdjoint T) {x y : ι → H.E} {w : H.E}
    (hg : ∀ᶠ i in l, Graph (A i).raw (x i) (y i))
    (hx : Tendsto x l (𝓝 v)) (hy : Tendsto y l (𝓝 w)) : Graph T v w := by
  apply (hc.isCore.test hs _ _).mpr
  rintro _ ⟨p,rfl⟩ y' hy'
  rw [graphUnique hy' (hc.graph p)]
  obtain ⟨u,hu,ht⟩ := h p
  apply tendsto_nhds_unique _ (hx.inner (𝕜 := ℂ) ht)
  refine (hy.inner (𝕜 := ℂ) tendsto_const_nhds).congr' ?_
  filter_upwards [hg,hu] with i hgi hui
  exact (selfAdjointGraph (A i).selfAdjoint _ _).mp hgi _ _ hui

include h hc in
theorem lower (hb : Tendsto (fun i => (A i).bottom) l (𝓝 b)) :
    ∀ x y, Graph T x y → b * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  intro x y hg
  refine hc.isCore.lower ?_ hg
  rintro _ ⟨p,rfl⟩ y' hy'
  rw [graphUnique hy' (hc.graph p)]
  obtain ⟨u,hu,ht⟩ := h p
  apply le_of_tendsto_of_tendsto (hb.mul_const _)
    ((Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner (𝕜 := ℂ) ht))
  filter_upwards [hu] with i hi
  obtain ⟨hm,he⟩ := hi
  rw [Function.comp_apply, ← he]
  exact (A i).lower ⟨_,hm⟩

variable {r : CorePoly n} {κ Δ : ℝ}
    (ht : ∀ᶠ i in l, Trial (A i) (core hh U r) κ Δ)
    (hv : Tendsto (fun i => (A i).dyn.S.vacuum) l (𝓝 v))

include h ht hv in
/-- Read off the bottom by a quotient with denominator bounded away
from zero. Both the numerator and denominator have norm limits. -/
theorem bottom : ∃ b : ℝ, Tendsto (fun i => (A i).bottom) l (𝓝 b) := by
  let x := core hh U r
  obtain ⟨y,hy,hy'⟩ := h r
  have hd := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hv
  have hn : ⟪x,v⟫_ℂ ≠ 0 := by
    have hlo : 7/8 ≤ ‖⟪x,v⟫_ℂ‖ ^ 2 :=
      ge_of_tendsto (hd.norm.pow 2) (ht.mono fun _ hi => hi.overlap)
    intro hz
    rw [hz,norm_zero] at hlo
    norm_num at hlo
  have hu := (hy'.inner (𝕜 := ℂ) hv).div hd hn
  refine ⟨_, ((Complex.continuous_re.tendsto _).comp hu).congr' ?_⟩
  filter_upwards [ht,hy] with i hi hgi
  have he := (selfAdjointGraph (A i).selfAdjoint _ _).mp hgi _ _ (A i).attained
  rw [← Complex.coe_smul, inner_smul_right] at he
  change (⟪y i,(A i).dyn.S.vacuum⟫_ℂ / ⟪core hh U r,(A i).dyn.S.vacuum⟫_ℂ).re = _
  rw [he, mul_div_cancel_right₀ _ hi.ne, Complex.ofReal_re]

include h ht hv in
theorem orientation {B : ScalarModel.Oscillator H hbar g s} (hB : HermiteClosure hh U L B.raw)
    (he : B.dyn.S.vacuum = v) (ho : ∀ᶠ i in l, Oriented (A i).dyn (core hh U r))
    (hb : Tendsto (fun i => (A i).bottom) l (𝓝 B.bottom)) :
    Oriented B.dyn (core hh U r) := by
  have hr := h.resolvents hB
  obtain ⟨_,hg,hy⟩ := h r
  have hi := trialLimit hr ht hg hy
  have hp := projectionLimit hr hb ht hi (core hh U r)
  intro hn
  rw [he]
  apply tendsto_nhds_unique hv
  refine ((hp.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hp).congr' ?_
  exact (ht.and ho).mono fun _ h => (h.2 h.1.projectionNe).symm

end OnPolynomials
end QG.Cutoffs
