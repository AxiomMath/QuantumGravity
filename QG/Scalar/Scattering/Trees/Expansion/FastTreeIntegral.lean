import QG.Scalar.Scattering.Trees.Expansion.FastTreeArrows
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDates

/-! Weak decay for all separated three-cubic trees, retaining all
shell cuts until after the external packets have been chosen. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

namespace FastTreeLayout
variable (L : FastTreeLayout) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (s : Spins 7) (X Y Z : FastTreeArrow)
    (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3))

/-- The Cartesian half densities are attached to external edges only. -/
def amplitude (j : ℕ) (a : ℝ) (u : Sector 2) (v : Sector 3) (k : Shell 4) : ℂ :=
  L.product c cut D s X Y Z j a k *
    fastCubicTrial c σ u (fastTreePacket L.neg L.input k) (s ∘ L.input) *
    conj (fastCubicTrial c τ v (fastTreePacket L.neg L.output k) (s ∘ L.output))

def phase (C : Finset (Fin 7)) (r r' : ℝ) (k : Shell 4) : ℂ :=
  cis (r * (fastTreeEnergy C k - fastTreeEnergy L.incoming k) -
    r' * (fastTreeEnergy C k - fastTreeEnergy L.outgoing k))

variable {L s} {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)}
    {G : Set (Sector 3)} {a : ℕ → ℝ} {t : ℕ → Dates}

theorem Fits.amplitude (h : L.Fits s) (ha : Tendsto a atTop (𝓝[>] 0))
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    {u : ℕ → Sector 2} {v : ℕ → Sector 3} (hu : ∀ j, u j ∈ F) (hv : ∀ j, v j ∈ G) :
    let q := fun j => L.amplitude c cut D s X Y Z σ τ j (a j) (u j) (v j)
    FastTreeMoving q ∧ ∃ M, Integrable M ∧ ∀ j, ∀ᵐ k ∂volume, ‖q j k‖ ≤ M k := by
  intro q
  obtain ⟨δ,hδ,R,hR,hP,hQ⟩ := fastCubic_annulus c hard
  let U := fun j k => fastCubicTrial c σ (u j) (fastTreePacket L.neg L.input k) (s ∘ L.input)
  let V := fun j k => fastCubicTrial c τ (v j) (fastTreePacket L.neg L.output k) (s ∘ L.output)
  obtain ⟨hU,⟨B,hB,hb⟩,hs⟩ := FastTreeMoving.trial hard.1 hF hδ hP u hu σ
    (fastTreePacket_measurable L.neg L.input) (s ∘ L.input)
  obtain ⟨hV,⟨B',hB',hb'⟩,hs'⟩ := FastTreeMoving.trial hard.2.1 hG hδ hQ v hv τ
    (fastTreePacket_measurable L.neg L.output) (s ∘ L.output)
  have hm : FastTreeMoving q := ((h.moving c cut D X Y Z ha).mul hU).mul hV.star
  obtain ⟨A,hA,hp⟩ := h.bound c cut D X Y Z hδ hR
  let M := (Metric.closedBall (0 : Shell 4) (2*R)).indicator (fun k => A * fastTree_envelope k)
  have hi : Integrable M :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((fastTree_envelope_integrable (isCompact_closedBall 0 (2*R))).const_mul A)
  refine ⟨hm,fun k => M k * B * B',(hi.mul_const B).mul_const B',fun j => ?_⟩
  filter_upwards [hp j (a j)] with k hk
  have hn : 0 ≤ M k := by
    apply Set.indicator_nonneg
    intro p _
    dsimp only [fastTree_envelope]
    positivity
  change ‖L.product c cut D s X Y Z j (a j) k * U j k * conj (V j k)‖ ≤ _
  by_cases hx : U j k = 0
  · rw [hx,mul_zero,zero_mul,norm_zero]
    positivity
  by_cases hy : V j k = 0
  · rw [hy,map_zero,mul_zero,norm_zero]
    positivity
  have hprod := hk (hs j k hx) (hs' j k hy)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul (mul_le_mul hprod (hb j k) (norm_nonneg _) hn)
    (hb' j k) (norm_nonneg _) (mul_nonneg hn hB.le)

/-- Each choice of the three physical arrows vanishes, on every
intermediate occupation cut, with either assignment of the dates. -/
theorem Fits.limit (h : L.Fits s) (ht : fastDates a t) (out : Bool) (C : Finset (Fin 7))
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    {u : ℕ → Sector 2} {v : ℕ → Sector 3} (hu : ∀ j, u j ∈ F) (hv : ∀ j, v j ∈ G) :
    let r := fun j => a j * (if out then (t j).outgoing else (t j).incoming)
    let r' := fun j => a j * (if out then (t j).incoming else (t j).outgoing)
    Tendsto (fun j => ∫ k, L.phase C (r j) (r' j) k *
      L.amplitude c cut D s X Y Z σ τ j (a j) (u j) (v j) k) atTop (𝓝 0) := by
  obtain ⟨hm,M,hM,hbound⟩ := h.amplitude c cut D X Y Z σ τ ht.1 hard hF hG hu hv
  exact fastTree_dates ht out L.incoming L.outgoing C (h.cover 2 le_rfl) _
    hm.measurable hM hbound hm.subseq

end FastTreeLayout

end QG.Scalar.Scattering
