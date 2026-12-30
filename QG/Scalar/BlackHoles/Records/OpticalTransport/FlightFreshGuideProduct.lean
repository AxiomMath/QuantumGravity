import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideRows
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightGuidePhaseCoefficient

/-! Simultaneous active and tail packets on the disjoint original guide lines. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Classical InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.OldExchange

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

abbrev FlightGuideWord.Slots (w : FlightGuideWord t) := Σ u : t.Port, Fin (w.degree u)

def FlightGuideWord.slotEquiv (w : FlightGuideWord t) : Fin w.totalDegree ≃ w.Slots :=
  (Fintype.equivFinOfCardEq (by simp [FlightGuideWord.totalDegree, Fintype.card_sigma])).symm

def freshGuidePacket (A : Guides U oldModes oldCount) (active tail : t.Port → Wave)
    (w : FlightGuideWord t) (i : Fin w.totalDegree) : Packet :=
  let s := w.slotEquiv i
  insertLine (A.freshLine s.1) (if s.2.val < (w s.1).1 then active s.1 else tail s.1)

def freshGuideProduct {n : ℕ} (a : Fin n → Packet) (p : QG.Canonical.OldExchange.Sector n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, a (σ i) (p i)

theorem freshGuideProduct_perm {n : ℕ} (a : Fin n → Packet)
    (p : QG.Canonical.OldExchange.Sector n) (τ : Equiv.Perm (Fin n)) :
    freshGuideProduct a (p ∘ τ) = freshGuideProduct a p := by
  unfold freshGuideProduct
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, a ((σ * τ⁻¹) i) (p i) := by
      apply Finset.sum_congr rfl
      intro σ _
      have h := Equiv.prod_comp τ (fun i => a ((σ * τ⁻¹) i) (p i))
      change (∏ i, a (σ (τ.symm (τ i))) (p (τ i))) = _ at h
      simpa only [Equiv.symm_apply_apply, Function.comp_apply] using h
    _ = _ := Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ => ∏ i, a (σ i) (p i))

theorem freshGuideProduct_mem {I : Set ℕ} {n : ℕ} (a : Fin n → Packet)
    (ha : ∀ i, Measurable (a i)) (hL2 : ∀ i, MemLp (a i) 2 (modes I)) :
    MemLp (freshGuideProduct a) 2 (momenta I n) := by
  let : SigmaFinite (modes I) := by
    unfold modes
    infer_instance
  refine memLp_finsetSum (f := fun (σ : Equiv.Perm (Fin n))
    (p : QG.Canonical.OldExchange.Sector n) => ∏ i, a (σ i) (p i)) Finset.univ ?_
  intro σ _
  have hm : Measurable (fun p : QG.Canonical.OldExchange.Sector n => ∏ i, a (σ i) (p i)) := by
    exact Finset.measurable_prod _ fun i _ => (ha (σ i)).comp (measurable_pi_apply i)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  simpa only [momenta, norm_prod, Finset.prod_pow] using Integrable.fintype_prod
    (μ := fun _ : Fin n => modes I)
    (fun i => (memLp_two_iff_integrable_sq_norm (ha (σ i)).aestronglyMeasurable).1 (hL2 (σ i)))

private theorem freshGuideLineDegree_slot (A : Guides U oldModes oldCount) (w : FlightGuideWord t)
    (u : t.Port) (σ : Equiv.Perm (Fin w.totalDegree))
    (p : QG.Canonical.OldExchange.Sector w.totalDegree)
    (hp : ∀ i, (p i).1 = A.freshLine (w.slotEquiv (σ i)).1) :
    freshGuideLineDegree (A.freshLine u) p = w.degree u := by
  unfold freshGuideLineDegree
  rw [Finset.card_filter]
  calc
    _ = ∑ i : Fin w.totalDegree, if (w.slotEquiv (σ i)).1 = u then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hp i, A.freshLine.injective.eq_iff]
    _ = ∑ a : w.Slots, if a.1 = u then 1 else 0 :=
      Equiv.sum_comp (σ.trans w.slotEquiv) (fun a => if a.1 = u then 1 else 0)
    _ = w.degree u := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single u]
      · simp
      · intro j _ hj
        simp [hj]
      · simp

private theorem freshGuideProduct_lineSupport (A : Guides U oldModes oldCount)
    (active tail : t.Port → Wave) (w : FlightGuideWord t) (u : t.Port)
    (p : QG.Canonical.OldExchange.Sector w.totalDegree)
    (hp : freshGuideLineDegree (A.freshLine u) p ≠ w.degree u) :
    freshGuideProduct (freshGuidePacket A active tail w) p = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  by_contra hn
  apply hp
  apply freshGuideLineDegree_slot A w u σ p
  intro i
  have hi := (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i)
  by_contra he
  exact hi (by simp [freshGuidePacket, insertLine, he])

/-- Divide the sum of all ordered products by the factorial normalization
for the active and tail occupations. The row uses the original momenta
measure and is supported on the exact whole-port occupation at every port. -/
def flightFreshGuideProductWave (A : Guides U oldModes oldCount) (active tail : t.Port → Wave)
    (w : FlightGuideWord t)
    (hm : ∀ i, Measurable (freshGuidePacket A active tail w i))
    (hL2 : ∀ i, MemLp (freshGuidePacket A active tail w i) 2 (modes (range A.freshLine))) :
    FlightFreshGuideWave A w where
  wave := (Real.sqrt (w.totalDegree.factorial *
      ∏ u, (((w u).1.factorial * (w u).2.factorial : ℕ) : ℝ)) : ℂ)⁻¹ •
    freshGuideProduct (freshGuidePacket A active tail w)
  symmetric := by
    constructor
    · exact (freshGuideProduct_mem _ hm hL2).const_smul _
    · intro σ
      exact ae_of_all _ fun p => congrArg
        (fun z : ℂ => (Real.sqrt (w.totalDegree.factorial *
          ∏ u, (((w u).1.factorial * (w u).2.factorial : ℕ) : ℝ)) : ℂ)⁻¹ • z)
        (freshGuideProduct_perm _ p σ)
  lineSupport u := ae_of_all _ fun p hp => by
    rw [Pi.smul_apply, freshGuideProduct_lineSupport A active tail w u p hp, smul_zero]

end QG.Scalar.Records
