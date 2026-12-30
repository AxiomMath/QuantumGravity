import QG.Scalar.Scattering.Trees.Expansion.DatedBareEnd

/-! Separate the empty-slot terms from the terms with one inverse
residue correction. The latter use exactly the free or first coefficient
at a new ordered label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n k : ℕ} {j : Fin n → MarkKind} {Γ : Fin 2 → Spectrum x.H} {L r : ℝ}

open Finset

namespace DatedFlightColumns

def cubic (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (t : ℝ) (u : Sector n) (k : ℕ) : x.H.E :=
  ∑ e ∈ DatedPath.layer n k with e.slots = ∅, e.column D Γ P t u

private theorem slots_empty (hk : k ≤ 1) {e : DatedPath n} (he : e ∈ DatedPath.layer n k) :
    e.slots = ∅ := by
  have hw := ((DatedPath.mem_layer e).mp he).2
  unfold DatedPath.weight at hw
  exact card_eq_zero.mp (by omega)

theorem cubic_low (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (t : ℝ) (u : Sector n) (hk : k ≤ 1) :
    D.cubic Γ P t u k = D.coefficient Γ P t u k := by
  unfold cubic coefficient
  rw [filter_true_of_mem (fun _ he => slots_empty hk he)]

theorem coefficient_residue (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u))
    (v : Finset (Fin n) → Sector n) (hv : ∀ J, Ordered (cartesian c (v J)))
    (he : ∀ J, cartesian c (P.forward.act (v J)) =ᵐ[volume] cartesian c ((P.piece J).act u))
    (hk : k ≤ 1) :
    D.coefficient Γ P t u (k+2) = D.cubic Γ P t u (k+2) +
      ∑ J : Finset (Fin n) with J.card = 1, D.coefficient Γ P t (v J) k := by
  let G := fun e : DatedPath n => e.column D Γ P t u
  let I := (DatedPath.layer n (k+2)).filter fun e => ¬ e.slots = ∅
  have hI (e : DatedPath n) (he : e ∈ I) : e.slots ∈
      (univ.filter fun J : Finset (Fin n) => J.card = 1) := by
    obtain ⟨hmem,hn⟩ := mem_filter.mp he
    have hw := ((DatedPath.mem_layer e).mp hmem).2
    unfold DatedPath.weight at hw
    rw [← card_eq_zero] at hn
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hs : ∑ e ∈ I, G e =
      ∑ J : Finset (Fin n) with J.card = 1, D.coefficient Γ P t (v J) k := by
    rw [← sum_fiberwise_of_maps_to hI G]
    refine sum_congr rfl fun J hJ => ?_
    have hcard := (mem_filter.mp hJ).2
    symm
    refine sum_bij (fun e _ => { e with slots := J }) ?_ ?_ ?_ ?_
    · intro e he'
      obtain ⟨hs,hw⟩ := (DatedPath.mem_layer e).mp he'
      rw [DatedPath.weight,slots_empty hk he',Finset.card_empty,mul_zero,add_zero] at hw
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(DatedPath.mem_layer _).mpr ⟨hs,?_⟩,?_⟩,rfl⟩
      · change e.cubics + 2*J.card = k+2
        rw [hw,hcard,mul_one]
      · exact fun h => by
          change J = ∅ at h
          rw [h,Finset.card_empty] at hcard
          contradiction
    · intro e he' f hf' hef
      have he₀ := slots_empty hk he'
      have hf₀ := slots_empty hk hf'
      cases e
      cases f
      simp_all only [DatedPath.mk.injEq,and_true]
    · intro e hmem
      obtain ⟨hi,heJ⟩ := mem_filter.mp hmem
      obtain ⟨hs,hw⟩ := (DatedPath.mem_layer e).mp (mem_filter.mp hi).1
      rw [DatedPath.weight,heJ,hcard,mul_one] at hw
      refine ⟨{ e with slots := ∅ },(DatedPath.mem_layer _).mpr ⟨hs,?_⟩,by rw [← heJ]⟩
      change e.cubics + 2*(∅ : Finset (Fin n)).card = k
      rw [Finset.card_empty,mul_zero,add_zero]
      exact Nat.add_right_cancel hw
    · intro e he'
      dsimp only [G,DatedPath.column]
      rw [slots_empty hk he']
      unfold row
      rw [D.congr e.shear t ((P.piece ∅).ordered _ (hv J)) ((P.piece J).ordered _ hu) (he J)]
  exact (sum_filter_add_sum_filter_not (DatedPath.layer n (k+2)) (fun e => e.slots = ∅) G).symm.trans
    (congrArg (D.cubic Γ P t u (k+2) + ·) hs)

def cubicEnd (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (Y : DatedResidueFamily z n L r) (i : EndKind n)
    (t : ℝ) (u : Sector n) : ℕ → x.H.E :=
  match i with
  | some j => (D j).cubic Γ (Y j) t u
  | none => bareCoefficient D Γ Y none t u

end DatedFlightColumns

end QG.Scalar.Scattering
