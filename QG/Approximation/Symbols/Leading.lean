import QG.Approximation.Symbols.Identify

/-! Place at most two designated powers on horizontal slots. The two balancing slots exist uniformly even when some species or both powers are absent. -/

noncomputable section
open Set Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {n g s a b d e : ℕ} {D : Direction} {x y : ℝ}

theorem two_spares (hn : 5 ≤ n) (i j : Fin n) :
    ∃ u v : Fin n, u ≠ v ∧ i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v := by
  let s : Finset (Fin n) := {i,j}
  have h : s.card ≤ 2 := by
    simpa only [s,Finset.card_singleton] using card_insert_le i ({j} : Finset (Fin n))
  have hu : s.card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,_,hu'⟩ := exists_mem_notMem_of_card_lt_card hu
  have hv : (insert u s).card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact (card_insert_le u s).trans_lt (by omega)
  obtain ⟨v,_,hv'⟩ := exists_mem_notMem_of_card_lt_card hv
  simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at hu' hv'
  exact ⟨u,v,Ne.symm hv'.1,Ne.symm hu'.1,Ne.symm hv'.2.1,Ne.symm hu'.2,Ne.symm hv'.2.2⟩

def slopeOf (x y : ℝ) (j : SourceTensor) := if scalarField j then y else x

def degreesAt (i j : Fin n) (d e : ℕ) (k : Fin n) :=
  (if k = i then d else 0) + (if k = j then e else 0)

theorem powers_at (i j : Fin n) (d e : ℕ) (u : Fin n → ℝ) :
    ∏ k, u k ^ degreesAt i j d e k = u i ^ d * u j ^ e := by
  have he (k i : Fin n) (m : ℕ) : u k ^ (if k = i then m else 0) =
      if k = i then u k ^ m else 1 := by split <;> simp
  simp only [degreesAt,pow_add,he,prod_mul_distrib]
  rw [prod_ite_eq',prod_ite_eq',ite_eq_left (Finset.mem_univ _),ite_eq_left (Finset.mem_univ _)]

theorem reading_tensor (j : SourceTensor) (t : 0 < d → scalarField j = false) (θ : Box a b) :
    (directional D.flow (fieldBox a b j) (slopeOf x y j) (fieldShape j θ))^d =
      (directional D.flow a x θ.1)^d := by
  by_cases hd : d = 0
  · rw [hd,pow_zero,pow_zero]
  have he := t (Nat.pos_of_ne_zero hd)
  cases j <;> simp_all [slopeOf,scalarField,fieldBox,fieldShape] <;> rfl

theorem reading_scalar (j : SourceTensor) (t : 0 < e → scalarField j = true) (θ : Box a b) :
    (directional D.flow (fieldBox a b j) (slopeOf x y j) (fieldShape j θ))^e =
      (directional D.flow b y θ.2)^e := by
  by_cases he : e = 0
  · rw [he,pow_zero,pow_zero]
  have hs := t (Nat.pos_of_ne_zero he)
  cases j <;> simp_all [slopeOf,scalarField,fieldBox,fieldShape] <;> rfl

theorem designation (hn : 5 ≤ n) (z : Grid n g s) {q : Bool}
    (h : 0 < d → present z q) :
    ∃ i, 0 < d → scalarField (z i).field = q := by
  by_cases hd : 0 < d
  · obtain ⟨i,hi⟩ := h hd
    exact ⟨i,fun _ => hi⟩
  exact ⟨⟨0,by omega⟩,fun ht => (hd ht).elim⟩

theorem arrange (hD : D.pole = axis 0) (hn : 5 ≤ n) (z : Grid n g s)
    (hd : 0 < d → present z false) (he : 0 < e → present z true)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ P : Arrangement a b n, P.represents D z
      (separated (directional D.flow a x ^ d) (directional D.flow b y ^ e)) := by
  obtain ⟨i,hi⟩ := designation hn z hd
  obtain ⟨j,hj⟩ := designation hn z he
  obtain ⟨r,t,hrt,hir,hit,hjr,hjt⟩ := two_spares hn i j
  have hs (k : Fin n) : slopeOf x y (z k).field ∈ Ioo (0:ℝ) 1 := by
    unfold slopeOf
    split <;> assumption
  let P : Polygon n (2*outerSpan a b) :=
    ⟨mul_pos zero_lt_two (zero_lt_one.trans_le (outerSpan_ge _ _)),r,t,i,hrt,hir,hit,
      fun k => slopeOf x y (z k).field,hs⟩
  have ha (k : Fin n) (hk : P.small k) :
      angle D.flow (NormedSpace.normalize (P.points k)) = slopeOf x y (z k).field := by
    rw [P.points_small hk]
    exact horizontal_angle hD (hs k) (Polygon.radius_pos P.positive _)
  refine ⟨arranged P (degreesAt i j d e),fun θ => ?_⟩
  change _ = ∏ k, reading D (z k).field (P.points k) θ ^ degreesAt i j d e k
  rw [powers_at,reading,reading,ha i ⟨hir,hit⟩,ha j ⟨hjr,hjt⟩,reading_tensor _ hi,reading_scalar _ hj,
    separated_apply,ContinuousMap.pow_apply,ContinuousMap.pow_apply]

theorem localizers (hD : D.pole = axis 0) (c : Constants) : Localizers D c := by
  rintro d g s a b hn _ ⟨z,hz,r,t,hr,ht,x,hx,y,hy,rfl⟩ ε hε A
  obtain ⟨P,hP⟩ := arrange (a := a) (b := b) hD hn z hr ht hx hy
  exact P.isolated D c A z hz hP hε

theorem leading_lists (c : Constants) (w : Prices) :
    ∃ (p : Modes) (P : WeightedAxes), LeadingTests P.direction c w p ∧
      ∀ g s, P.modes.span g s = p.span g s := by
  obtain ⟨D,hD⟩ := axis_direction
  obtain ⟨u,hu⟩ := localized_axes
  obtain ⟨p,P,h,rfl,hs⟩ := (localizers hD c).axes w hu
  exact ⟨p,P,h,hs⟩

end QG.Approximation
