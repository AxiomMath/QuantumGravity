import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentComparison

/-! Componentwise comparison with ordered products of hyperbolic transfer matrices. -/

noncomputable section
open Set Matrix

namespace QG.Scalar.Barriers

/-- The transfer for the constant equation `y'' = κ²y` over length `d`. -/
def hyperbolicTransfer (κ d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh (κ*d), Real.sinh (κ*d)/κ;
     κ*Real.sinh (κ*d), Real.cosh (κ*d)]

theorem hyperbolicTransfer_nonneg {κ d : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d)
    (i j : Fin 2) : 0 ≤ hyperbolicTransfer κ d i j := by
  have hs := Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le hd)
  have hc := (Real.cosh_pos (κ*d)).le
  fin_cases i <;> fin_cases j
  · exact hc
  · exact div_nonneg hs hκ.le
  · exact mul_nonneg hκ.le hs
  · exact hc

/-- Endpoint coordinates, lower rate and length, and a matrix of certified lower entries. -/
structure ForbiddenInterval where
  left : ℝ
  right : ℝ
  rate : ℝ
  length : ℝ
  transfer : Matrix (Fin 2) (Fin 2) ℝ

/-- Take the exact constant-coefficient transfer for the given rate and length. -/
def ForbiddenInterval.exact (a b κ d : ℝ) : ForbiddenInterval :=
  ⟨a, b, κ, d, hyperbolicTransfer κ d⟩

/-- Local data can use lower bounds on the rate, length and all four transfer entries. -/
structure ForbiddenInterval.TransferBounds (X : ℝ → ℝ) (c : ForbiddenInterval) : Prop where
  rate_pos : 0 < c.rate
  length_nonneg : 0 ≤ c.length
  length_le : c.length ≤ X c.right - X c.left
  entry_nonneg : ∀ i j, 0 ≤ c.transfer i j
  entry_le : ∀ i j, c.transfer i j ≤ hyperbolicTransfer c.rate c.length i j

theorem ForbiddenInterval.exact_bounds {X : ℝ → ℝ} {a b κ d : ℝ}
    (hκ : 0 < κ) (hd : 0 ≤ d) (hab : d ≤ X b - X a) :
    (ForbiddenInterval.exact a b κ d).TransferBounds X :=
  ⟨hκ, hd, hab, hyperbolicTransfer_nonneg hκ hd, fun _ _ => le_rfl⟩

/-- The list is in traversal order, so later intervals multiply on the left. -/
def forbiddenTransfer (cells : List ForbiddenInterval) : Matrix (Fin 2) (Fin 2) ℝ :=
  cells.foldr (fun c P => P * c.transfer) 1

private theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hn : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  exact hn t ht

/-- Propagating each observed state to the fixed right endpoint by the constant
equation gives two nondecreasing functions of the observation point. -/
private theorem hyperbolicTransfer_mulVec_le {q y v : ℝ → ℝ} {a b κ : ℝ}
    (hab : a ≤ b) (hκ : 0 < κ)
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (q t * y t) t)
    (hpos : ∀ t ∈ Icc a b, 0 ≤ y t) (hq : ∀ t ∈ Icc a b, κ^2 ≤ q t) :
    hyperbolicTransfer κ (b-a) *ᵥ ![y a, v a] ≤ ![y b, v b] := by
  let θ : ℝ → ℝ := fun t => κ * (b-t)
  let Y : ℝ → ℝ := fun t => Real.cosh (θ t) * y t + Real.sinh (θ t)/κ * v t
  let D : ℝ → ℝ := fun t => κ*Real.sinh (θ t) * y t + Real.cosh (θ t) * v t
  have hθ (t : ℝ) : HasDerivAt θ (-κ) t := by
    simpa only [θ, id_eq, mul_neg, mul_one] using ((hasDerivAt_id t).const_sub b).const_mul κ
  have hY (t : ℝ) : HasDerivAt Y
      (Real.sinh (θ t)/κ * ((q t-κ^2)*y t)) t := by
    convert ((hθ t).cosh.mul (hy t)).add (((hθ t).sinh.div_const κ).mul (hv t)) using 1
    field_simp [hκ.ne']
    ring
  have hD (t : ℝ) : HasDerivAt D
      (Real.cosh (θ t) * ((q t-κ^2)*y t)) t := by
    convert (((hθ t).sinh.const_mul κ).mul (hy t)).add ((hθ t).cosh.mul (hv t)) using 1
    ring
  have hqY (t : ℝ) (ht : t ∈ Ioo a b) : 0 ≤ (q t-κ^2)*y t :=
    mul_nonneg (sub_nonneg.mpr (hq t ⟨ht.1.le, ht.2.le⟩)) (hpos t ⟨ht.1.le, ht.2.le⟩)
  have hmonoY := monotoneOn_of_hasDerivAt_nonneg hY (a := a) (b := b) (fun t ht =>
    mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr
      (mul_nonneg hκ.le (sub_nonneg.mpr ht.2.le))) hκ.le) (hqY t ht))
  have hmonoD := monotoneOn_of_hasDerivAt_nonneg hD (a := a) (b := b) (fun t ht =>
    mul_nonneg (Real.cosh_pos _).le (hqY t ht))
  have hYa := hmonoY ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hDa := hmonoD ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  intro i
  fin_cases i
  · simpa [hyperbolicTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Y, θ] using hYa
  · simpa [hyperbolicTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      D, θ] using hDa

private theorem mulVec_le_of_entry_le {M N : Matrix (Fin 2) (Fin 2) ℝ}
    {u w : Fin 2 → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hMN : ∀ i j, M i j ≤ N i j)
    (hu : 0 ≤ u) (huw : u ≤ w) :
    0 ≤ M *ᵥ u ∧ M *ᵥ u ≤ N *ᵥ w := by
  constructor
  · intro i
    change 0 ≤ ∑ j : Fin 2, M i j * u j
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hM i j) (hu j))
  · intro i
    change (∑ j : Fin 2, M i j * u j) ≤ ∑ j : Fin 2, N i j * w j
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul (hMN i j) (huw j) (hu j) ((hM i j).trans (hMN i j))

/-- With gaps allowed, the ordered product applied to `(1,0)` is a lower
bound on the solution at the final point. -/
theorem forbiddenTransfer_mulVec_le {X q y v : ℝ → ℝ} {L R : ℝ}
    (hLR : L ≤ R) (cells : List ForbiddenInterval)
    (horder : cells.Pairwise (fun a b => X a.right ≤ X b.left))
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (q t * y t) t)
    (hyL : y L = 1) (hvL : v L = 0) (hq : ∀ t ∈ Icc L R, 0 ≤ q t)
    (hcells : ∀ c ∈ cells, c.TransferBounds X ∧ L ≤ X c.left ∧ X c.right ≤ R ∧
      ∀ t ∈ Icc (X c.left) (X c.right), c.rate^2 ≤ q t) :
    forbiddenTransfer cells *ᵥ ![1, 0] ≤ ![y R, v R] := by
  obtain ⟨hypos, hvmono⟩ := forbidden_nondecreasing hLR hy hv hyL hvL hq
  have hvpos (t : ℝ) (ht : t ∈ Icc L R) : 0 ≤ v t := by
    rw [← hvL]
    exact hvmono ⟨le_rfl, hLR⟩ ht ht.1
  have hymono := monotoneOn_of_hasDerivAt_nonneg hy
    (fun t (ht : t ∈ Ioo L R) => hvpos t ⟨ht.1.le, ht.2.le⟩)
  let state : ℝ → Fin 2 → ℝ := fun t => ![y t, v t]
  have hmono : MonotoneOn state (Icc L R) := by
    intro a ha b hb hab i
    fin_cases i
    · exact hymono ha hb hab
    · exact hvmono ha hb hab
  have hstep (c : ForbiddenInterval) (hb : c.TransferBounds X)
      (hL : L ≤ X c.left) (hR : X c.right ≤ R)
      (hc : ∀ t ∈ Icc (X c.left) (X c.right), c.rate^2 ≤ q t) :
      hyperbolicTransfer c.rate c.length *ᵥ state (X c.left) ≤ state (X c.right) := by
    have hmid : X c.left + c.length ≤ X c.right := by linarith [hb.length_le]
    have hleft : X c.left ≤ X c.left + c.length := le_add_of_nonneg_right hb.length_nonneg
    have h := hyperbolicTransfer_mulVec_le hleft hb.rate_pos hy hv
      (fun t ht => zero_le_one.trans (hypos t ⟨hL.trans ht.1, ht.2.trans (hmid.trans hR)⟩))
      (fun t ht => hc t ⟨ht.1, ht.2.trans hmid⟩)
    have he : X c.left + c.length - X c.left = c.length := by ring
    rw [he] at h
    exact h.trans (hmono ⟨hL.trans hleft, hmid.trans hR⟩
      ⟨hL.trans (hleft.trans hmid), hR⟩ hmid)
  have hprod (cs : List ForbiddenInterval) {a : ℝ} {u : Fin 2 → ℝ}
      (ha : a ∈ Icc L R) (hu : 0 ≤ u) (hau : u ≤ state a)
      (ha_cs : ∀ c ∈ cs, a ≤ X c.left)
      (horder_cs : cs.Pairwise (fun c d => X c.right ≤ X d.left))
      (hcs : ∀ c ∈ cs, c.TransferBounds X ∧ L ≤ X c.left ∧ X c.right ≤ R ∧
        ∀ t ∈ Icc (X c.left) (X c.right), c.rate^2 ≤ q t) :
      forbiddenTransfer cs *ᵥ u ≤ state R := by
    induction cs generalizing a u with
    | nil =>
      simpa [forbiddenTransfer] using hau.trans (hmono ha ⟨hLR, le_rfl⟩ ha.2)
    | cons c cs ih =>
      obtain ⟨hc, hLa, hbR, hq_c⟩ := hcs c List.mem_cons_self
      have hab : X c.left ≤ X c.right := sub_nonneg.mp (hc.length_nonneg.trans hc.length_le)
      have hleft : X c.left ∈ Icc L R := ⟨hLa, hab.trans hbR⟩
      have hright : X c.right ∈ Icc L R := ⟨hLa.trans hab, hbR⟩
      obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp horder_cs
      have hu_left := hau.trans (hmono ha hleft (ha_cs c List.mem_cons_self))
      obtain ⟨hCu, hC_le⟩ := mulVec_le_of_entry_le hc.entry_nonneg hc.entry_le hu hu_left
      have hCu_right := hC_le.trans (hstep c hc hLa hbR hq_c)
      have htail := ih hright hCu hCu_right hfirst hrest
        (fun d hd => hcs d (List.mem_cons_of_mem c hd))
      simpa only [forbiddenTransfer, List.foldr_cons, Matrix.mulVec_mulVec] using htail
  have hinit : state L = ![1, 0] := by simp [state, hyL, hvL]
  refine hprod cells ⟨le_rfl, hLR⟩ ?_ hinit.ge
    (fun c hc => (hcells c hc).2.1) horder hcells
  intro i
  fin_cases i <;> simp

end QG.Scalar.Barriers
