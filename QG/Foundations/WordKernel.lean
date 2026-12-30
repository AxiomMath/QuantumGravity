import QG.Foundations.ScalarGram

/- The input to the bounded reconstruction consists of actual vectors and unitary actions
at each cutoff. Only scalar data pass to the limit. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG

inductive Letter (Z : Type*) where
  | disp (z : Z)
  | wait (t : ℝ)

open Letter

abbrev Word (Z : Type*) := List (Letter Z)

instance negLetter {Z : Type*} [Neg Z] : Neg (Letter Z) where
  neg
    | disp z => disp (-z)
    | wait t => wait (-t)

/-- The sign corresponds to a complex inner product linear in the second slot. -/
def phase (hbar s : ℝ) : ℂ := Complex.exp (-Complex.I * s / (2 * (hbar : ℂ)))

theorem continuous_phase (hbar : ℝ) : Continuous (phase hbar) := by
  unfold phase
  fun_prop

/-- Bounded data required of each finite system. The skew form at this stage
    is evaluated on the projected labels. -/
structure System (Z E : Type*) [AddCommGroup Z] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (hbar : ℝ) where
  hbar_pos : 0 < hbar
  vacuum : E
  normalized : ⟪vacuum, vacuum⟫_ℂ = 1
  act : Letter Z → (E ≃ₗᵢ[ℂ] E)
  cancel : ∀ l v, act l (act (-l) v) = v
  stationary : ∀ t, act (.wait t) vacuum = vacuum
  wait_add : ∀ s t v, act (.wait s) (act (.wait t) v) = act (.wait (s + t)) v
  sigma : Z → Z → ℝ
  weyl : ∀ z w v, act (.disp z) (act (.disp w) v) =
    phase hbar (sigma z w) • act (.disp (z + w)) v

variable {Z : Type*} [AddCommGroup Z] {hbar : ℝ}

namespace System

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S : System Z H hbar)

def column : Word Z → H
  | [] => S.vacuum
  | l :: w => S.act l (column w)

end System

variable {ι : Type*} {l : Filter ι}
    {E : ι → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    {S : ∀ a, System Z (E a) hbar}

/-- Only the pointwise consequence of K1 and convergence of projected skew
    pairings are needed for the algebraic relations. -/
structure GramLimit (S : ∀ a, System Z (E a) hbar) (l : Filter ι) where
  k : Matrix (Word Z) (Word Z) ℂ
  convergence : ∀ u v, Tendsto (fun a => ⟪(S a).column u, (S a).column v⟫_ℂ) l (𝓝 (k u v))
  sigma : Z → Z → ℝ
  pairing : ∀ z w, Tendsto (fun a => (S a).sigma z w) l (𝓝 (sigma z w))

namespace GramLimit

variable (L : GramLimit S l) [l.NeBot]

def kernel : Kernel (Word Z) :=
  ⟨L.k, limit_positive (fun a => (S a).column) L.convergence⟩

abbrev Space := L.kernel.Space
abbrev col := L.kernel.vector

theorem gram (u v : Word Z) : ⟪L.col u, L.col v⟫_ℂ = L.k u v :=
  L.kernel.inner_vector u v

theorem normalized : ⟪L.col [], L.col []⟫_ℂ = 1 := by
  rw [gram]
  refine tendsto_nhds_unique (L.convergence [] []) ?_
  simp only [System.column, System.normalized]
  exact tendsto_const_nhds

theorem invariant (b : Letter Z) (u v : Word Z) : L.k (b :: u) (b :: v) = L.k u v := by
  refine tendsto_nhds_unique (L.convergence _ _) ?_
  simp only [System.column, LinearIsometryEquiv.inner_map_map]
  exact L.convergence u v

theorem cancel (b : Letter Z) (u v : Word Z) : L.k u (b :: -b :: v) = L.k u v := by
  refine tendsto_nhds_unique (L.convergence _ _) ?_
  simp only [System.column, System.cancel]
  exact L.convergence u v

/-- Prefix as a unitary on the completed quotient. Its inverse is realized
    by the opposite letter. No bijectivity of list cons is assumed. -/
def act (b : Letter Z) : L.Space ≃ₗᵢ[ℂ] L.Space :=
  L.kernel.unitary (List.cons b) (L.invariant b) (List.cons (-b)) (L.cancel b)

@[simp] theorem act_col (b : Letter Z) (w : Word Z) :
    L.act b (L.col w) = L.col (b :: w) :=
  L.kernel.unitary_vector _ _ _ _ w

theorem undo (b : Letter Z) (x : L.Space) : L.act b (L.act (-b) x) = x := by
  refine L.kernel.induction (P := fun y => L.act b (L.act (-b) y) = y)
    (isClosed_eq (by fun_prop) continuous_id) (by simp) ?_ ?_ x
  · intro v w hv hw
    simp only [map_add, hv, hw]
  · intro a w
    simp only [map_smul, act_col]
    congr 1
    apply L.kernel.eq_of_inner_vector
    intro i
    rw [L.gram, L.gram, cancel]

/-- Transport a phased equality on every suffix, keeping the coefficient on
    the right of the inner product so that its phase is preserved. -/
theorem column_relation (u v : Word Z) {c : ι → ℂ} {d : ℂ} (hc : Tendsto c l (𝓝 d))
    (h : ∀ a, (S a).column u = c a • (S a).column v) :
    L.col u = d • L.col v := by
  apply L.kernel.eq_of_inner_vector
  intro i
  rw [inner_smul_right, L.gram, L.gram]
  refine tendsto_nhds_unique (L.convergence i u) ?_
  simp only [h, inner_smul_right]
  exact hc.mul (L.convergence i v)

theorem stationary (t : ℝ) : L.act (wait t) (L.col []) = L.col [] := by
  rw [act_col]
  simpa using L.column_relation [wait t] [] (tendsto_const_nhds (x := (1 : ℂ)))
    (by simp [System.column, System.stationary])

theorem wait_add (s t : ℝ) (x : L.Space) :
    L.act (wait s) (L.act (wait t) x) = L.act (wait (s + t)) x := by
  refine L.kernel.induction
    (P := fun y => L.act (wait s) (L.act (wait t) y) = L.act (wait (s + t)) y)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_ ?_ x
  · intro v w hv hw
    simp only [map_add, hv, hw]
  · intro a w
    simp only [map_smul, act_col]
    congr 1
    simpa using L.column_relation (wait s :: wait t :: w) (wait (s + t) :: w)
      (tendsto_const_nhds (x := (1 : ℂ))) (by simp [System.column, System.wait_add])

theorem weyl (z w : Z) (x : L.Space) :
    L.act (disp z) (L.act (disp w) x) =
      phase hbar (L.sigma z w) • L.act (disp (z + w)) x := by
  refine L.kernel.induction
    (P := fun y => L.act (disp z) (L.act (disp w) y) =
      phase hbar (L.sigma z w) • L.act (disp (z + w)) y)
    (isClosed_eq ((L.act (disp z)).continuous.comp (L.act (disp w)).continuous)
      ((L.act (disp (z + w))).continuous.const_smul (phase hbar (L.sigma z w))))
    (by simp) ?_ ?_ x
  · intro v u hv hu
    simp only [map_add, hv, hu, smul_add]
  · intro a u
    have hc : Tendsto (fun a => phase hbar ((S a).sigma z w)) l (𝓝 (phase hbar (L.sigma z w))) :=
      ((continuous_phase hbar).tendsto _).comp (L.pairing z w)
    have hc' := L.column_relation (disp z :: disp w :: u) (disp (z + w) :: u)
      hc (fun i => (S i).weyl z w ((S i).column u))
    simp only [map_smul, act_col, hc', smul_comm a (phase hbar _)]

/-- Apply to continuous paths of wait or displacement labels. The kernel
    hypothesis follows by fixing the suffix in K1 pattern continuity. -/
theorem strongly_continuous {T : Type*} [TopologicalSpace T] (b : T → Letter Z)
    (hk : ∀ w t, Continuous fun s => L.k (b s :: w) (b t :: w)) (x : L.Space) :
    Continuous fun s => L.act (b s) x :=
  L.kernel.continuous_orbit (fun s => List.cons (b s)) (fun s => L.act (b s))
    (fun s => L.act_col (b s)) hk x

end GramLimit
end QG
