import QG.Approximation.FiniteNets.WordPrices

/-! All equal-time subwords through a given length act boundedly from a single higher graph on the full regular space. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {A : Snapshot H}
    {x y : H.E} {p q n l : ℕ} {R ε C : ℝ} {K : Set Label} {u : List Pulse}

theorem Snapshot.head (A : Snapshot H) (e : Pulse) (u : List Pulse) (x : H.E) :
    A.act (e::u) x = now A e (A.act u x) := by
  rw [show e::u = [e] ++ u from rfl,A.act_append]
  rfl

theorem Snapshot.act_sub {S : Set H.E} (hs : Preserved A S) (hx : x ∈ S) (hy : y ∈ S)
    (u : List Pulse) : A.act u x - A.act u y = A.act u (x-y) := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    rw [act,act,act,← ih]
    exact (applied_eq (graphSub (hs.ready hx e u) (hs.ready hy e u))).symm

theorem Pack.drop {e : Pulse} (h : Pack K (n+1) (e :: u)) : Pack K n u :=
  ⟨Nat.le_of_succ_le_succ h.1,fun _ hu => h.2 _ (List.mem_cons_of_mem _ hu)⟩

theorem Pack.change {T : Set Label} (h : Pack K n u) {f : Label → Label}
    (hf : ∀ z ∈ K, f z ∈ T) : Pack T n (u.map (Pulse.relabel f)) := by
  refine ⟨by rw [List.length_map]; exact h.1,?_⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  cases a <;> exact hf _ (h.2 _ ha)

def gaugeBall (l : ℕ) (R : ℝ) := {z | ‖gauge l z‖ ≤ R}

theorem Price.step (hc : Price D p q l R C) (hR : 1 ≤ R)
    (hs : Preserved (current D) (regularSet D.energy)) {e : Pulse}
    (he : e.label ∈ gaugeBall l R) : StepBound D.energy p q (C*R) (now (current D) e) :=
  ⟨fun _ hx => ⟨hs.act hx [e],hc.single hR hx e he⟩,fun _ _ => now_sub hs e⟩

theorem WordPrices.bound (a : WordPrices D l p n)
    (hs : Preserved (current D) (regularSet D.energy)) (hR : 1 ≤ R) :
    ∃ q C, p ≤ q ∧ 1 ≤ C ∧ ∀ x ∈ regularSet D.energy,
      ∀ w, Pack (gaugeBall l R) n w → grade D.energy p ((current D).act w x) ≤
        C * grade D.energy q x := by
  induction a with
  | nil =>
    refine ⟨_,1,le_rfl,le_rfl,fun x _ w hw => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw.1),Snapshot.act_nil,one_mul]
  | @cons p r n hr hc _ ih =>
    obtain ⟨C,_,hC,_⟩ := hc R hR
    obtain ⟨q,B,hq,hB,hb⟩ := ih
    have hm := one_le_mul_of_one_le_of_one_le hC.one hR
    have hm' := one_le_mul_of_one_le_of_one_le hm hB
    refine ⟨q,C*R*B,by omega,hm',fun x hx w hw => ?_⟩
    cases w with
    | nil =>
      exact (grade_mono D.positive hx (by omega : p ≤ q)).trans
        (le_mul_of_one_le_left (grade_nonneg ..) hm')
    | cons e w =>
      rw [Snapshot.head,mul_assoc (C*R)]
      exact (hC.single hR (hs.act hx w) e (hw.2 _ List.mem_cons_self)).trans
        (mul_le_mul_of_nonneg_left ((grade_mono D.positive (hs.act hx w)
          (by omega : r ≤ 2*r)).trans (hb _ hx w hw.drop)) (zero_le_one.trans hm))

end QG.Approximation
