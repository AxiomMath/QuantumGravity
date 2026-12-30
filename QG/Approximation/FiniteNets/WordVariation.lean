import QG.Approximation.FiniteNets.WordBound

/-! Vary every label in an equal-time word. The tolerance paid in the Fourier norm is uniform over the whole ball and every shorter subword. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {A : Snapshot H}
    {x y : H.E} {p q n l : ℕ} {R ε C : ℝ} {K : Set Label} {u : List Pulse}

theorem Variation.change (hv : Variation D q l R C) (hx : x ∈ regularSet D.energy)
    (f : Label → Label) (a : Pulse) (ha : a.label ∈ gaugeBall l R) :
    dist (now (current D) (a.relabel f) x) (now (current D) a x) ≤
      C * dist (gauge l (f a.label)) (gauge l a.label) * grade D.energy q x := by
  cases a with
  | move z =>
    rw [Pulse.relabel,now_move,now_move]
    exact hv.move x hx _ _ ha
  | field z => exact hv.read x hx _ _

theorem WordPrices.vary (a : WordPrices D l p n)
    (hs : Preserved (current D) (regularSet D.energy)) (hR : 1 ≤ R)
    (hx : x ∈ regularSet D.energy) (he : 0 < ε) :
    ∃ δ > 0, ∀ K ⊆ gaugeBall l R, ∀ f : Label → Label,
      (∀ z ∈ K, f z ∈ gaugeBall l R) →
      (∀ z ∈ K, dist (gauge l (f z)) (gauge l z) ≤ δ) →
      ∀ w, Pack K n w → dist ((current D).act (w.map (Pulse.relabel f)) x)
        ((current D).act w x) ≤ ε := by
  induction a generalizing ε with
  | nil =>
    refine ⟨1,one_pos,fun _ _ _ _ _ w hw => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw.1),List.map_nil,dist_self]
    exact he.le
  | @cons p r n _ hc hb ih =>
    obtain ⟨C,M,hC,hM⟩ := hc R hR
    obtain ⟨q,B,_,hB,hh⟩ := hb.bound hs hR
    let J := B * grade D.energy q x
    have hJ : 0 ≤ J := mul_nonneg (zero_le_one.trans hB) (grade_nonneg ..)
    have hMh := hM.positive
    have hcost : 0 < M * (J+1) := by positivity
    have hg {u} (hu : Pack (gaugeBall l R) n u) :
        (current D).act u x ∈ graphBall D.energy (2*r) J := ⟨hs.act hx u,hh x hx u hu⟩
    obtain ⟨t,ht,hg'⟩ := grade_uniform D.positive hJ
      (mul_pos (zero_lt_one.trans_le hC.one) (zero_lt_one.trans_le hR)) r (half_pos he)
    obtain ⟨δ,hδ,hd⟩ := ih ht
    refine ⟨min δ (ε/2/(M*(J+1))),lt_min hδ (div_pos (half_pos he) hcost),
      fun K hK f hf hl w hw => ?_⟩
    cases w with
    | nil => simpa using he.le
    | cons e w =>
      have ha := hw.2 _ List.mem_cons_self
      have ht₁ := hg (hw.drop.change hf)
      have ht₂ := hg (show Pack (gaugeBall l R) n w from
        ⟨hw.drop.1,fun e hm => hK (hw.drop.2 e hm)⟩)
      have h₁ := hd K hK f hf (fun z hz => (hl z hz).trans (min_le_left ..)) w hw.drop
      have h₂ := hg' _ ht₁ _ ht₂ h₁
      have h₃ : (e.relabel f).label ∈ gaugeBall l R := by cases e <;> exact hf _ ha
      have h₄ := (step_distance (hC.step hR hs h₃) D.positive ht₁.1 ht₂.1).trans h₂
      rw [List.map_cons,Snapshot.head,Snapshot.head]
      refine (dist_triangle _ _ _).trans ((add_le_add h₄ ?_).trans_eq (add_halves _))
      apply (hM.change ht₂.1 f e (hK ha)).trans
      have hu := (le_div_iff₀' hcost).mp ((hl _ ha).trans (min_le_right ..))
      rw [mul_right_comm M _ (dist ..)] at hu
      exact (mul_le_mul_of_nonneg_left ((grade_mono D.positive ht₂.1
        (by omega : r ≤ 2*r)).trans (ht₂.2.trans (le_add_of_nonneg_right zero_le_one)))
        (by positivity)).trans hu

end QG.Approximation
