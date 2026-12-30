import QG.Approximation.GramKernels.FullPairingStage

/-! Uniform stability of Gram tests under a small simultaneous change of all tested columns. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H F : Hilbert} {j k : ℕ} {L : LabelLists} {A : Snapshot H}
    {v : Fin k → H.E} {B : Snapshot F} {f : Fin k → F.E} {δ ε : ℝ}

theorem self_distance (x : F.E) (y : H.E) :
    dist ⟪x,x⟫_ℂ ⟪y,y⟫_ℂ = |‖x‖^2 - ‖y‖^2| := by
  simp only [dist_eq_norm_sub,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

theorem gram_room (ht : SmallTable A v L j) (he : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ {F : Hilbert} {x : SlotTest L j k → F.E},
      GramClose δ x (table A v L j) →
      (∀ i, ‖x i‖ ≤ M) ∧
      ∀ y, (∀ i, dist (y i) (x i) ≤ δ) → GramClose ε y (table A v L j) := by
  obtain ⟨b,hb,hv⟩ := column_bound ht
  let M := b+1
  have hm : 0 < M := by unfold M; positivity
  let R := 2*(M+1)*(M+1)
  have hr : 0 < R := by unfold R; positivity
  let δ := min 1 (min (ε/2) (ε/2/R))
  have hd : 0 < δ := lt_min one_pos (lt_min (half_pos he) (div_pos (half_pos he) hr))
  refine ⟨δ,M,hd,hm,?_⟩
  intro F x h
  have hx (i : SlotTest L j k) : ‖x i‖ ≤ M := by
    have ha := (h i i).trans (show δ ≤ 1 from min_le_left ..)
    rw [self_distance] at ha
    have hc : ‖table A v L j i‖ ≤ b := hv i.2 i.1.val i.1.property
    unfold M
    nlinarith [(abs_le.mp ha).2,norm_nonneg (table A v L j i)]
  refine ⟨hx,fun y hy i t => ?_⟩
  have hc (i) := Coupled.of_dist (hy i) (hx i) (show δ ≤ 1 from min_le_left ..) hm.le
  refine (dist_triangle _ _ _).trans ((add_le_add ?_
    ((h i t).trans ((min_le_right ..).trans (min_le_left ..)))).trans_eq (add_halves ε))
  rw [dist_eq_norm_sub]
  exact ((hc i).inner (hc t)).error.trans
    ((le_div_iff₀ hr).mp ((min_le_right ..).trans (min_le_right ..)))

theorem GramClose.mono {ι : Type} {x : ι → F.E} {y : ι → H.E} (h : GramClose δ x y)
    (hm : δ ≤ ε) : GramClose ε x y := fun i t => (h i t).trans hm

theorem GramClose.empty (h : GramClose δ (table B f L j) (table A v L j)) (i t) :
    dist ⟪f i,f t⟫_ℂ ⟪v i,v t⟫_ℂ ≤ δ := by
  have he : L.tested j [] := ⟨0,Nat.zero_le _,empty_pack _ _⟩
  exact h (⟨[],he⟩,i) (⟨[],he⟩,t)

end QG.Approximation
