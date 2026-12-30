import QG.Scalar.Geometry.Spacetime.CausalClockControl

/-! Uniform clock shifts preserve finite causal chains with endpoints in
a common compact prism. -/

noncomputable section
open Set Metric Filter

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- A causal chain with bounded initial position and dates stays in the
same spatial ball enlarged by its maximum travel. A shift of size `ρ`
therefore stays in one fixed prism for the entire chain. -/
theorem reaches_of_clock_displacement {A : Wait} {a b ρ R C L κ : ℝ} {o : Space3}
    (hρ : 0 ≤ ρ) (hC0 : 0 ≤ C) (hC : C ≤ 9) (hL : 0 ≤ L)
    (hSpeed : CausalSpeedBound A C) (hVert : VerticalCausality A)
    (hMixed : VerticalConeMargin A C κ)
    (hT : Icc (a-ρ) (b+ρ) ⊆ A.times)
    (hMod : ∀ p ∈ (Icc (a-ρ) (b+ρ) ×ˢ closedBall o (R+C*(b-a)) : Set Four),
      ∀ q ∈ (Icc (a-ρ) (b+ρ) ×ˢ closedBall o (R+C*(b-a)) : Set Four),
        ∀ i j, |A.metric p i j - A.metric q i j| ≤ L * dist p q)
    {δ ν : ℝ → ℝ} (hδ : ContDiff ℝ 1 δ) (hDer : ∀ s, HasDerivAt δ (ν s) s)
    (hPrice : ∀ s ∈ Icc a b, |δ s| ≤ ρ ∧ 0 ≤ ν s ∧ (1296*L) * |δ s| ≤ κ * ν s)
    {p q : Four} (hp : p.1 ∈ Icc a b) (hBall : p.2 ∈ closedBall o R)
    (hq : q.1 ∈ Icc a b) (hReach : Reaches A.metric A.times p q) :
    Reaches A.metric A.times (displaceCausalClock δ p) (displaceCausalClock δ q) := by
  let K : Set Four := Icc (a-ρ) (b+ρ) ×ˢ closedBall o (R+C*(b-a))
  have hK : K ⊆ A.times ×ˢ univ := fun _ h => ⟨hT h.1,mem_univ _⟩
  have hPos {z : Four} (hz : z.1 ∈ Icc a b) (hR : Reaches A.metric A.times p z) :
      z.2 ∈ closedBall o (R+C*(b-a)) := by
    have hBound := (reaches_of_speed_bound hSpeed hR).2
    have hDate : z.1 - p.1 ≤ b-a := sub_le_sub hz.2 hp.1
    calc
      dist z.2 o ≤ dist z.2 p.2 + dist p.2 o := dist_triangle _ _ _
      _ ≤ C * (z.1-p.1) + R := add_le_add (by simpa only [dist_eq_norm] using hBound) hBall
      _ ≤ R+C*(b-a) := by linarith only [mul_le_mul_of_nonneg_left hDate hC0]
  induction hReach with
  | refl => exact .refl
  | @tail q u hPrefix hEdge ih =>
    obtain ⟨f,hf0,hf1,hf,hCone⟩ := hEdge
    have hqD : q.1 ∈ Icc a b := ⟨hp.1.trans (reaches_of_speed_bound hSpeed hPrefix).1,
      (reaches_of_speed_bound hSpeed (.single ⟨f,hf0,hf1,hf,hCone⟩)).1.trans hq.2⟩
    have hWithin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (f t).1 ∈ Icc a b ∧
        Reaches A.metric A.times p (f t) := by
      have hHead : causalPiece A.metric A.times q (f t) :=
        hf0 ▸ causalPiece_subinterval hf hCone le_rfl ht.2 ht.1
      have hTail : causalPiece A.metric A.times (f t) u :=
        hf1 ▸ causalPiece_subinterval hf hCone ht.1 le_rfl ht.2
      exact ⟨⟨hqD.1.trans (reaches_of_speed_bound hSpeed (.single hHead)).1,
        (reaches_of_speed_bound hSpeed (.single hTail)).1.trans hq.2⟩,hPrefix.tail hHead⟩
    have hTrace (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        f t ∈ K ∧ displaceCausalClock δ (f t) ∈ K ∧
          0 ≤ (deriv f t).1 ∧ metricPair (A.metric (f t)) (deriv f t) (deriv f t) ≤ 0 := by
      obtain ⟨htD,hRt⟩ := hWithin ht
      have hB := hPos htD hRt
      have hs := abs_le.mp (hPrice _ htD).1
      refine ⟨⟨⟨by linarith only [htD.1,hρ],by linarith only [htD.2,hρ]⟩,hB⟩,
        ⟨?_,hB⟩,(hCone t ht).2⟩
      change a-ρ ≤ (f t).1 + δ (f t).1 ∧ (f t).1 + δ (f t).1 ≤ b+ρ
      exact ⟨by linarith only [htD.1,hs.1],by linarith only [htD.2,hs.2]⟩
    have hMapped := causalPiece_of_clock_displacement hC hL hSpeed hVert hMixed hK hMod hf hδ hDer
      hTrace (fun t ht => (hPrice _ (hWithin ht).1).2)
    rw [hf0,hf1] at hMapped
    exact (ih hqD).tail hMapped

/-- A increasing exponential positive shift, or a decreasing-magnitude
negative shift, pays the same normalized clock budget throughout a fixed
date interval. The shifts are nonzero at both endpoints. -/
theorem exists_signed_clock_displacement {a b ε L κ : ℝ} (hε : 0 < ε)
    (hL : 0 ≤ L) (hκ : 0 < κ) (later : Bool) :
    ∃ δ ν : ℝ → ℝ, ContDiff ℝ 1 δ ∧ (∀ s, HasDerivAt δ (ν s) s) ∧
      (∀ s, if later then 0 < δ s else δ s < 0) ∧
      ∀ s ∈ Icc a b, |δ s| ≤ ε ∧ 0 ≤ ν s ∧ L * |δ s| ≤ κ * ν s := by
  let μ := L/κ
  have hμ : 0 ≤ μ := div_nonneg hL hκ.le
  have he : κ * μ = L := by
    dsimp [μ]
    field_simp
  cases later with
  | true =>
    let δ (s : ℝ) := ε * Real.exp (μ*(s-b))
    let ν (s : ℝ) := μ * δ s
    have hδ (s : ℝ) : 0 < δ s := mul_pos hε (Real.exp_pos _)
    refine ⟨δ,ν,by dsimp [δ]; fun_prop,?_,hδ,fun s hs => ?_⟩
    · intro s
      have hLin : HasDerivAt (fun t => μ*(t-b)) μ s := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const b).const_mul μ
      simpa only [δ,ν,mul_left_comm,mul_comm,mul_assoc] using hLin.exp.const_mul ε
    · have hExp : Real.exp (μ*(s-b)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hs.2))
      rw [abs_of_pos (hδ s)]
      exact ⟨by simpa only [δ,mul_one] using mul_le_mul_of_nonneg_left hExp hε.le,
        mul_nonneg hμ (hδ s).le,le_of_eq (calc
          L * δ s = (κ * μ) * δ s := by rw [he]
          _ = κ * ν s := mul_assoc _ _ _)⟩
  | false =>
    let D (s : ℝ) := ε * Real.exp (μ*(a-s))
    let δ (s : ℝ) := -D s
    let ν (s : ℝ) := μ * D s
    have hD (s : ℝ) : 0 < D s := mul_pos hε (Real.exp_pos _)
    refine ⟨δ,ν,by dsimp [δ,D]; fun_prop,?_,fun s => neg_neg_of_pos (hD s),fun s hs => ?_⟩
    · intro s
      have hLin : HasDerivAt (fun t => μ*(a-t)) (-μ) s := by
        simpa only [id_eq,mul_neg,mul_one] using ((hasDerivAt_id s).const_sub a).const_mul μ
      have hB : HasDerivAt D (-(μ * D s)) s := by
        simpa only [D,mul_neg,neg_mul,mul_left_comm,mul_comm,mul_assoc] using hLin.exp.const_mul ε
      have hNeg := hB.neg
      rw [neg_neg] at hNeg
      exact hNeg.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · have hExp : Real.exp (μ*(a-s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hs.1))
      rw [show |δ s| = D s from (abs_neg _).trans (abs_of_pos (hD s))]
      exact ⟨by simpa only [D,mul_one] using mul_le_mul_of_nonneg_left hExp hε.le,
        mul_nonneg hμ (hD s).le,le_of_eq (calc
          L * D s = (κ * μ) * D s := by rw [he]
          _ = κ * ν s := mul_assoc _ _ _)⟩

end QG.Scalar.Geometry
