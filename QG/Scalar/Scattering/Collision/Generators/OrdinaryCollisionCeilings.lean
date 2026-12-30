import QG.Scalar.Scattering.Collision.Generators.OrdinaryLogarithmicLift
import QG.Scalar.Scattering.Collision.Generators.Support
import QG.Scalar.Scattering.Collision.Angular.Edge

/-! Shrinking only the ordinary ceilings preserves the original separation. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical

def withOrdinaryCeilings (A : CollisionData) (R : ℕ → ℝ)
    (hAnti : Antitone R) (hPos : ∀ d, 0 < R d) : CollisionData :=
  { A with R := R, decreasing := ⟨hAnti, hPos, A.decreasing.2.2⟩ }

theorem withOrdinaryCeilings_pair_mark (A : CollisionData) (c : Constants)
    (R : ℕ → ℝ) (hAnti : Antitone R) (hPos : ∀ d, 0 < R d) (full : Bool) :
    pairKernel (withOrdinaryCeilings A R hAnti hPos) c full = pairKernel A c full ∧
    marked (withOrdinaryCeilings A R hAnti hPos) c full = marked A c full :=
  ⟨rfl, rfl⟩

private theorem zeta_le_of_scale_le (A : CollisionData) {z L R : ℝ}
    (hz : 0 ≤ z) (hL : 0 < L) (hLR : L ≤ R) :
    A.zeta (z/L) ≤ A.zeta (z/R) := by
  have hdiv := div_le_div_of_nonneg_left hz hL hLR
  unfold CollisionData.zeta
  exact sub_le_sub_left (A.step.1 (mul_le_mul_of_nonneg_left hdiv (by norm_num))) _

private theorem withOrdinaryCeilings_windows (A : CollisionData) (c : Constants)
    (R : ℕ → ℝ) (hAnti : Antitone R) (hPos : ∀ d, 0 < R d) (hR : ∀ d, R d ≤ A.R d)
    (hsep : WindowSeparation A c) :
    WindowSeparation (withOrdinaryCeilings A R hAnti hPos) c := by
  let A' := withOrdinaryCeilings A R hAnti hPos
  have hmark (i : Fin 3) : marks A' c i = marks A c i := rfl
  have hs : Function.support (fun q : FiveShell => ordinaryWindow A' c q.val.1 q.val.2) ⊆
      Function.support (fun q : FiveShell => ordinaryWindow A c q.val.1 q.val.2) := by
    intro q hq
    change ordinaryWindow A' c q.val.1 q.val.2 ≠ 0 at hq
    change ordinaryWindow A c q.val.1 q.val.2 ≠ 0
    let m := invariantMass (total q.val.1)
    let z := c.vertex*m
    let u := ∏ B ∈ internal (PairIndex 2 3),
      A.χ ((1+Real.log (1/z))*|squareMass (signedLegs q.val.1 q.val.2) B|/m^2)
    change A.zeta (z / R 5) * u ≠ 0 at hq
    change A.zeta (z / A.R 5) * u ≠ 0
    have hz : 0 ≤ z := mul_nonneg (vertex_pos c).le (Real.sqrt_nonneg _)
    have hl : 0 ≤ A.zeta (z / R 5) := sub_nonneg.mpr (step_bounds A _).2
    have h := zeta_le_of_scale_le A hz (hPos 5) (hR 5)
    have hp := lt_of_le_of_ne hl (Ne.symm (left_ne_zero_of_mul hq))
    exact mul_ne_zero (hp.trans_le h).ne' (right_ne_zero_of_mul hq)
  obtain ⟨ho, hp, t, ht, hβ, hcuts⟩ := hsep
  refine ⟨fun i => ?_, ?_, t, ht, hβ, ?_⟩
  · change Disjoint (marks A' c i) _
    rw [hmark]
    exact (ho i).mono_right (closure_mono hs)
  · intro i j hij
    change Disjoint (marks A' c i) (marks A' c j)
    rw [hmark, hmark]
    exact hp hij
  · intro m hm hcut
    exact hcuts m hm (hcut.trans (max_le_max (hR 5) le_rfl))

/-- Any already separated collision data admit smaller ordinary ceilings
which satisfy the entire frozen `Ceilings` contract for every packet law. -/
theorem exists_collisionData_with_ceilings (A : CollisionData) (c : Constants)
    (hsep : WindowSeparation A c) (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, ∃ hAnti : Antitone R, ∃ hPos : ∀ d, 0 < R d,
      (∀ d, R d ≤ A.R d ∧ R d ≤ cap d) ∧
      let A' := withOrdinaryCeilings A R hAnti hPos
      WindowSeparation A' c ∧ ∀ {x : Realized c} (p : Packets x), Ceilings p A' := by
  obtain ⟨R, hAnti, hPos, hR, h⟩ := exists_ordinary_logarithmic_lift A (fun d => min (A.R d) (cap d))
    (fun d => lt_min (A.decreasing.2.1 d) (hcap d))
  let A' := withOrdinaryCeilings A R hAnti hPos
  have hsep' := withOrdinaryCeilings_windows A c R hAnti hPos
    (fun d => (hR d).trans (min_le_left _ _)) hsep
  refine ⟨R, hAnti, hPos,
    fun d => ⟨(hR d).trans (min_le_left _ _), (hR d).trans (min_le_right _ _)⟩, hsep', ?_⟩
  intro x p
  refine ⟨marked_exclusion A' c hsep', ?_⟩
  intro d hd k hk D hD N u v hu hv _ _
  exact h A' rfl (fun _ => le_rfl) p d hd N D u v hD.le hu hv k hk

/-- The same collision data satisfy the logarithmic ceiling contract and
the all-degree absolute bound. The remaining fields come from `A`. -/
theorem exists_collisionData_with_ordinary_bounds (A : CollisionData) (c : Constants)
    (hsep : WindowSeparation A c) (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, ∃ hAnti : Antitone R, ∃ hPos : ∀ d, 0 < R d,
      (∀ d, R d ≤ A.R d ∧ R d ≤ cap d) ∧
      let A' := withOrdinaryCeilings A R hAnti hPos
      WindowSeparation A' c ∧ ∀ {x : Realized c} (p : Packets x), Ceilings p A' ∧
        ∀ (S : Set ℕ) (N : ℕ) (D : ℝ) (u v : x.H.E), 0 ≤ D →
        boundedEnergy x D u → boundedEnergy x D v →
        let L := higherOrdinaryBlock A' c S
        let reserve := (∑' d, ordinaryDegreeBudget (c.vertex*D) 0 S d) * ‖u‖ * ‖v‖
        (∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
          ∑ n ∈ Finset.range (min a b+1), ‖lifted p L (a-n) (b-n) n u v‖) ≤ reserve ∧
        ‖liftElement p L N u v‖ ≤ reserve := by
  obtain ⟨Q, _, hQpos, hQcap, hQ⟩ := exists_ordinary_band_sum cap hcap
  obtain ⟨R, hAnti, hPos, hR, hSep, hCeil⟩ := exists_collisionData_with_ceilings A c hsep Q hQpos
  let A' := withOrdinaryCeilings A R hAnti hPos
  refine ⟨R, hAnti, hPos, fun d => ⟨(hR d).1, (hR d).2.trans (hQcap d)⟩, hSep, ?_⟩
  exact fun p => ⟨hCeil p, hQ A' (fun d => (hR d).2) p⟩

end QG.Scalar.Scattering
