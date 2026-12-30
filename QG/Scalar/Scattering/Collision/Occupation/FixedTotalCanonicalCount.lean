import QG.Scalar.Scattering.Collision.Occupation.FixedTotalCanonicalEntry

/-! Reindex the finite-count lift by shared spectator count. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem sum_lifted_by_spectators {c : Constants} {x : Realized c} (p : Packets x)
    (M : BlockLaw) (N : ℕ) (u v : x.H.E) :
    liftElement p M (N+2) u v = ∑ n ∈ Finset.range (N+1),
      ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1), lifted p M (2+a) (2+b) n u v := by
  let R := Finset.range (N+3)
  let S := Finset.range (N+1)
  let L := (R ×ˢ (R ×ˢ R)).filter (fun z : ℕ × ℕ × ℕ => z.2.2+2 ≤ z.1 ∧ z.2.2+2 ≤ z.2.1)
  let T := (S ×ˢ (S ×ˢ S)).filter (fun z : ℕ × ℕ × ℕ => z.2.1+z.1 ≤ N ∧ z.2.2+z.1 ≤ N)
  have hL : liftElement p M (N+2) u v =
      ∑ z ∈ L, lifted p M (z.1-z.2.2) (z.2.1-z.2.2) z.2.2 u v := by
    unfold liftElement L
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro b hb
    have hsub : Finset.range (min a b + 1) ⊆ R := by
      simp only [R, Finset.range_subset_range]
      simp only [Finset.mem_range] at ha hb
      omega
    calc
      _ = ∑ n ∈ Finset.range (min a b + 1), if n+2 ≤ a ∧ n+2 ≤ b then
          lifted p M (a-n) (b-n) n u v else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        split
        · rfl
        · rename_i h
          have hh : ¬(2 ≤ a-n ∧ 2 ≤ b-n) := by omega
          simp [lifted, hh]
      _ = _ := by
        apply Finset.sum_subset hsub
        intro n _ hn
        rw [Finset.mem_range, not_lt] at hn
        have hh : ¬(n+2 ≤ a ∧ n+2 ≤ b) := by omega
        simp [hh]
  have hT : (∑ z ∈ T, lifted p M (2+z.2.1) (2+z.2.2) z.1 u v) =
      ∑ n ∈ S, ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
        lifted p M (2+a) (2+b) n u v := by
    unfold T
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.sum_product]
    have hn' : n ≤ N := by simpa only [S, Finset.mem_range, Nat.lt_succ_iff] using hn
    let D := Finset.range (N-n+1)
    have hD : D ⊆ S := by simp only [D, S, Finset.range_subset_range]; omega
    have hcut (a : ℕ) : a ∈ D ↔ a+n ≤ N := by simp only [D, Finset.mem_range]; omega
    refine (Finset.sum_subset hD (fun a _ ha => ?_)).symm.trans ?_
    · have h : ¬a+n ≤ N := mt (hcut a).mpr ha
      simp [h]
    · apply Finset.sum_congr rfl
      intro a ha
      simp only [(hcut a).mp ha, true_and]
      refine (Finset.sum_subset hD (fun b _ hb => ?_)).symm.trans ?_
      · have h : ¬b+n ≤ N := mt (hcut b).mpr hb
        simp [h]
      · exact Finset.sum_congr rfl fun b hb => by simp [(hcut b).mp hb]
  rw [hL, ← hT]
  refine Finset.sum_bij (fun z _ => (z.2.2, z.1-(2+z.2.2), z.2.1-(2+z.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,n⟩ hz
    simp only [L, T, R, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz ⊢
    omega
  · rintro ⟨a,b,n⟩ ha ⟨a',b',n'⟩ ha' he
    simp only [L, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ha'
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨n,a,b⟩ hz
    simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
    refine ⟨(a+2+n,b+2+n,n), ?_, ?_⟩
    · simp only [L, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · change (n, a+2+n-(2+n), b+2+n-(2+n)) = (n,a,b)
      simp [Nat.add_assoc]
  · rintro ⟨a,b,n⟩ hz
    simp only [L, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
    dsimp only
    rw [show a-n = 2+(a-(2+n)) by omega, show b-n = 2+(b-(2+n)) by omega]

/-- The global finite-count Wick pairing integrates all the fixed-total
blocks with incoming and outgoing occupations at most (N+2). -/
theorem liftElement_eq_integral_fixedTotalLiftElement {c : Constants} {x : Realized c} (p : Packets x)
    (M : BlockLaw) (N : ℕ) (u v : x.H.E)
    (hM : ∀ a b i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hu : ∀ m i, Measurable (fun z => x.F.wave (2+m) u z i))
    (hv : ∀ m j, Measurable (fun z => x.F.wave (2+m) v z j))
    (hC : ∀ a b n, a+n ≤ N → b+n ≤ N → ∀ i j l,
      Integrable (cartesianSpectatorEntry x M a b n u v i j l) ((p.measure (2+a) (2+b)).prod volume))
    (hI : ∀ a b n, a+n ≤ N → b+n ≤ N → Integrable (fun P : Four => fixedTotalLifted M P a b n
        (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v)))) :
    liftElement p M (N+2) u v = (conservingNormalization.toReal : ℂ) *
      (∫ P : Four, fixedTotalLiftElement M P N
        (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v))) := by
  let F (a b n : ℕ) (P : Four) := fixedTotalLifted M P a b n
    (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v))
  let d := (conservingNormalization.toReal : ℂ)
  let R (n : ℕ) := Finset.range (N-n+1)
  change liftElement p M (N+2) u v = d *
    (∫ P : Four, ∑ n ∈ Finset.range (N+1), ∑ a ∈ R n, ∑ b ∈ R n, F a b n P)
  have hRn (n) (hn : n ∈ Finset.range (N+1)) (a) (ha : a ∈ R n) : a+n ≤ N := by
    simp only [R, Finset.mem_range] at hn ha
    omega
  rw [sum_lifted_by_spectators,
    integral_finsetSum _ (fun n hn => integrable_finsetSum _ fun a ha =>
      integrable_finsetSum _ fun b hb => hI a b n (hRn n hn a ha) (hRn n hn b hb)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_finsetSum _ (fun a ha => integrable_finsetSum _ fun b hb => hI a b n (hRn n hn a ha) (hRn n hn b hb)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (fun b hb => hI a b n (hRn n hn a ha) (hRn n hn b hb)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => lifted_eq_integral_fixedTotalLifted p M a b n u v
    (hM a b) (hu (a+n)) (hv (b+n)) (hC a b n (hRn n hn a ha) (hRn n hn b hb))

end QG.Scalar.Scattering
