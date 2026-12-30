import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrincipal
import QG.Scalar.Scattering.Collision.Generators.FullHardStationary

/-! Exclusion of disconnected and tree terms after the conserving
replacement. Both dates and every band choice can be independent. -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

open private trialWaveSupport trialWaveSupport_at trialWaveSupport_off trialWaveSupport_compact
  inject_waveSupported from QG.Scalar.Scattering.Collision.Generators.FullHardStationary

variable {c : Constants} {x : Realized c}

private theorem lateTransfer_history {P : ∀ n, Set (Shell n)} {C : ℕ → ℕ}
    (hP : ∀ n, IsCompact (P n)) (hP₀ : ∀ n > C 0, P n = ∅)
    {u : x.H.E} (hu : CollisionWaveSupported x P u) :
    ∀ {k : ℕ} (d : Fin k → ℕ) (T : Fin k → Op x.H),
      (∀ i, LateTransfer x (d i) (T i)) → (∀ i, C i.val + d i ≤ C (i.val+1)) →
      CollisionWaveSupported x (historyReachable c C P d) (orderedEndProduct id T u)
  | 0, _, _, _, _ => by simpa [orderedEndProduct,historyReachable] using hu
  | k+1, d, T, hT, hC => by
    let d' (i : Fin k) := d i.castSucc
    have hC' (i : Fin k) : C i.val + d' i ≤ C (i.val+1) := hC i.castSucc
    exact hT (Fin.last k) (historyReachable_compact hP d')
      (historyReachable_empty_above hP₀ d' hC')
      (lateTransfer_history hP hP₀ hu d' (fun i => T i.castSucc) (fun i => hT i.castSucc) hC')

variable {r s : ℕ} {U : Set (Shell r)} {V : Set (Shell s)}

private theorem late_hard_product (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Hard U V)
    {P Q : ∀ n, Set (Shell n)} (hcompact : ∀ n, IsCompact (P n))
    (hP : ∀ n ≠ r, P n = ∅) (hQ : ∀ n ≠ s, Q n = ∅)
    (hU : ∀ a ∈ P r, c.hbar • a ∈ U) (hV : ∀ b ∈ Q s, c.hbar • b ∈ V)
    {u v : x.H.E} (hu : CollisionWaveSupported x P u) (hv : CollisionWaveSupported x Q v)
    {k : ℕ} (d : Fin k → ℕ) (T : Fin k → Op x.H) (hT : ∀ i, LateTransfer x (d i) (T i))
    (hk : 2 ≤ k) (hprice : (∑ i, ((d i : ℤ)-2)) < (r : ℤ)+s) :
    ⟪v,orderedEndProduct id T u⟫_ℂ = 0 := by
  let D := ∑ i, d i
  let C (i : ℕ) := r + i * D
  have hP₀ (j : ℕ) (hj : j > C 0) : P j = ∅ := hP j (by simpa [C] using ne_of_gt hj)
  have hC (i : Fin k) : C i.val + d i ≤ C (i.val+1) := by
    have hd : d i ≤ D := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    dsimp only [C]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact hard_orderedCollision_coefficient_eq_zero d hk hr hs h hP hQ hU hV hprice
    (lateTransfer_history hcompact hP₀ hu d T hT hC) hv

/-- A history between two actual injected packets vanishes below
the loop order. Move outgoing vertices in reverse chronological
order, using only their adjoint support property. -/
theorem late_hard_products (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Hard U V)
    {u : Sector r} {v : Sector s} (hu : supported U u) (hv : supported V v) {a : ℝ} (ha : 0 < a)
    {k j : ℕ} (d : Fin k → ℕ) (e : Fin j → ℕ) (T : Fin k → Op x.H) (S : Fin j → Op x.H)
    (hT : ∀ i, LateTransfer x (d i) (T i)) (hS : ∀ i, LateTransfer x (e i) (S i).adjoint)
    (hk : 2 ≤ k+j)
    (hprice : (∑ i, ((d i : ℤ)-2)) + (∑ i, ((e i : ℤ)-2)) < (r : ℤ)+s) :
    ⟪orderedEndProduct id S (p.trial a v),orderedEndProduct id T (p.trial a u)⟫_ℂ = 0 := by
  induction j generalizing k with
  | zero =>
    have h' := hard_dilate h ha
    have hu' := supported_rescale hu ha
    have hv' := supported_rescale hv ha
    obtain ⟨hou,hov⟩ := hard_cartesian c h' hu' hv'
    rw [orderedEndProduct,one_apply_eq_self]
    refine late_hard_product hr hs (hard_permutedShellSet h') (trialWaveSupport_compact h'.1)
      (fun _ h => trialWaveSupport_off _ _ h) (fun _ h => trialWaveSupport_off _ _ h)
      ?_ ?_ (inject_waveSupported p hu' hou) (inject_waveSupported p hv' hov) d T hT hk ?_
    · intro z hz
      rwa [trialWaveSupport_at] at hz
    · intro z hz
      rwa [trialWaveSupport_at] at hz
    · simpa using hprice
  | succ j ih =>
    let d' : Fin (k+1) → ℕ := Fin.snoc d (e (Fin.last j))
    let T' : Fin (k+1) → Op x.H := Fin.snoc T (S (Fin.last j)).adjoint
    have hT' (i : Fin (k+1)) : LateTransfer x (d' i) (T' i) := by
      refine Fin.lastCases ?_ (fun b => ?_) i
      · simpa only [d',T',Fin.snoc_last] using hS (Fin.last j)
      · simpa only [d',T',Fin.snoc_castSucc] using hT b
    have hprice' : (∑ i, ((d' i : ℤ)-2)) + (∑ i : Fin j, ((e i.castSucc : ℤ)-2)) < (r : ℤ)+s := by
      rw [Fin.sum_univ_castSucc]
      rw [Fin.sum_univ_castSucc (fun i => ((e i : ℤ)-2))] at hprice
      simp only [d', Fin.snoc_castSucc, Fin.snoc_last]
      omega
    have hstep := ih d' (fun i => e i.castSucc) T' (fun i => S i.castSucc) hT'
      (fun i => hS i.castSucc) (by omega) hprice'
    rw [orderedEndProduct,mul_apply_eq_comp,← adjoint_inner_right]
    simpa only [T',orderedEndProduct,Fin.snoc_last,Fin.snoc_castSucc,id_eq,
      mul_apply_eq_comp] using hstep

end QG.Scalar.Scattering
