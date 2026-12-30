import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryPrice
import QG.Scalar.Scattering.Collision.Occupation.LateMarkPrice

/-! Summable logarithmic jet prices for all nonquartic rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private evenOdd from QG.Canonical.ActiveBands

private theorem lateNonpair_offPairPoles {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 5 ≤ r+s)
    (p : Shell r) (q : Shell s) : OffPairPoles r s p q := by
  rcases r with _ | _ | _ | r <;> rcases s with _ | _ | _ | s <;> first | omega | exact True.intro

private theorem lateNonpair_row_of_uniform {m l : ℕ} {K : KernelRS (2+m) (2+l)}
    {δ e J : ℝ} (hd : 5 ≤ 2+m+(2+l)) (hJ : 0 ≤ J)
    (h : ∀ (p : Shell (2+m)) (q : Shell (2+l)),
      total p = (1,0) → total q = (1,0) →
      (∀ a, p a ≠ 0) → (∀ a, q a ≠ 0) → ∀ i j,
        LateRestJet δ e J (lateRestCurve (m:=m) (l:=l) K p q i j)) :
    LateRestRow K δ e ((occupationRestMeasure m).real univ * J) := by
  refine ⟨mul_nonneg measureReal_nonneg hJ, ?_⟩
  intro q hq hqn
  refine ⟨fun _ => J, integrable_const J, ?_, ?_⟩
  · rw [integral_const, smul_eq_mul]
  · filter_upwards [ae_occupationRestMeasure_total m, ae_occupationRestMeasure_massShell m]
      with p hp hpm
    exact ⟨hJ, lateNonpair_offPairPoles (by omega) (by omega) hd p q, h p q hp hq hpm.1 hqn⟩

private theorem lateNonpair_conjJet {δ e J : ℝ} {f : ℝ → ℂ} (h : LateRestJet δ e J f) :
    LateRestJet δ e J (fun y => conj (f y)) := by
  intro y hy
  obtain ⟨hs, hv, hd⟩ := h y hy
  have hdiff : HasDerivAt f (deriv f y) y := (hs.differentiableAt (by norm_num)).hasDerivAt
  have hconj := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt y hdiff
  have he : deriv (fun t => conj (f t)) y = conj (deriv f y) := hconj.deriv
  refine ⟨?_, ?_, ?_⟩
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp y hs
  · rwa [Complex.norm_conj]
  · rwa [he, Complex.norm_conj]

private theorem lateNonpair_reverseCurve (K : KernelRS 2 3)
    (p : Shell 3) (q : Shell 2) (i : Spins 3) (j : Spins 2) :
    lateRestCurve (m:=1) (l:=0) (fun p q i j => conj (K q p j i)) p q i j =
      fun y => conj (lateRestCurve (m:=0) (l:=1) K q p j i y) := by
  funext y
  simp only [lateRestCurve, Nat.zero_add, Nat.add_zero, map_mul, Complex.conj_ofReal]

private theorem lateNonpair_zeroJet {m l : ℕ} {δ e : ℝ}
    (p : Shell (2+m)) (q : Shell (2+l)) (i : Spins (2+m)) (j : Spins (2+l)) :
    LateRestJet δ e 0 (lateRestCurve (m:=m) (l:=l) 0 p q i j) := by
  have h : lateRestCurve (m:=m) (l:=l) 0 p q i j = fun _ => (0 : ℂ) := by
    funext y
    simp only [lateRestCurve, Pi.zero_apply, mul_zero]
  rw [h]
  intro y _
  exact ⟨contDiffAt_const, by simp, by simp⟩

private theorem lateNonpair_inactiveLaw (A : CollisionData) (c : Constants) (w : ℝ → ℝ)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 6 ≤ r+s) (o : Bool) :
    (if o then originalLaw A c w else otherLaw A c w) r s = 0 := by
  cases o <;> rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s <;>
    first | omega | rfl

private theorem lateNonpair_positiveJet (A : CollisionData) (c : Constants) (d : Data)
    {m l k : ℕ} {δ e J : ℝ} (hd : 5 ≤ 2+m+(2+l)) (o : Bool)
    (h : ∀ (p : Shell 2) (q : Shell 3), total p = (1,0) → total q = (1,0) →
      (∀ a, p a ≠ 0) → (∀ a, q a ≠ 0) → ∀ i j,
        LateRestJet δ e J
          (lateRestCurve (m:=0) (l:=1) (weightedMark A c o (d.angular k)) p q i j))
    (p : Shell (2+m)) (q : Shell (2+l)) (hp : total p = (1,0)) (hq : total q = (1,0))
    (hpn : ∀ a, p a ≠ 0) (hqn : ∀ a, q a ≠ 0) (i : Spins (2+m)) (j : Spins (2+l)) :
    LateRestJet δ e (if m+l = 1 then J else 0)
      (lateRestCurve (m:=m) (l:=l)
        ((if o then originalLaw A c (d.angular k) else otherLaw A c (d.angular k))
          (2+m) (2+l)) p q i j) := by
  by_cases hml : m+l = 1
  · have hcases : (m = 0 ∧ l = 1) ∨ (m = 1 ∧ l = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases o <;> exact h p q hp hq hpn hqn i j
    · cases o <;> simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        originalLaw, otherLaw, lateNonpair_reverseCurve] using
          lateNonpair_conjJet (h q p hq hp hqn hpn j i)
  · have hK : (if o then originalLaw A c (d.angular k) else otherLaw A c (d.angular k))
        (2+m) (2+l) = 0 :=
      lateNonpair_inactiveLaw A c _ (by omega) (by omega) (by omega) o
    rw [hK, ite_eq_right hml]
    exact lateNonpair_zeroJet p q i j

private theorem lateNonpair_hasSum {F : ℕ → ℝ} {C : ℝ} (hF : Summable F) :
    HasSum (fun j => match j with | 0 => C | j+1 => F (j/2)) ((∑' k, F k) + (∑' k, F k) + C) := by
  let f : ℕ → ℝ := fun n => F (n/2)
  have hEven : (f ∘ evenOdd) ∘ Sum.inl = F := by
    funext k
    change F (2*k/2) = F k
    rw [show 2*k/2 = k by omega]
  have hOdd : (f ∘ evenOdd) ∘ Sum.inr = F := by
    funext k
    change F ((2*k+1)/2) = F k
    rw [show (2*k+1)/2 = k by omega]
  have hl : HasSum ((f ∘ evenOdd) ∘ Sum.inl) (∑' k, F k) := by
    rw [hEven]
    exact hF.hasSum
  have hr : HasSum ((f ∘ evenOdd) ∘ Sum.inr) (∑' k, F k) := by
    rw [hOdd]
    exact hF.hasSum
  have hf : HasSum f ((∑' k, F k) + (∑' k, F k)) :=
    (evenOdd.hasSum_iff (f := f)).mp (hl.sum hr)
  let F₀ : ℕ → ℝ
    | 0 => C
    | j+1 => F (j/2)
  have htail : HasSum (fun n => F₀ (n+1)) ((∑' k, F k) + (∑' k, F k)) := hf
  simpa only [Finset.sum_range_one, F₀] using (hasSum_nat_add_iff (f := F₀) 1).mp htail

/-- Every nonquartic block has summable row-integrated first-jet prices on a
common upper mass interval, with polynomial dependence on its lower endpoint. -/
theorem late_nonpair_prices (A : CollisionData) (c : Constants) (d : Canonical.ActiveBands.Data)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) (m l : ℕ) (hd : 5 ≤ 2+m+(2+l)) :
    LateRestPrices A c d m l := by
  obtain ⟨e₀, he₀, C₀, hC₀, hOrdinary⟩ := late_ordinary_price A c m l hd
  obtain ⟨b, C₁, hC₁, hMark⟩ := late_mark_price A c d hA hR
  let e := min e₀ 1
  let M := (occupationRestMeasure m).real univ
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨e, lt_min he₀ zero_lt_one, b, M*(C₀+2*C₁), by positivity, ?_⟩
  intro δ hδ
  obtain ⟨H, hHs, hHsum, hH⟩ := hMark δ hδ
  let G (k : ℕ) := if m+l = 1 then H k else 0
  have hG₀ (k : ℕ) : 0 ≤ G k := by
    by_cases hm : m+l = 1 <;> simp [G, hm, (hH k).1]
  have hGH (k : ℕ) : G k ≤ H k := by
    by_cases hm : m+l = 1 <;> simp [G, hm, (hH k).1]
  have hGs : Summable G := hHs.of_nonneg_of_le hG₀ hGH
  have hGsum : ∑' k, G k ≤ C₁/δ^b := (hGs.tsum_le_tsum hGH hHs).trans hHsum
  let J : ℕ → ℝ := fun j => match j with | 0 => C₀ | j+1 => G (j/2)
  have hJ (j : ℕ) : 0 ≤ J j := by
    cases j with
    | zero => exact hC₀
    | succ j => exact hG₀ (j/2)
  have hJs : HasSum J ((∑' k, G k) + (∑' k, G k) + C₀) := lateNonpair_hasSum hGs
  have hSum := hJs.mul_left M
  have hC₀δ : C₀ ≤ C₀/δ^b := by
    exact (le_div_iff₀ (pow_pos hδ.1 _)).mpr
      (mul_le_of_le_one_right hC₀ (pow_le_one₀ hδ.1.le hδ.2))
  refine ⟨fun j => M*J j, hSum.summable, ?_, fun j => ?_⟩
  · rw [hSum.tsum_eq, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hM
    rw [add_div, mul_div_assoc]
    linarith
  refine lateNonpair_row_of_uniform hd (hJ j) ?_
  rcases j with _ | j
  · intro p q hp hq _ _ i j
    have hK : Canonical.ActiveBands.block d A c 0 (2+m) (2+l) = ordinaryBlock A c := by
      funext p' q' i' j'
      change (if 5 ≤ 2+m+(2+l) then ordinaryBlock A c p' q' i' j' else 0) =
        ordinaryBlock A c p' q' i' j'
      rw [ite_eq_left hd]
    rw [hK]
    exact (hOrdinary p q hp hq i j).mono hδ.1.le (min_le_left e₀ 1) le_rfl
  · intro p q hp hq hpn hqn i j'
    obtain ⟨k, hk⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j/2, by omega⟩
    have hm (o : Bool) :=
      lateNonpair_positiveJet A c d hd (k:=k) (e:=e) o
        (fun a b ha hb han hbn u v =>
          ((hH k).2 o a b ha hb han hbn u v).mono le_rfl (min_le_right e₀ 1) le_rfl)
        p q hp hq hpn hqn i j'
    rcases hk with rfl | rfl
    · simpa only [J, G, show 2*k/2 = k by omega, block_original, ↓reduceIte] using hm true
    · simpa only [J, G, show (2*k+1)/2 = k by omega, block_other, Bool.false_eq_true,
        ↓reduceIte] using hm false

end QG.Scalar.Scattering
