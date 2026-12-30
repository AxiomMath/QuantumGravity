import QG.Scalar.Scattering.SoftLimits.Packets.SoftResidueControl
import QG.Scalar.Scattering.SoftLimits.Packets.SoftObservation
import QG.Scalar.Scattering.Radial.SoftPoleWindows
import QG.Scalar.Scattering.Radial.SoftPoleChart
import QG.Scalar.Scattering.SoftLimits.Packets.SoftScalarScaled
import QG.Scalar.Scattering.SoftLimits.Packets.SoftScaledGap

/-! Laboratory evaluation of the normalized last-slot block.
Both species have the hard tree divided by two. -/

noncomputable section
open Filter Set
open scoped Topology Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial

/-- Multiply the physical block by the mark energy in hard units and
undo the degree-two dilation of the full tree. -/
def softPoleValue (A : CollisionData) (c : Constants) (a : ℝ) (p : Shell 2) (q : Shell 3)
    (i : Spins 2) (j : Spins 3) : ℂ :=
  ((Real.sqrt 3 * ‖q 2‖ / a^2 : ℝ) : ℂ) *
    prescribedBlock A c true 2 3 (a • p) (a • q) i j

def softPoleMask (A : CollisionData) (c : Constants) (a : ℝ) (p : Shell 2) (q : Shell 3)
    (i : Spins 2) (j : Spins 3) : ℝ :=
  if softOriginal i j then 1 else markedWindow A c (a • p) (a • q) 2

theorem softPoleMask_le (A : CollisionData) (c : Constants) (a : ℝ) (p : Shell 2) (q : Shell 3)
    (i : Spins 2) (j : Spins 3) : |softPoleMask A c a p q i j| ≤ 1 := by
  unfold softPoleMask
  split
  · exact abs_one.le
  · exact abs_markedWindow_le_one A c _ _ _

private theorem softPole_scalar {a r u : ℝ} {w : ℂ} (ha : 0 < a)
    (h : ((Real.sqrt 3 * r * u : ℝ) : ℂ) = ((a^2 : ℝ) : ℂ) * w) :
    ((Real.sqrt 3 * r / a^2 : ℝ) : ℂ) * u = w := by
  rw [Complex.ofReal_div, div_mul_eq_mul_div, ← Complex.ofReal_mul, h,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ ha.ne'))]

private theorem softPole_mixed {a w : ℝ} (ha : 0 < a) (hw : |w| ≤ 1) (r : ℝ)
    (u T V : ℂ) :
    ‖((Real.sqrt 3 * r / a^2 : ℝ) : ℂ) * (w * ((a^2 : ℝ) • u) / (Real.sqrt 12 : ℂ)) -
      w * (T / 2 * V)‖ ≤ ‖(r : ℂ) * u - V * T‖ := by
  have h₁₂ : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have he : ((Real.sqrt 3 * r / a^2 : ℝ) : ℂ) * (w * ((a^2 : ℝ) • u) / (Real.sqrt 12 : ℂ)) -
      w * (T / 2 * V) = (w : ℂ) * ((r : ℂ) * u - V * T) / 2 := by
    have h₃ : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [h₁₂, Complex.real_smul]
    push_cast
    field_simp
  rw [he,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hw)

private theorem softPole_compare (A : CollisionData) (c : Constants) {a : ℝ} (ha : 0 < a)
    (p : Shell 2) (q : Shell 3)
    (hblock : prescribedBlock A c true 2 3 (a • p) (a • q) = softLastBlock A c (a • p) (a • q))
    (hw : markedWindow A c (a • p) (a • q) 2 = softLastAngular A c (a • p) (a • q))
    (hs : ∀ u v : Axis,
      let T := fun z : Shell 2 => ∑ b, Tsoft (nullVec (z b)) (unitDirection (q 2)) u v
      ((Real.sqrt 3 * ‖q 2‖ * softLastScalar A c (a • p) (a • q) u v : ℝ) : ℂ) =
        ((a^2 : ℝ) : ℂ) * (treeEntry c p (softNominalPair q) (fun _ => sc) (fun _ => sc) / 2) *
          ((c.vertex / 2 * (T p - T (softNominalPair q)) : ℝ) : ℂ))
    {E : ℝ} (hE : 0 ≤ E)
    (hm : markedWindow A c (a • p) (a • q) 2 ≠ 0 →
      ∀ (i : Spins 2) (j : Spins 3) (u v : Axis), j 2 = .inl (u,v) →
        let T := fun z : Shell 2 => ∑ b, Tsoft (nullVec (z b)) (unitDirection (q 2)) u v
        ‖(‖q 2‖ : ℂ) * treeEntry c p q i j -
          ((c.vertex / 2 * (T p - T (softNominalPair q)) : ℝ) : ℂ) *
            treeEntry c p (softNominalPair q) i (firstTwo j)‖ ≤ E) (i : Spins 2) (j : Spins 3) :
    ‖softPoleValue A c a p q i j - (softPoleMask A c a p q i j : ℂ) *
      softResidue c p (softNominalPair q) (q 2) i j‖ ≤ E := by
  rw [softPoleValue,hblock]
  rcases hj : j 2 with ⟨u,v⟩ | _
  · simp only [softLastBlock,softResidue,hj,softPoleMask,softOriginal,decide_eq_true_eq,← hw]
    by_cases hi : allScalar i ∧ ∀ b, b ≠ 2 → j b = sc
    · rw [ite_eq_left hi,ite_eq_left hi,Complex.ofReal_one,one_mul]
      have hfirst : firstTwo j = fun _ => sc := by
        funext b
        fin_cases b
        · exact hi.2 0 (by decide)
        · exact hi.2 1 (by decide)
      have hscalar := hs u v
      dsimp only at hscalar
      rw [mul_assoc ((a^2 : ℝ) : ℂ)] at hscalar
      rw [funext hi.1,hfirst,softPole_scalar ha hscalar,sub_self,norm_zero]
      exact hE
    rw [ite_eq_right hi,ite_eq_right hi,treeEntry_dilate c a ha]
    by_cases h : markedWindow A c (a • p) (a • q) 2 = 0
    · simpa [h] using hE
    exact (softPole_mixed ha (abs_markedWindow_le_one A c _ _ _) _ _ _ _).trans (hm h i j u v hj)
  · simpa [softLastBlock,softResidue,hj] using hE

/-- A hard pair with the observed mark in hard units. -/
def softRecoilShell (a : ℝ) (k : Shell 3) : Shell 3 := Fin.snoc (firstTwo k) (a^5 • k 2)

theorem softRecoilShell_scale (a : ℝ) (k : Shell 3) :
    a • softRecoilShell a k = ![a • k 0, a • k 1, a^6 • k 2] :=
  softShiftShell_apply a (firstTwo k) (k 2)

private theorem softPole_price {M L B R a r s : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ R*a^5) (hs : s ≤ M*r) :
    B * (r + (L * (1+|Real.log a|)) * max s r) ≤
      (B * (1+L*(M+1)) * R) * (a^5 * (1+|Real.log a|)) := by
  let ℓ := 1 + |Real.log a|
  have hℓ : 1 ≤ ℓ := le_add_of_nonneg_right (abs_nonneg _)
  have hx : max s r ≤ (M+1) * r := by
    rw [add_mul,one_mul]
    exact max_le (hs.trans (le_add_of_nonneg_right hr)) (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ B * (ℓ * r + (L * ℓ) * ((M+1) * r)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hr hℓ)
        (mul_le_mul_of_nonneg_left hx (mul_nonneg hL (zero_le_one.trans hℓ)))) hB
    _ = B * (1+L*(M+1)) * ℓ * r := by ring
    _ ≤ B * (1+L*(M+1)) * ℓ * (R*a^5) := mul_le_mul_of_nonneg_left hr'
      (mul_nonneg (by positivity) (zero_le_one.trans hℓ))
    _ = _ := by unfold ℓ; ring

theorem softPole_vanish :
    Tendsto (fun a : ℝ => a^5 * (1+|Real.log a|)) (𝓝[>] 0) (𝓝 0) := by
  have h₅ : Tendsto (fun a : ℝ => a^5) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 5
  have hlog : Tendsto (fun a : ℝ => Real.log a * a^5) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_ofNat] using
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (5:ℝ))
  have h := h₅.add hlog.abs
  rw [abs_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [abs_mul,abs_of_pos (pow_pos (show 0 < a from ha) 5)]
  ring

set_option maxHeartbeats 1800000 in
/-- The physical coefficient is bounded even inside the angular caps.
Where all angular gates equal one both species have the same residue,
with at most one logarithm lost in the uniform recoil estimate. -/
theorem softPole_uniform (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    {U V : Set (Shell 2)} (h : Hard U V) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ C ≥ (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      let q := softRecoilShell a k
      ∀ p ∈ U, total p = total q → ∀ i j,
        ‖softPoleValue A c a p q i j‖ ≤ C ∧
        ‖softPoleValue A c a p q i j - (softPoleMask A c a p q i j : ℂ) *
          softResidue c p (softNominalPair q) (k 2) i j‖ ≤ C * (a^5 * (1 + |Real.log a|)) ∧
        (softLastAngular A c (a • p) (a • q) = 1 → softPoleMask A c a p q i j = 1) := by
  obtain ⟨δ,hd,K,hK,hband⟩ := softPhysicalRho_bounds (R := R) h hr
  obtain ⟨d,h₀,P,Q,hPQ,hP,hQ,hsep⟩ := softHardMargins h
  obtain ⟨e,he,_,hlegs,_⟩ := h.2.2
  have hcone (v) (hv : v ∈ V) : total v ∈ futureCone :=
    ordinary_total_future_of_mass_pos v (he.trans_le (hlegs v hv).2)
  obtain ⟨M,hM,b,hb,hpair⟩ := softNominalPair_recoil V h.2.1 hcone
  obtain ⟨L,hL,hgap⟩ := softScaledGap A c hA hd hR
  obtain ⟨B,hB,hcost⟩ := SoftPoleChart.entry c hPQ h₀
    (fun p hp y hy ht s hs => abs_pos.mp (h₀.trans_le (hsep p hp y hy ht s hs)))
  obtain ⟨D,hD,hres⟩ := softResidue_bound c hPQ
  let F := B * (1+L*(M+1)) * R
  have hF : 0 ≤ F := by unfold F; positivity
  have hsmall : Tendsto (fun a : ℝ => R * a ^ 5) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).pow 5).const_mul R
  have hshift : Tendsto (fun a : ℝ => M * (R * a^5)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsmall.const_mul M
  refine ⟨F + D,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,softLastBlock_band A c hd hK,
    softPole_windows A c hd hK,softScalarScaled A c hPQ,softPole_vanish.eventually_le_const zero_lt_one,
    hsmall.eventually_le_const (lt_min hb (lt_min zero_lt_one h₀)),hshift.eventually_le_const h₀]
    with a ha hblock hwin hscalar hlog hsoft hdist k hk hk₂ q p hp ht i j
  have hq : firstTwo q = firstTwo k := by funext l; fin_cases l <;> rfl
  have hq₂ : q 2 = a^5 • k 2 := Fin.snoc_last _ _
  have hne : k 2 ≠ 0 := norm_pos_iff.mp (hr.trans_le hk₂.1)
  have hmark : q 2 ≠ 0 := hq₂ ▸ smul_ne_zero (pow_ne_zero 5 ha.1.ne') hne
  have hqR : ‖q 2‖ ≤ R * a^5 := by
    rw [hq₂,norm_smul,Real.norm_of_nonneg (pow_pos ha.1 5).le,mul_comm R]
    exact mul_le_mul_of_nonneg_left hk₂.2 (pow_pos ha.1 5).le
  have hqV : firstTwo q ∈ V := hq ▸ hk
  obtain ⟨_,hdir,hy,hnear⟩ := hpair q hqV (hqR.trans (hsoft.trans (min_le_left _ _)))
  have hyQ := hQ _ hqV (softNominalPair q)
    (hnear.trans ((mul_le_mul_of_nonneg_left hqR hM).trans hdist))
  have hpP := hP p hp p (by rw [dist_self]; exact h₀.le)
  have hqQ := hQ _ hqV (firstTwo q) (by rw [dist_self]; exact h₀.le)
  have ht' : total (a • p) = total (a • q) := by simp only [total_smul a ha.1.le,ht]
  have hbands := hband a ha k hk hk₂
  rw [← softRecoilShell_scale a k] at hbands
  obtain ⟨hm,hρ,hj⟩ := hbands (a • p) ht'
  have hw := (hwin _ _ ht' hm hρ hj).1
  let E := a^5 * (1 + |Real.log a|)
  have hE : 0 ≤ E := mul_nonneg (pow_pos ha.1 5).le (by positivity)
  have hval := softPole_compare A c ha.1 p q (hblock _ _ ht' hm hρ hj).2 hw
    (hscalar p hpP q hyQ ht hy (hcone _ hqV) hdir hmark) (mul_nonneg hF hE)
  have hcost' := hval (fun hn i j u v hj => by
    obtain ⟨hsq,hg⟩ := hgap a ha.1 p q ht hm.1 hρ.1 hqR hn
    refine (hcost p hpP q hqQ ht hmark (hqR.trans (hsoft.trans (min_le_right _ _))) hsq
      _ hyQ hy _ (by positivity) hg i j u v hj).trans ?_
    exact softPole_price hM hL hB (norm_nonneg _) hqR hnear) i j
  have heq : softResidue c p (softNominalPair q) (q 2) i j =
      softResidue c p (softNominalPair q) (k 2) i j := by
    simp only [softResidue,hq₂,unitDirection_pos_smul _ (pow_pos ha.1 5)]
  rw [heq] at hcost'
  refine ⟨?_, hcost'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hE), ?_⟩
  · refine (norm_le_norm_sub_add _ ((softPoleMask A c a p q i j : ℂ) *
      softResidue c p (softNominalPair q) (k 2) i j)).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (hcost'.trans (mul_le_of_le_one_right hF hlog))
      ((mul_le_of_le_one_left (norm_nonneg _) (softPoleMask_le A c a p q i j)).trans
        (hres p hpP _ hyQ (ht.trans hy.symm) _ hne i j))
  intro hw'
  simp only [softPoleMask,hw,hw',ite_self]

end QG.Scalar.Scattering
