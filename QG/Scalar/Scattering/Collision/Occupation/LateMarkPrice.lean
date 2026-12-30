import QG.Scalar.Scattering.LateTime.Angles.LateRestRow
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogEnvelope
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogEnvelope
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandDistance
import QG.Scalar.Scattering.LowerClock.LowerClockAngularSupport

/-! Summable logarithmic first-jet prices for the marked angular bands. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.ActiveBands

open private originalMarkCosine originalMarkCosine_dilate
  from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private commonDirection_dilate from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandDistance
open private originalMarkWickSlot originalMarkWickSlot_eq_zero_or_originalMark
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkWick
open private contDiff_originalMarkWickLogSlot originalMarkWickLogSlot_eq_iteratedDeriv
  originalMarkWickLogSlot_cases from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff

private theorem lateMarkDistance_dilate (o : Bool) (p : Shell 2) (q : Shell 3) (a : Fin 3)
    {s : ℝ} (hs : 0 < s) :
    markDistance o (s • p) (s • q) a = markDistance o p q a := by
  have horig : originalDistance (s • p) (s • q) a = originalDistance p q a :=
    congrArg (fun t : ℝ => 1 - t^2) (originalMarkCosine_dilate p q a hs)
  have hhard (i : Fin 2) (j : Fin 3) : hardGap (s • p) (s • q) i j = hardGap p q i j := by
    simp only [hardGap, total_smul s hs.le, Pi.smul_apply, commonDirection_dilate hs]
  simp only [markDistance, horig, hardDistance, hhard]

private theorem lateMarkEntry_true (A : CollisionData) (c : Constants) (p : Shell 2)
    (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    markEntry A c true p q i j a = originalMarkWickSlot A c a i j (p,q) := by
  unfold markEntry originalMarkWickSlot
  rcases j a with ⟨d,e⟩ | u <;> simp

private theorem lateMarkEntry_false (A : CollisionData) (c : Constants) (p : Shell 2)
    (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    markEntry A c false p q i j a = addedMarkSlot A c p q a i j := by
  unfold markEntry addedMarkSlot
  rcases j a with ⟨d,e⟩ | u <;> simp

private def lateMarkSlotCurve (A : CollisionData) (c : Constants) (o : Bool)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) (y : ℝ) : ℂ :=
  Real.exp y • markEntry A c o (Real.exp y • p) (Real.exp y • q) i j a

private def lateMarkRelativeSlot (A : CollisionData) (c : Constants) (o : Bool) (order : ℕ)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) : ℂ :=
  if o then originalMarkWickLogSlot A c order a i j (p,q)
  else addedMarkRelativeLogSlot A c order p q a i j

private theorem lateMarkSlot_smooth (A : CollisionData) (c : Constants) (o : Bool)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) (order : ℕ)
    (hp : total p ∈ futureCone) :
    ContDiff ℝ order (lateMarkSlotCurve A c o p q a i j) := by
  cases o <;> unfold lateMarkSlotCurve
  · simpa only [lateMarkEntry_false] using
      contDiff_addedMarkLogSlot A c p q a i j hp order
  · simpa only [lateMarkEntry_true] using
      contDiff_originalMarkWickLogSlot A c p q a i j hp order

private theorem lateMarkRelative_eq_iteratedDeriv (A : CollisionData) (c : Constants) (o : Bool)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) (order : ℕ)
    (hp : total p ∈ futureCone) :
    lateMarkRelativeSlot A c o order p q a i j =
      iteratedDeriv order (lateMarkSlotCurve A c o p q a i j) 0 := by
  cases o <;> unfold lateMarkSlotCurve
  · simp only [lateMarkRelativeSlot, Bool.false_eq_true, ↓reduceIte, addedMarkRelativeLogSlot,
      hp, lateMarkEntry_false]
  · simpa only [lateMarkRelativeSlot, ↓reduceIte, lateMarkEntry_true] using
      originalMarkWickLogSlot_eq_iteratedDeriv A c order p q a i j hp

private theorem lateMarkScaledTotal {r : ℕ} (p : Shell r) (hp : total p = (1,0)) (y : ℝ) :
    total (Real.exp y • p) = (Real.exp y,0) := by
  rw [total_smul _ (Real.exp_nonneg y), hp]
  simp

private theorem lateMarkSlot_iteratedDeriv (A : CollisionData) (c : Constants) (o : Bool)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) (order : ℕ)
    (hp : total p = (1,0)) (y : ℝ) :
    iteratedDeriv order (lateMarkSlotCurve A c o p q a i j) y =
      Real.exp y • lateMarkRelativeSlot A c o order (Real.exp y • p) (Real.exp y • q) a i j := by
  have hP : total (Real.exp y • p) ∈ futureCone := by
    rw [lateMarkScaledTotal p hp y]
    simpa [futureCone] using Real.exp_pos y
  let f := lateMarkSlotCurve A c o p q a i j
  let g := lateMarkSlotCurve A c o (Real.exp y • p) (Real.exp y • q) a i j
  have he : (fun h => f (h+y)) = (Real.exp y) • g := by
    funext h
    simp only [f, g, lateMarkSlotCurve, Real.exp_add, Pi.smul_apply, smul_smul]
    rw [mul_comm (Real.exp y)]
  change iteratedDeriv order f y = _
  rw [← show iteratedDeriv order (fun h => f (h+y)) 0 = iteratedDeriv order f y by
    rw [iteratedDeriv_comp_add_const]; simp only [zero_add], he,
    iteratedDeriv_const_smul (lateMarkSlot_smooth A c o _ _ a i j order hP).contDiffAt,
    lateMarkRelative_eq_iteratedDeriv A c o _ _ a i j order hP]

private theorem lateMark_one_sub_log_le_inv {t : ℝ} (ht : 0 < t) : 1 - Real.log t ≤ t⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  linarith

private theorem lateMark_envelope_bound {δ m κ t ρ E C : ℝ} {b : ℕ}
    (hδ : 0 < δ) (hm : m ∈ Icc δ 1) (hκ : 0 < κ) (ht : t = κ*m)
    (ht₁ : t ≤ 1) (hρ : t^6 ≤ ρ) (hE : ρ = E/m) (hC : 0 ≤ C) :
    C*m^3*(1+|Real.log t|)^b/E ≤ (C*(κ⁻¹)^(6+b))/δ^(7+b) := by
  have hm₀ : 0 < m := hδ.trans_le hm.1
  have ht₀ : 0 < t := ht ▸ mul_pos hκ hm₀
  have hδt : κ*δ ≤ t := ht ▸ mul_le_mul_of_nonneg_left hm.1 hκ.le
  have hden : (κ*δ)^6*δ ≤ E := by
    have hρm : t^6*m ≤ E := (le_div_iff₀ hm₀).mp (hρ.trans_eq hE)
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hδt _) hm.1 hδ.le
      (pow_nonneg ht₀.le _)).trans hρm
  have hlog : 1+|Real.log t| ≤ (κ*δ)⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos ht₀.le ht₁), ← sub_eq_add_neg]
    exact (lateMark_one_sub_log_le_inv ht₀).trans (inv_anti₀ (mul_pos hκ hδ) hδt)
  have hnum : C*m^3*(1+|Real.log t|)^b ≤ C*((κ*δ)⁻¹)^b :=
    mul_le_mul (mul_le_of_le_one_right hC (pow_le_one₀ hm₀.le hm.2))
      (pow_le_pow_left₀ (by positivity) hlog _) (by positivity) hC
  have hden₀ : 0 < (κ*δ)^6*δ := by positivity
  calc
    _ ≤ (C*((κ*δ)⁻¹)^b) / ((κ*δ)^6*δ) :=
      div_le_div_of_nonneg_right hnum (hden₀.le.trans hden) |>.trans
        (div_le_div_of_nonneg_left (by positivity) hden₀ hden)
    _ = _ := by
      simp only [mul_pow, pow_add, inv_pow]
      field_simp

private theorem lateMarkRelative_bound (A : CollisionData) (c : Constants) (o : Bool) (order : ℕ)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ δ > (0 : ℝ), ∀ (p : Shell 2) (q : Shell 3)
      (a : Fin 3) (i : Spins 2) (j : Spins 3), total p ∈ futureCone → total p = total q →
      invariantMass (total p) ∈ Icc δ 1 →
      ‖lateMarkRelativeSlot A c o order p q a i j‖ ≤ C/δ^b := by
  cases o
  · obtain ⟨C,hC,b,h⟩ := exists_addedMarkRelativeLogSlot_envelopes A c order hR
    refine ⟨C*(c.vertex⁻¹)^(6+b), by positivity [vertex_pos c], 7+b, ?_⟩
    intro δ hδ p q a i j hp hcon hm
    simp only [lateMarkRelativeSlot, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : addedMarkRelativeLogSlot A c order p q a i j = 0
    · rw [hz, norm_zero]
      positivity [vertex_pos c]
    have ⟨hg, hb⟩ := (h p q a i j hp hcon).1 hz
    exact hb.trans (lateMark_envelope_bound hδ hm (vertex_pos c) rfl
      (hg.1.trans (hR.trans (by norm_num))) hg.2.1 (markedRho_eq_restSoftEnergy p q a) hC)
  · obtain ⟨C,hC,h⟩ := exists_originalMarkRelativeLogSlot_raw_envelope A c order hA
    refine ⟨C*(c.mass⁻¹)⁻¹^7, by positivity [planck_pos c], 8, ?_⟩
    intro δ hδ p q a i j hp hcon hm
    rcases originalMarkWickLogSlot_cases A c a i j with hz | ⟨u,v,he⟩
    · simp only [lateMarkRelativeSlot, ↓reduceIte, hz, Pi.zero_apply, norm_zero]
      positivity [planck_pos c]
    simp only [lateMarkRelativeSlot, ↓reduceIte, he, Complex.norm_real, Real.norm_eq_abs]
    let m := invariantMass (total p)
    let t := m/c.mass
    let ρ := markedRho p q a
    have hb := h p q a u v hp hcon
    change |originalMarkRelativeLogSlot A c order p q a u v| ≤
      (if t ≤ 1/2 ∧ t^6 ≤ ρ ∧ ρ ≤ t^4 then C*m^3*(1+|Real.log t|)/restSoftEnergy (total p) (q a)
       else 0) at hb
    split_ifs at hb with hg
    · have hbound := lateMark_envelope_bound (b := 1) hδ hm (inv_pos.mpr (planck_pos c))
        (show t = c.mass⁻¹*m by simp only [t, div_eq_mul_inv, mul_comm])
        (hg.1.trans (by norm_num)) hg.2.1 (markedRho_eq_restSoftEnergy p q a) hC
      exact hb.trans (by simpa only [pow_one] using hbound)
    · exact hb.trans (by positivity [planck_pos c])

private theorem lateMark_uniform_slot_jet (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (o : Bool)
      (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3),
      total p = (1,0) → total q = (1,0) →
      LateRestJet δ 1 (C/δ^b) (lateMarkSlotCurve A c o p q a i j) := by
  choose C hC b hB using fun z : Bool × Fin 2 =>
    lateMarkRelative_bound A c z.1 z.2 hA hR
  let B := ∑ z, C z
  let N := ∑ z, b z
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun z _ => hC z
  refine ⟨B, hB₀, N, ?_⟩
  intro δ hδ o p q a i j hp hq y hy
  have hpy : total (Real.exp y • p) = (Real.exp y,0) := lateMarkScaledTotal p hp y
  have hqy : total (Real.exp y • q) = (Real.exp y,0) := lateMarkScaledTotal q hq y
  have hP : total (Real.exp y • p) ∈ futureCone := by
    rw [hpy]
    simpa [futureCone] using Real.exp_pos y
  have hm : invariantMass (total (Real.exp y • p)) ∈ Icc δ 1 := by
    rwa [hpy, invariantMass_rest _ (Real.exp_nonneg y)]
  have hder (u : Fin 2) :
      ‖iteratedDeriv u (lateMarkSlotCurve A c o p q a i j) y‖ ≤ B/δ^N := by
    rw [lateMarkSlot_iteratedDeriv A c o p q a i j _ hp, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg y)]
    have hCB : C (o,u) ≤ B := Finset.single_le_sum (fun z _ => hC z) (Finset.mem_univ _)
    have hbN : b (o,u) ≤ N := Finset.single_le_sum (fun z _ => Nat.zero_le (b z)) (Finset.mem_univ _)
    calc
      _ ≤ ‖lateMarkRelativeSlot A c o u (Real.exp y • p) (Real.exp y • q) a i j‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hy.2
      _ ≤ C (o,u)/δ^(b (o,u)) := hB (o,u) δ hδ.1 _ _ a i j hP (hpy.trans hqy.symm) hm
      _ ≤ B/δ^N := (div_le_div_of_nonneg_right hCB (pow_nonneg hδ.1.le _)).trans
        (div_le_div_of_nonneg_left hB₀ (pow_pos hδ.1 _) (pow_le_pow_of_le_one hδ.1.le hδ.2 hbN))
  have hP₁ : total p ∈ futureCone := hp ▸ unitOccupationTotal_future
  exact ⟨(lateMarkSlot_smooth A c o p q a i j 1 hP₁).contDiffAt,
    by simpa only [Fin.val_zero, iteratedDeriv_zero] using hder 0,
    by simpa only [Fin.val_one, iteratedDeriv_one] using hder 1⟩

private theorem lateMark_band_index_aux {m κ L : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hL : 0 < L) {k : ℕ} (h : κ*m < Real.exp (1-(4 : ℝ)^k/L)) :
    (4 : ℝ)^k * m ≤ L/κ := by
  have hv := (Real.log_lt_iff_lt_exp (mul_pos hκ hm)).mpr h
  have hi : (4 : ℝ)^k/L ≤ (κ*m)⁻¹ :=
    (show (4 : ℝ)^k/L ≤ 1 - Real.log (κ*m) by linarith).trans
      (lateMark_one_sub_log_le_inv (mul_pos hκ hm))
  calc
    _ ≤ (L*(κ*m)⁻¹)*m := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hL).mp hi |>.trans_eq (mul_comm _ L)) hm.le
    _ = _ := by field_simp

private theorem lateMark_band_index (A : CollisionData) (c : Constants) (d : Data) :
    ∃ D ≥ (1 : ℝ), ∀ (k : ℕ) (o : Bool) (p : Shell 2) (q : Shell 3)
      (i : Spins 2) (j : Spins 3), 0 < invariantMass (total p) → k ≠ 0 →
      weightedMark A c o (d.angular k) p q i j ≠ 0 →
      (4 : ℝ)^k * invariantMass (total p) ≤ D := by
  obtain ⟨L, hL, hOrg⟩ := lowerClock_originalMark_band_mass d A c
  obtain ⟨R, hR, hAdd⟩ := lowerClock_addedMark_band_mass d A c
  let D := max 1 (max (L/c.mass⁻¹) (R/c.vertex))
  refine ⟨D, le_max_left _ _, ?_⟩
  intro k o p q i j hm hk hn
  obtain ⟨a, ha⟩ : ∃ a : Fin 3,
      (d.angular k (markDistance o p q a) : ℂ) * markEntry A c o p q i j a ≠ 0 := by
    by_contra! hz
    exact hn (Finset.sum_eq_zero fun a _ => hz a)
  have hweight : d.angular k (markDistance o p q a) ≠ 0 :=
    Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul ha)
  have hentry := right_ne_zero_of_mul ha
  cases o
  · have hwindow : markedWindow A c p q a ≠ 0 := by
      intro hz
      apply hentry
      unfold markEntry
      rcases j a with uv | u <;> simp [hz]
    have hb := hAdd k p q a hm hk (by simpa only [markDistance, Bool.false_eq_true, ↓reduceIte]
      using hweight) hwindow
    exact (lateMark_band_index_aux hm (vertex_pos c) hR hb).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · rw [lateMarkEntry_true] at hentry
    rcases originalMarkWickSlot_eq_zero_or_originalMark A c a i j with he | ⟨u,v,he⟩
    · exact (hentry (by simp only [he, Pi.zero_apply])).elim
    have horiginal : originalMark A c p q a u v ≠ 0 := by
      simpa only [he, Complex.ofReal_ne_zero] using hentry
    have hmass : 0 < invariantMass (total p) / c.mass := div_pos hm (planck_pos c)
    have hb := hOrg k p q a u v hmass hk (by simpa only [markDistance, ↓reduceIte]
      using hweight) horiginal
    have ht : c.mass⁻¹ * invariantMass (total p) <
        Real.exp (1-(4 : ℝ)^k/L) := by simpa only [div_eq_mul_inv, mul_comm] using hb
    exact (lateMark_band_index_aux hm (inv_pos.mpr (planck_pos c)) hL ht).trans
      ((le_max_left _ _).trans (le_max_right _ _))

private theorem lateMark_weighted_jet (A : CollisionData) (c : Constants) (d : Data)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (k : ℕ) (o : Bool)
      (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3),
      total p = (1,0) → total q = (1,0) →
      LateRestJet δ 1 (C/δ^b) (lateRestCurve (m:=0) (l:=1) (weightedMark A c o (d.angular k)) p q i j) := by
  obtain ⟨C,hC,b,h⟩ := lateMark_uniform_slot_jet A c hA hR
  refine ⟨3*C, by positivity, b, ?_⟩
  intro δ hδ k o p q i j hp hq y hy
  let B (a : Fin 3) := d.angular k (markDistance o p q a)
  let f (a : Fin 3) := lateMarkSlotCurve A c o p q a i j
  have he : lateRestCurve (m:=0) (l:=1) (weightedMark A c o (d.angular k)) p q i j =
      (fun t => ∑ a, B a • f a t) := by
    funext t
    simp only [lateRestCurve, Nat.zero_add, pow_one, weightedMark, lateMarkDistance_dilate o p q _
      (Real.exp_pos t), Finset.mul_sum, B, f, lateMarkSlotCurve, Complex.real_smul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [he]
  have hdiff (a : Fin 3) : ContDiffAt ℝ 1 (fun t => B a • f a t) y :=
    ContDiffAt.const_smul (B a) (h δ hδ o p q a i j hp hq y hy).1
  have hdiff' (a : Fin 3) : DifferentiableAt ℝ (f a) y :=
    (h δ hδ o p q a i j hp hq y hy).1.differentiableAt (by norm_num)
  have hsum (v : Fin 3 → ℂ) (hv : ∀ a, ‖v a‖ ≤ C/δ^b) :
      ‖∑ a, B a • v a‖ ≤ (3*C)/δ^b := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a : Fin 3, C/δ^b := Finset.sum_le_sum fun a _ => by
        rw [norm_smul, Real.norm_of_nonneg (d.nonneg _ _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (lowerClock_angular_le_one d _ _)).trans (hv a)
      _ = _ := by simp [nsmul_eq_mul, mul_div_assoc]
  refine ⟨ContDiffAt.sum (fun a _ => hdiff a), ?_, ?_⟩
  · exact hsum (fun a => f a y) fun a => (h δ hδ o p q a i j hp hq y hy).2.1
  · rw [deriv_fun_sum (fun a _ => (hdiff a).differentiableAt (by norm_num))]
    have hd (a : Fin 3) : deriv (fun t => B a • f a t) y = B a • deriv (f a) y :=
      deriv_const_smul (B a) (hdiff' a)
    simp_rw [hd]
    exact hsum (fun a => deriv (f a) y) fun a => (h δ hδ o p q a i j hp hq y hy).2.2

/-- A common summable logarithmic first-jet bound for the original and added marks. -/
theorem late_mark_price (A : CollisionData) (c : Constants) (d : Data)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∃ F : ℕ → ℝ, Summable F ∧ (∑' k, F k) ≤ C/δ^b ∧ ∀ k, 0 ≤ F k ∧
        ∀ (o : Bool) (p : Shell 2) (q : Shell 3), total p = (1,0) → total q = (1,0) →
          (∀ a, p a ≠ 0) → (∀ a, q a ≠ 0) → ∀ i j,
            LateRestJet δ 1 (F k)
              (lateRestCurve (m:=0) (l:=1) (weightedMark A c o (d.angular k)) p q i j) := by
  obtain ⟨C,hC,b,h⟩ := lateMark_weighted_jet A c d hA hR
  obtain ⟨D,hD,hindex⟩ := lateMark_band_index A c d
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨b+1, (2*D*C)*(4/3), by positivity, ?_⟩
  intro δ hδ
  let G (k : ℕ) := (2*D*C)/δ^(b+1) * dyad k
  have hgeom : ‖(4 : ℝ)⁻¹‖ < 1 := by norm_num
  have hGsum : Summable G := (summable_geometric_of_norm_lt_one hgeom).mul_left _
  refine ⟨G, hGsum, ?_, ?_⟩
  · apply le_of_eq
    simp only [G, dyad, tsum_mul_left, tsum_geometric_of_norm_lt_one hgeom]
    norm_num; ring
  intro k
  have hG : 0 ≤ G k := by
    unfold G dyad
    exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg hδ.1.le _))
      (pow_nonneg (by norm_num) _)
  refine ⟨hG, ?_⟩
  intro o p q hp hq _ _ i j y hy
  let f := lateRestCurve (m:=0) (l:=1) (weightedMark A c o (d.angular k)) p q i j
  have hj := h δ hδ k o p q i j hp hq y hy
  change ContDiffAt ℝ 1 f y ∧ ‖f y‖ ≤ G k ∧ ‖deriv f y‖ ≤ G k
  refine ⟨hj.1, ?_⟩
  by_cases hk : (4 : ℝ)^k ≤ 2*D/δ
  · have hle : C/δ^b ≤ G k := by
      have hk' := (le_div_iff₀ hδ.1).mp hk
      unfold G dyad
      rw [inv_pow, ← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) k)).mpr
      change C/δ^b * 4^k ≤ (2*D*C)/δ^(b+1)
      apply (le_div_iff₀ (pow_pos hδ.1 (b+1))).mpr
      rw [pow_succ]
      calc
        _ = C * ((4 : ℝ)^k * δ) := by field_simp [hδ.1.ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_left hk' hC).trans_eq (by ring)
    exact ⟨hj.2.1.trans hle, hj.2.2.trans hle⟩
  · have hk₀ : k ≠ 0 := by
      intro he
      apply hk
      rw [he, pow_zero]
      apply (le_div_iff₀ hδ.1).mpr
      linarith [hδ.2]
    have hn : ∀ᶠ z in 𝓝 y, δ/2 < Real.exp z :=
      Real.continuous_exp.continuousAt.eventually (Ioi_mem_nhds (by linarith [hy.1, hδ.1]))
    have hf : f =ᶠ[𝓝 y] (0 : ℝ → ℂ) := hn.mono fun z hz => by
      have hm : invariantMass (total (Real.exp z • p)) = Real.exp z := by
        rw [lateMarkScaledTotal p hp, invariantMass_rest _ (Real.exp_nonneg z)]
      have hzero : weightedMark A c o (d.angular k) (Real.exp z • p) (Real.exp z • q) i j = 0 := by
        by_contra hne
        have hm₀ : 0 < invariantMass (total (Real.exp z • p)) := by rw [hm]; exact Real.exp_pos z
        have hb := hindex k o (Real.exp z • p) (Real.exp z • q) i j hm₀ hk₀ hne
        rw [hm] at hb
        have hmul := mul_lt_mul_of_pos_left hz (pow_pos (by norm_num : (0 : ℝ) < 4) k)
        apply hk
        apply (le_div_iff₀ hδ.1).mpr
        linarith only [hmul, hb]
      simp [f, lateRestCurve, hzero]
    simpa only [hf.eq_of_nhds, Pi.zero_apply, hf.deriv_eq, deriv_zero, norm_zero, and_self] using hG

end QG.Scalar.Scattering
