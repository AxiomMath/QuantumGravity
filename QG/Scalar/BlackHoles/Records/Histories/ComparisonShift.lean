import QG.Scalar.BlackHoles.Records.Histories.OccupationShift
import QG.Scalar.BlackHoles.Records.Histories.ComparisonUniqueness
import QG.Scalar.BlackHoles.Records.Histories.EnergyBalance

/-! First and second offset differences for the coherent transfer, preserving
orthogonality of histories and residual labels before taking any error bound. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open Canonical.BH.Driven (GuideComparison Load)
open Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}
variable {a : Load A i h d s₀ ε δ} {D₀ : Receiver t L P} {z : Draw t}

private abbrev History (t : Schedule F d R s₀) :=
  Σ π : Path t, Fin (D d R (endLevel t π))

private def historyLift (I : GuideComparison a D₀ z) (ρ : ℝ) (p : History t) :
    (Dits a.old).E →ₗ[ℂ] I.Y.E :=
  (pairWith I.divide (I.env (endLevel t p.1) p.2)).toLinearMap.comp
    (I.offsetGuide ρ p.1).toLinearMap

private def historyAssembly (I : GuideComparison a D₀ z)
    (G : History t → (Dits a.old).E →ₗ[ℂ] I.Y.E) :
    (History t → (Dits a.old).E) →ₗ[ℂ] I.Y.E :=
  ∑ p, (G p).comp (LinearMap.proj p)

private theorem historyAssembly_apply (I : GuideComparison a D₀ z)
    (G : History t → (Dits a.old).E →ₗ[ℂ] I.Y.E)
    (v : History t → (Dits a.old).E) :
    historyAssembly I G v = ∑ p, G p (v p) := by
  simp [historyAssembly, LinearMap.sum_apply]

private def historyInput (a : Load A i h d s₀ ε δ) (z : Draw t) (ρ : ℝ) (v : Letters.E)
    (p : History t) : (Dits a.old).E :=
  WithLp.toLp 2 (fun l => a.amplitudes t z v l p.1 p.2 ρ)

private theorem historyInput_expand (ρ : ℝ) (v : Letters.E) (p : History t) :
    historyInput a z ρ v p =
      ∑ l : Fin a.old, a.amplitudes t z v l p.1 p.2 ρ • ket l := by
  symm
  exact (EuclideanSpace.basisFun (Fin a.old) ℂ).sum_repr (historyInput a z ρ v p)

private theorem transfer_historyAssembly (I : GuideComparison a D₀ z) (ρ : ℝ) (v : Letters.E) :
    I.transfer ρ v = historyAssembly I (historyLift I ρ) (historyInput a z ρ v) := by
  rw [I.coherent, historyAssembly_apply, Fintype.sum_sigma]
  simp only [historyInput_expand, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro π _
  simp only [← Fin.sum_univ_eq_sum_range]
  rfl

private theorem historyLift_cross (I : GuideComparison a D₀ z) (W : Window D₀ ε)
    {ρ σ : ℝ} (hρ : ρ ∈ Set.Icc (-width R) (width R)) (hσ : σ ∈ Set.Icc (-width R) (width R))
    {p q : History t} (hne : p ≠ q) (v u : (Dits a.old).E) :
    ⟪historyLift I ρ p v, historyLift I σ q u⟫_ℂ = 0 := by
  change ⟪I.divide.pair (I.offsetGuide ρ p.1 v) _, I.divide.pair (I.offsetGuide σ q.1 u) _⟫_ℂ = 0
  rw [I.divide.inner]
  by_cases he : p.1 = q.1
  · obtain ⟨π, j⟩ := p
    obtain ⟨τ, k⟩ := q
    change π = τ at he
    subst τ
    have hjk : j.val ≠ k.val := fun hk => hne (by cases Fin.ext hk; rfl)
    rw [I.leftOver (endLevel t π) (Nat.sub_le _ _) j.val j.isLt
      (endLevel t π) (Nat.sub_le _ _) k.val k.isLt]
    simp [hjk]
  · rw [comparison_offsetGuide_eq I W hρ, comparison_offsetGuide_eq I W hσ,
      offsetGuide_occupation_cross D₀ I.oldInput W hρ hσ he, zero_mul]

private theorem history_env_norm (I : GuideComparison a D₀ z) (p : History t) :
    ‖I.env (endLevel t p.1) p.2‖ = 1 := by
  have hv := I.leftOver (endLevel t p.1) (Nat.sub_le _ _) p.2.val p.2.isLt
    (endLevel t p.1) (Nat.sub_le _ _) p.2.val p.2.isLt
  simp only [ite_true] at hv
  have hh : ‖I.env (endLevel t p.1) p.2‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv, RCLike.one_re]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow 2).symm)

private theorem historyLift_norm (I : GuideComparison a D₀ z) (ρ : ℝ)
    (p : History t) (v : (Dits a.old).E) :
    ‖historyLift I ρ p v‖ = ‖v‖ := by
  change ‖I.divide.pair (I.offsetGuide ρ p.1 v) (I.env (endLevel t p.1) p.2)‖ = ‖v‖
  rw [pairNorm, LinearIsometry.norm_map, history_env_norm I p, mul_one]

private theorem historyAssembly_norm_sq (I : GuideComparison a D₀ z)
    (G : History t → (Dits a.old).E →ₗ[ℂ] I.Y.E)
    (u : History t → (Dits a.old).E)
    (hG : ∀ p q : History t, p ≠ q → ⟪G p (u p), G q (u q)⟫_ℂ = 0) :
    ‖historyAssembly I G u‖ ^ 2 = ∑ p, ‖G p (u p)‖ ^ 2 := by
  rw [historyAssembly_apply, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp only [inner_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  · intro q _ hq
    simpa using congrArg RCLike.re (hG p q hq.symm)
  · simp

private theorem historyAssembly_bound (I : GuideComparison a D₀ z)
    (G : History t → (Dits a.old).E →ₗ[ℂ] I.Y.E) (u : History t → (Dits a.old).E)
    (hG : ∀ p q : History t, p ≠ q → ⟪G p (u p), G q (u q)⟫_ℂ = 0)
    {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (hcontrol : ∀ p, ‖G p (u p)‖ ≤ C * ‖u p‖)
    (hu : (∑ p, ‖u p‖ ^ 2) ≤ T ^ 2) :
    ‖historyAssembly I G u‖ ≤ C * T := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC hT)
  rw [historyAssembly_norm_sq I G u hG, mul_pow]
  calc
    _ ≤ ∑ p, C ^ 2 * ‖u p‖ ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcontrol p) 2
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

private theorem historyInput_norm_sq (ρ : ℝ) (v : Letters.E) :
    (∑ p, ‖historyInput a z ρ v p‖ ^ 2) = ‖v‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hv : (↑(‖v‖ ^ 2) : ℂ) = ⟪v,v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow _ _
  rw [Complex.ofReal_sum, hv, ← loadedPair_sum t a
    ((zero_lt_one.trans A.floor).trans_le h) z v v ρ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold loadedPair
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (EuclideanSpace.basisFun (Fin a.old) ℂ).sum_sq_norm_inner_right, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [EuclideanSpace.basisFun_inner, Complex.sq_norm, ← Complex.mul_conj]
  rfl

private theorem historyInput_sub_control (ρ σ : ℝ) (v : Letters.E) (hv : ‖v‖ = 1) :
    (∑ p, ‖(historyInput a z ρ v - historyInput a z σ v) p‖ ^ 2) ≤
      (R ^ ε * |ρ - σ|) ^ 2 := by
  let q (π : Path t) (j : ℕ) := ∑ l : Fin a.old,
    ‖a.amplitudes t z v l π j ρ - a.amplitudes t z v l π j σ‖ ^ 2
  rw [Fintype.sum_sigma]
  have he (p : History t) : ‖(historyInput a z ρ v - historyInput a z σ v) p‖ ^ 2 =
      q p.1 p.2 := by
    rw [← (EuclideanSpace.basisFun (Fin a.old) ℂ).sum_sq_norm_inner_right]
    simp only [EuclideanSpace.basisFun_inner, Pi.sub_apply, PiLp.sub_apply, q, historyInput]
  simp only [he]
  change (∑ π : Path t, ∑ j : Fin (D d R (endLevel t π)), q π j.val) ≤ _
  simp_rw [Fin.sum_univ_eq_sum_range]
  rw [mul_pow, sq_abs, ← Real.rpow_mul_natCast ((zero_lt_one.trans A.floor).trans_le h).le ε 2,
    Nat.cast_ofNat, mul_comm (R ^ _), mul_comm ε 2]
  exact loadedPair_shift t a ((zero_lt_one.trans A.floor).trans_le h) z v hv ρ σ

/-- The centered fourth moment of the input cells, measured on the actual
old/residual splitting of the admitted column. -/
def comparisonCellFourth (a : Load A i h d s₀ ε δ) (v : Letters.E) : ℝ :=
  ∑ j : Fin a.rem, (a.cell j - massLevel d R s₀) ^ 4 *
    (ev (a.ψ v) (a.split.right.pull (diag j))).re

private theorem historyInput_symmetric_control (ρ : ℝ) (v : Letters.E) {K : ℝ}
    (hK : comparisonCellFourth a v ≤ K ^ 2) :
    (∑ p, ‖(historyInput a z ρ v + historyInput a z (-ρ) v -
      (2 : ℂ) • historyInput a z 0 v) p‖ ^ 2) ≤ (K * ρ ^ 2) ^ 2 := by
  let q (π : Path t) (j : ℕ) := ∑ l : Fin a.old,
    ‖a.amplitudes t z v l π j ρ + a.amplitudes t z v l π j (-ρ) -
      2 * a.amplitudes t z v l π j 0‖ ^ 2
  rw [Fintype.sum_sigma]
  have he (p : History t) :
      ‖(historyInput a z ρ v + historyInput a z (-ρ) v - (2 : ℂ) • historyInput a z 0 v) p‖ ^ 2 =
        q p.1 p.2 := by
    rw [← (EuclideanSpace.basisFun (Fin a.old) ℂ).sum_sq_norm_inner_right]
    simp only [EuclideanSpace.basisFun_inner, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, historyInput]
  simp only [he]
  change (∑ π : Path t, ∑ j : Fin (D d R (endLevel t π)), q π j.val) ≤ _
  simp_rw [Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ρ ^ 4 * comparisonCellFourth a v :=
      loadedPair_symmetric_shift t a ((zero_lt_one.trans A.floor).trans_le h) z v ρ
    _ ≤ ρ ^ 4 * K ^ 2 := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

private theorem historyInput_zero (p : History t) (hp : Driven.probability t p.1 = 0)
    (ρ : ℝ) (v : Letters.E) : historyInput a z ρ v p = 0 := by
  apply PiLp.ext
  intro l
  exact loaded_amplitude_eq_zero t a ((zero_lt_one.trans A.floor).trans_le h)
    z p.1 hp v ρ _ p.2.isLt l


/-- Transport the window estimates through the coherent amplitudes for any
certified comparison. Only supported histories enter the guide budgets. -/
theorem comparison_transfer_shift (I : GuideComparison a D₀ z) (W : Window D₀ ε)
    {g j K : ℝ} (hg : 0 ≤ g) (hj : 0 ≤ j) (hK : 0 ≤ K)
    (hfirst : ∀ σ ∈ Set.Icc (-width R) (width R), ∀ π : Path t,
      Driven.probability t π ≠ 0 → ∀ u : (Dits a.old).E,
      ‖offsetGuide D₀ I.oldInput W σ π u - offsetGuide D₀ I.oldInput W 0 π u‖ ≤
        g * |σ| * ‖u‖)
    (hsecond : ∀ σ ∈ Set.Icc (-width R) (width R), ∀ π : Path t,
      Driven.probability t π ≠ 0 → ∀ u : (Dits a.old).E,
      ‖offsetGuide D₀ I.oldInput W σ π u + offsetGuide D₀ I.oldInput W (-σ) π u -
          (2 : ℂ) • offsetGuide D₀ I.oldInput W 0 π u‖ ≤ j * σ ^ 2 * ‖u‖)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-width R) (width R))
    (v : Letters.E) (hv : ‖v‖ = 1) (hcell : comparisonCellFourth a v ≤ K ^ 2) :
    ‖I.transfer ρ v - I.transfer 0 v‖ ≤ (R ^ ε + g) * |ρ| ∧
      ‖I.transfer ρ v + I.transfer (-ρ) v - (2 : ℂ) • I.transfer 0 v‖ ≤
        (K + 2 * g * R ^ ε + j) * ρ ^ 2 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hwidth : 0 ≤ width R := Real.rpow_nonneg hR.le _
  have h₀ : 0 ∈ Set.Icc (-width R) (width R) := ⟨neg_nonpos.mpr hwidth, hwidth⟩
  have hneg : -ρ ∈ Set.Icc (-width R) (width R) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  let U := historyLift I
  let a₀ := historyInput a z 0 v
  let aPos := historyInput a z ρ v
  let aNeg := historyInput a z (-ρ) v
  let E := historyAssembly I
  have hunit (σ : ℝ) (hσ : σ ∈ Set.Icc (-width R) (width R))
      (u : History t → (Dits a.old).E) {T : ℝ} (hT : 0 ≤ T)
      (hu : ∑ p, ‖u p‖ ^ 2 ≤ T ^ 2) :
      ‖E (U σ) u‖ ≤ T := by
    simpa only [one_mul] using historyAssembly_bound I (U σ) u
      (fun p q hpq => historyLift_cross I W hσ hσ hpq _ _)
      zero_le_one hT (fun p => (historyLift_norm I σ p (u p)).le.trans_eq (one_mul _).symm) hu
  have hfirst' (σ : ℝ) (hσ : σ ∈ Set.Icc (-width R) (width R))
      (u : History t → (Dits a.old).E) {T : ℝ} (hT : 0 ≤ T)
      (hu : ∑ p, ‖u p‖ ^ 2 ≤ T ^ 2)
      (hsupp : ∀ p, Driven.probability t p.1 = 0 → u p = 0) :
      ‖E (U σ - U 0) u‖ ≤ g * |σ| * T := by
    apply historyAssembly_bound I (U σ - U 0) u _ (mul_nonneg hg (abs_nonneg σ)) hT _ hu
    · intro p q hpq
      simp only [U, Pi.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
        historyLift_cross I W hσ hσ hpq, historyLift_cross I W hσ h₀ hpq,
        historyLift_cross I W h₀ hσ hpq, historyLift_cross I W h₀ h₀ hpq, sub_zero]
    · intro p
      by_cases hp : Driven.probability t p.1 = 0
      · simp [hsupp p hp]
      change ‖pairWith I.divide (I.env (endLevel t p.1) p.2) (I.offsetGuide σ p.1 (u p)) -
        pairWith I.divide (I.env (endLevel t p.1) p.2) (I.offsetGuide 0 p.1 (u p))‖ ≤ _
      rw [← map_sub]
      change ‖I.divide.pair _ _‖ ≤ _
      rw [pairNorm, history_env_norm I p, mul_one, comparison_offsetGuide_eq I W hσ, comparison_offsetGuide_eq I W h₀]
      exact hfirst σ hσ p.1 hp (u p)
  have hsecond' :
      ‖E (U ρ + U (-ρ) - (2 : ℂ) • U 0) a₀‖ ≤ j * ρ ^ 2 := by
    have h := historyAssembly_bound I (U ρ + U (-ρ) - (2 : ℂ) • U 0) a₀
      (C := j * ρ ^ 2) (T := 1)
    rw [mul_one] at h
    apply h _ (mul_nonneg hj (sq_nonneg _)) zero_le_one _ ((historyInput_norm_sq (a := a)
      (z := z) 0 v).trans_le (by rw [hv]))
    · intro p q hpq
      simp only [U, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, historyLift_cross I W hρ hρ hpq,
        historyLift_cross I W hρ hneg hpq, historyLift_cross I W hρ h₀ hpq,
        historyLift_cross I W hneg hρ hpq, historyLift_cross I W hneg hneg hpq,
        historyLift_cross I W hneg h₀ hpq, historyLift_cross I W h₀ hρ hpq,
        historyLift_cross I W h₀ hneg hpq, historyLift_cross I W h₀ h₀ hpq,
        mul_zero, zero_add, sub_zero]
    · intro p
      by_cases hp : Driven.probability t p.1 = 0
      · simp [a₀, historyInput_zero p hp]
      let V := pairWith I.divide (I.env (endLevel t p.1) p.2)
      let u := a₀ p
      change ‖V (I.offsetGuide ρ p.1 u) + V (I.offsetGuide (-ρ) p.1 u) -
        (2 : ℂ) • V (I.offsetGuide 0 p.1 u)‖ ≤ _
      rw [← map_smul, ← map_add, ← map_sub]
      change ‖I.divide.pair _ _‖ ≤ _
      rw [pairNorm, history_env_norm I p, mul_one, comparison_offsetGuide_eq I W hρ, comparison_offsetGuide_eq I W hneg,
        comparison_offsetGuide_eq I W h₀]
      exact hsecond ρ hρ p.1 hp u
  have hbase : ∑ p, ‖a₀ p‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (historyInput_norm_sq (a := a) (z := z) 0 v).trans_le (by rw [hv])
  have hp : ∑ p, ‖(aPos - a₀) p‖ ^ 2 ≤ (R ^ ε * |ρ|) ^ 2 := by
    simpa only [sub_zero] using historyInput_sub_control (a := a) (z := z) ρ 0 v hv
  have hm : ∑ p, ‖(aNeg - a₀) p‖ ^ 2 ≤ (R ^ ε * |ρ|) ^ 2 := by
    simpa only [sub_zero, abs_neg] using historyInput_sub_control (a := a) (z := z) (-ρ) 0 v hv
  have hA : 0 ≤ R ^ ε * |ρ| := mul_nonneg (Real.rpow_nonneg hR.le _) (abs_nonneg _)
  have hfirst_form : I.transfer ρ v - I.transfer 0 v =
      E (U ρ) (aPos - a₀) + E (U ρ - U 0) a₀ := by
    rw [transfer_historyAssembly I ρ v, transfer_historyAssembly I 0 v]
    simp only [E, U, aPos, a₀, historyAssembly_apply, Pi.sub_apply,
      LinearMap.sub_apply, map_sub, Finset.sum_sub_distrib]
    abel
  have hsecond_form : I.transfer ρ v + I.transfer (-ρ) v - (2 : ℂ) • I.transfer 0 v =
      E (U 0) (aPos + aNeg - (2 : ℂ) • a₀) + E (U ρ - U 0) (aPos - a₀) +
        E (U (-ρ) - U 0) (aNeg - a₀) + E (U ρ + U (-ρ) - (2 : ℂ) • U 0) a₀ := by
    rw [transfer_historyAssembly I ρ v, transfer_historyAssembly I (-ρ) v, transfer_historyAssembly I 0 v]
    simp only [E, U, aPos, aNeg, a₀, historyAssembly_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      map_sub, map_add, map_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
    module
  constructor
  · rw [hfirst_form]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ R ^ ε * |ρ| + g * |ρ| * 1 :=
        add_le_add (hunit ρ hρ _ hA hp) (hfirst' ρ hρ a₀ zero_le_one hbase
          (fun p hp => historyInput_zero p hp 0 v))
      _ = _ := by ring
  · rw [hsecond_form]
    have hp' := hfirst' ρ hρ (aPos - a₀) hA hp (fun p hz => by
      simp only [aPos, a₀, Pi.sub_apply, historyInput_zero p hz, sub_zero])
    have hm' := hfirst' (-ρ) hneg (aNeg - a₀) hA hm (fun p hz => by
      simp only [aNeg, a₀, Pi.sub_apply, historyInput_zero p hz, sub_zero])
    have hz := hunit 0 h₀ (aPos + aNeg - (2 : ℂ) • a₀) (mul_nonneg hK (sq_nonneg _))
      (historyInput_symmetric_control (a := a) (z := z) ρ v hcell)
    calc
      _ ≤ ‖E (U 0) (aPos + aNeg - (2 : ℂ) • a₀)‖ + ‖E (U ρ - U 0) (aPos - a₀)‖ +
          ‖E (U (-ρ) - U 0) (aNeg - a₀)‖ + ‖E (U ρ + U (-ρ) - (2 : ℂ) • U 0) a₀‖ :=
        by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ K * ρ ^ 2 + g * |ρ| * (R ^ ε * |ρ|) + g * |-ρ| * (R ^ ε * |ρ|) + j * ρ ^ 2 :=
        add_le_add (add_le_add (add_le_add hz hp') hm') hsecond'
      _ = _ := by
        rw [abs_neg]
        linear_combination (2 * g * R ^ ε) * sq_abs ρ

end QG.Scalar.Records
