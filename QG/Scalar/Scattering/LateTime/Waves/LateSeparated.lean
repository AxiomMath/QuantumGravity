import QG.Scalar.Scattering.LateTime.Waves.LateTent
import QG.Scalar.Scattering.LateTime.Waves.LateTentProduct
import QG.Scalar.Scattering.LateTime.Waves.LateScreenLeg
import QG.Scalar.Scattering.LateTime.Waves.LateScreenRecover
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Boson.Products

/-! Approximation of an ordered annular sector by products of screened legs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests

private theorem lateSeparated_box_norm {n : ℕ} {u : Sector n} {M : ℝ}
    (hM : 0 ≤ M) (hL2 : ∀ a, MemLp (fun k => u k a) 2 volume)
    (hOutside : ∀ k, k ∉ Metric.closedBall (0 : Shell n) 1 → u k = 0)
    (hSize : ∀ᵐ k ∂volume, ∀ a, ‖u k a‖ ≤ M) :
    normSector u ≤
      Real.sqrt ((volume : Measure (Shell n)).real (Metric.closedBall 0 1) *
        Fintype.card (Spins n)) * M := by
  let U := Metric.closedBall (0 : Shell n) 1
  let N := (Fintype.card (Spins n) : ℝ)
  let W := (volume : Measure (Shell n)).real U * N
  have hInt : Integrable (fun k => ∑ a : Spins n, ‖u k a‖^2) volume :=
    integrable_finsetSum _ fun a _ => (hL2 a).integrable_norm_pow (by decide)
  have hZero : ∀ᵐ k ∂volume, k ∉ U → (∑ a : Spins n, ‖u k a‖^2) = 0 :=
    Eventually.of_forall fun k hk => by simp [hOutside k hk]
  have hSq : (sectorInner u u).re ≤ W*M^2 := by
    rw [sectorInner_diag_re, ← setIntegral_eq_integral_of_ae_compl_eq_zero hZero]
    calc
      _ ≤ ∫ _ in U, N * M^2 ∂volume := by
        apply integral_mono_ae hInt.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
        filter_upwards [ae_restrict_of_ae hSize] with k hk
        calc
          _ ≤ ∑ _a : Spins n, M^2 := Finset.sum_le_sum fun a _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hk a) 2
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; unfold W; ring
  exact (Real.sqrt_le_sqrt hSq).trans_eq
    (by rw [Real.sqrt_mul (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)), Real.sqrt_sq hM])

/-- Separated approximation on the Lebesgue shell. The constant depends
only on the number of legs, uniformly over the annulus and mesh size. -/
theorem late_separated (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {δ B μ D : ℝ} {v : Sector n},
      δ ∈ Ioc (0 : ℝ) 1 → μ ∈ Ioc (0 : ℝ) δ → B+μ ≤ 1 → 0 ≤ D →
      Ordered v →
      (∀ k a, ‖v k a‖ ≤ D) →
      (∀ k k' a, ‖v k a - v k' a‖ ≤ D*‖k-k'‖) →
      (∀ k, v k ≠ 0 → ∀ l, ‖k l‖ ∈ Icc (2*δ) B) →
      ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℂ) (g : ι → Fin n → Amp),
        (∑ i, ‖b i‖) ≤ C*D/μ^(3*n) ∧
        (∀ i l, LateLeg (g i l) δ (C/(μ^4*δ))) ∧
        (∀ i l, normAmp (g i l) ≤ C) ∧
        (∀ i l q, g i l q ≠ 0 → ‖q‖ ∈ Icc δ (B+μ)) ∧
        normSector (v - ∑ i, b i • productLabel (g i)) ≤ C*D*μ := by
  classical
  obtain ⟨A, hA, hTent⟩ := late_tent
  obtain ⟨S, hS, hScreenLeg⟩ := late_screen_leg
  let N := (Fintype.card (Spins n) : ℝ)
  let U := Metric.closedBall (0 : Shell n) 1
  let W := (volume : Measure (Shell n)).real U * N
  let L := S*(A+1)
  let R := Real.sqrt W * N
  let C := max (N*A^n) (max L (max S R))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hNC : N*A^n ≤ C := le_max_left _ _
  have hLC : L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hSC : S ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRC : R ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hS.trans hSC, ?_⟩
  intro δ B μ D v hδ hμ hB hD hv hvSize hvLip hvSupport
  have hB1 : B ≤ 1 := by linarith only [hμ.1, hB]
  obtain ⟨I, χ, hCard, hTentData, hSum, hCover⟩ := hTent hδ hB1 hμ
  have hTentSupport (p : ↥I) (x : Space3) (hx : χ p.val x ≠ 0) :
      ‖x‖ ∈ Icc δ (B+μ) := by
    obtain ⟨hp, _, _, hs⟩ := hTentData p.val p.property
    have hDist := hs x hx
    have hUp := norm_add_le (x - p.val) p.val
    rw [sub_add_cancel] at hUp
    have hDown := norm_sub_norm_le p.val x
    rw [norm_sub_rev] at hDown
    exact ⟨by linarith only [hp.1, hDist, hDown, hμ.2],
      by linarith only [hp.2, hDist, hUp]⟩
  let ι := Spins n × (Fin n → ↥I)
  let b (i : ι) := v (fun l => (i.2 l).val) i.1
  let g (i : ι) (l : Fin n) : Amp := fun q =>
    (χ (i.2 l).val q : ℂ) • screenCoordinate (i.1 l) q
  have hLegSupport (i : ι) (l : Fin n) (q : Space3) (hq : g i l q ≠ 0) :
      ‖q‖ ∈ Icc δ (B+μ) := by
    apply hTentSupport (i.2 l) q
    intro hχ
    exact hq (by simp only [g, hχ, Complex.ofReal_zero, zero_smul])
  have hLeg (i : ι) (l : Fin n) :
      LateLeg (g i l) δ (S*(A/μ^4+1)/δ) ∧ normAmp (g i l) ≤ S := by
    obtain ⟨_, hχ, hLip, _⟩ := hTentData (i.2 l).val (i.2 l).property
    exact hScreenLeg hδ (div_nonneg hA (pow_nonneg hμ.1.le _)) (i.1 l)
      (χ (i.2 l).val) hχ hLip fun q hq => by
        have h := hTentSupport (i.2 l) q hq
        exact ⟨h.1, h.2.trans hB⟩
  have hPrice : S*(A/μ^4+1)/δ ≤ C/(μ^4*δ) := by
    have hPow : μ^4 ≤ 1 :=
      (pow_le_pow_left₀ hμ.1.le (hμ.2.trans hδ.2) 4).trans_eq (one_pow _)
    have hOne : 1 ≤ 1/μ^4 := (one_le_div (pow_pos hμ.1 _)).mpr hPow
    calc
      _ ≤ S*((A+1)/μ^4)/δ := by
        rw [add_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hOne) hS) hδ.1.le
      _ = L/(μ^4*δ) := by
        dsimp only [L]
        rw [← mul_div_assoc, div_div]
      _ ≤ _ := div_le_div_of_nonneg_right hLC (by positivity [hμ.1, hδ.1])
  have hCoeff : (∑ i : ι, ‖b i‖) ≤ C*D/μ^(3*n) := by
    have hι : (Fintype.card ι : ℝ) = N*(I.card : ℝ)^n := by
      simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, N]
    calc
      _ ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => hvSize _ _
      _ = N*(I.card : ℝ)^n*D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hι]
      _ ≤ N*(A/μ^3)^n*D := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard n) hN) hD
      _ = (N*A^n)*D/μ^(3*n) := by rw [div_pow, ← pow_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNC hD) (pow_nonneg hμ.1.le _)
  let w : Sector n := fun k j =>
    ∑ p : Fin n → ↥I, v (fun l => (p l).val) j * ∏ l, (χ (p l).val (k l) : ℂ)
  have hInterp (k : Shell n) (j : Spins n) : ‖v k j - w k j‖ ≤ D*μ :=
    late_tent_product hμ.1.le hD I χ
      (fun p hp x => ((hTentData p hp).2.1 x).1)
      (fun p hp => (hTentData p hp).2.2.2) hSum hCover
      (fun q => v q j) (fun q q' => hvLip q q' j)
      (fun q hq => hvSupport q fun h => hq (congrFun h j)) k
  let z : Sector n := ∑ i, b i • productLabel (g i)
  have hScreen (k : Shell n) (a : Spins n) :
      z k a = ∑ j : Spins n, w k j * ∏ l, screenCoordinate (j l) (k l) (a l) := by
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productLabel, g]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [w, b]
    rw [Finset.sum_mul]
    simp only [Finset.prod_mul_distrib, mul_assoc]
  have hOutside (k : Shell n) (hk : k ∉ U) : (v-z) k = 0 := by
    have hkBox : ¬ ∀ l, ‖k l‖ ≤ 1 := fun h =>
      hk (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr h))
    have hvZero : v k = 0 := by
      by_contra hne
      exact hkBox fun l => (hvSupport k hne l).2.trans hB1
    have hzZero : z k = 0 := by
      funext a
      simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productLabel, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
      by_contra hne
      apply hkBox
      intro l
      have hg : g i l (k l) ≠ 0 := fun h =>
        (Finset.prod_ne_zero_iff.mp hne l (Finset.mem_univ _)) (congrFun h (a l))
      exact (hLegSupport i l (k l) hg).2.trans hB
    simp only [Pi.sub_apply, hvZero, hzZero, sub_zero]
  have hL2 (a : Spins n) : MemLp (fun k => (v-z) k a) 2 volume := by
    have hz : MemLp (fun k => z k a) 2 volume := by
      simp only [z, Finset.sum_apply, Pi.smul_apply]
      exact memLp_finsetSum _ fun i _ =>
        (product_mem (fun l => (hLeg i l).1.valid) a).const_smul (b i)
    exact (hv.1 a).sub hz
  have hError : ∀ᵐ k ∂volume, ∀ a, ‖(v-z) k a‖ ≤ N*(D*μ) := by
    filter_upwards [late_screen_recover hv hInterp] with k hk a
    simpa only [Pi.sub_apply, hScreen] using hk a
  refine ⟨ι, inferInstance, b, g, hCoeff, ?_, fun i l => (hLeg i l).2.trans hSC,
    hLegSupport, ?_⟩
  · intro i l
    have h := (hLeg i l).1
    refine ⟨h.valid, fun a => ⟨fun q => ((h.regular a).1 q).trans hPrice, ?_,
      (h.regular a).2.2⟩⟩
    intro q r
    exact ((h.regular a).2.1 q r).trans (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))
  · change normSector (v-z) ≤ C*D*μ
    calc
      _ ≤ Real.sqrt W * (N*(D*μ)) :=
        lateSeparated_box_norm (mul_nonneg hN (mul_nonneg hD hμ.1.le)) hL2 hOutside hError
      _ = R*D*μ := by unfold R; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRC hD) hμ.1.le

end QG.Scalar.Scattering
