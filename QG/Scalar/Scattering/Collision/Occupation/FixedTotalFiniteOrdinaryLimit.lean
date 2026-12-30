import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalFiniteBlockForm
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestDegreeTail

/-! Finite-degree ordinary form convergence with the physical cutoff ceilings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

local notation "RestCore" => fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future

private theorem higherOrdinaryBlock_finiteDegree_zero (A : CollisionData) (c : Constants)
    (N a b : ℕ) (hb : N < b) : higherOrdinaryBlock A c (Iic N) (2+a) (2+b) = 0 := by
  have h : ¬ 2+a+(2+b) ≤ N := by omega
  simp [higherOrdinaryBlock, h]

/-- One arity-independent ordinary ceiling provides the exact finite-degree
rest-form convergence on every fixed common finite-occupation vector. -/
theorem exists_fixedTotalFiniteOrdinary_formError (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants) (N : ℕ)
        {I : Type*} {f : Filter I} [f.IsCountablyGenerated]
        {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
        (_hPQ : Tendsto P f (𝓝 Q)) (u : RestCore) {η : ℝ}, 0 < η →
          ∀ᶠ x in f, ∀ v : RestCore,
            ‖fixedTotalOccupationCoreElement (higherOrdinaryBlock A c (Iic N))
                (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) u)
                (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) v) -
              fixedTotalOccupationCoreElement (higherOrdinaryBlock A c (Iic N))
                (fixedTotalQuarticPhysicalCoreVector Q hQ u)
                (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  choose K hK hpw using fun a b : ℕ =>
    exists_norm_energyNormalizedOrdinary_bound (2+a) (2+b) (by omega) (by omega)
  obtain ⟨R, hR, hRp, hRc, hBudget⟩ := exists_ordinary_arity_mass_budget K hK cap hcap
  refine ⟨R, hR, hRp, hRc, ?_⟩
  intro A hA c N I f hf P Q hP hQ hPQ u η hη
  let D := Q.1+1
  have hQD : Q.1 < D := lt_add_one _
  have hD : 0 ≤ D := ((norm_nonneg _).trans hQ.le).trans hQD.le
  let M := higherOrdinaryBlock A c (Iic N)
  refine eventually_fixedTotalFiniteArityCore_formError hP hQ (M := fun _ => M) (M₀ := M)
    (B := N) (fun _ => higherOrdinaryBlock_finiteDegree_zero A c N)
    (higherOrdinaryBlock_finiteDegree_zero A c N) ?_ u hη
  intro a b n w δ hδ
  by_cases hd : 5 ≤ 2+a+(2+b)
  · obtain ⟨B, hB, hmass, _⟩ := hBudget a b hd c D hD
    have hb (i : Spins (2+a)) (j : Spins (2+b)) :
        ∃ B ≥ (0 : ℝ), ∀ p q, total p = total q → (total p).1 ≤ D →
          ‖energyNormalizedOrdinary A c p q i j‖ * invariantMass (total p) ^ (a+b) ≤ B := by
      refine ⟨B,hB,fun p q hpq hpD => ?_⟩
      by_cases hwin : ordinaryWindow A c p q = 0
      · simpa [energyNormalizedOrdinary, ordinaryBlock, hwin] using hB
      have hpos := ordinaryWindow_mass_pos A c (by omega) (by omega) p q hwin
      have hfuture := ordinary_total_future_of_mass_pos p hpos
      have hR := (ordinaryWindow_mass_scale_lt A c p q hwin).trans_le (hA _)
      exact (mul_le_mul_of_nonneg_right (hpw a b A c p q i j hpq) (pow_nonneg hpos.le _)).trans
        (hmass _ hpos ((mass_le_lab_energy _ hfuture).trans hpD) hR)
    exact eventually_fixedTotalLifted_ordinary_formError A c (Iic N) a b n hb hP hQ hPQ hQD w hδ
  · exact Eventually.of_forall fun _ v => by
      have hn : 0 ≤ δ * ‖v‖ := mul_nonneg hδ.le (norm_nonneg _)
      simpa [M, fixedTotalLifted, fixedTotalEntry, higherOrdinaryBlock, hd] using hn

local notation "RestHilbert" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

/-- The full higher ordinary form converges uniformly over the unit ball
of output tests, by finite-degree convergence and the common norm tail. -/
theorem exists_fixedTotalRestOrdinary_formError (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants)
        {I : Type*} {f : Filter I} [f.IsCountablyGenerated]
        {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
        (_hPQ : Tendsto P f (𝓝 Q)) (u : RestCore) {η : ℝ}, 0 < η →
          ∀ᶠ x in f, ∀ v : RestCore,
            ‖fixedTotalOccupationCoreElement (higherOrdinaryBlock A c univ)
                (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) u)
                (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) v) -
              fixedTotalOccupationCoreElement (higherOrdinaryBlock A c univ)
                (fixedTotalQuarticPhysicalCoreVector Q hQ u)
                (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  obtain ⟨R₁, _, hR₁p, hR₁c, hfinite⟩ := exists_fixedTotalFiniteOrdinary_formError cap hcap
  obtain ⟨R, hRanti, hRp, hRc, htail⟩ := exists_fixedTotalRestOrdinary_degreeTail R₁ hR₁p
  refine ⟨R, hRanti, hRp, (fun d => (hRc d).trans (hR₁c d)), ?_⟩
  intro A hA c I f hf P Q hP hQ hPQ u η hη
  let D := Q.1+1
  have hQD : Q.1 < D := lt_add_one _
  have hD : 0 ≤ D := ((norm_nonneg _).trans hQ.le).trans hQD.le
  obtain ⟨K, hK, hTail, hzero⟩ := htail A hA c hD
  let δ := (η/3) / (‖u.val‖+1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨N,hN⟩ := (hzero.eventually (Iio_mem_nhds hδ)).exists
  have hbudget : δ * ‖u.val‖ ≤ η/3 := by
    calc
      _ ≤ δ * (‖u.val‖+1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let F (R : Four) (hR : R ∈ futureCone) (S : Set ℕ) (v : RestCore) :=
    fixedTotalOccupationCoreElement (higherOrdinaryBlock A c S)
      (fixedTotalQuarticPhysicalCoreVector R hR u)
      (fixedTotalQuarticPhysicalCoreVector R hR v)
  have he (R : Four) (hR : R ∈ futureCone) (hRD : R.1 ≤ D) (v : RestCore) :
      ‖F R hR univ v - F R hR (Iic N) v‖ ≤ (η/3) * ‖v.val‖ := by
    let e : Unitary RestHilbert (fixedTotalOccupationSumHilbert R hR) :=
      fixedTotalOccupationSumUnitary R hR
    let L (S : Set ℕ) : Op RestHilbert := carry e.symm (K hR hRD S)
    have hinner (S : Set ℕ) : ⟪(v.val : (RestHilbert).E), L S u.val⟫_ℂ = F R hR S v := by
      rw [show L S u.val = e.symm (K hR hRD S (e u.val)) from carryApply e.symm _ _]
      rw [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      exact (hK hR hRD S).2 (fixedTotalQuarticPhysicalCoreVector R hR u)
        (fixedTotalQuarticPhysicalCoreVector R hR v)
    rw [← hinner, ← hinner, ← inner_sub_right, ← sub_apply]
    calc
      _ ≤ ‖v.val‖ * ‖(L univ - L (Iic N)) u.val‖ := norm_inner_le_norm _ _
      _ ≤ ‖v.val‖ * (‖L univ - L (Iic N)‖ * ‖u.val‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖v.val‖ * (δ * ‖u.val‖) := by
        have hL : ‖L univ - L (Iic N)‖ ≤ δ := (hTail hR hRD N).trans hN.le
        gcongr
      _ ≤ _ := by rw [mul_comm (η/3)]; exact mul_le_mul_of_nonneg_left hbudget (norm_nonneg _)
  have hPt : ∀ᶠ x in f, (P x).1 ≤ D :=
    (((continuous_fst.tendsto Q).comp hPQ).eventually (Iio_mem_nhds hQD)).mono fun _ h => h.le
  filter_upwards [hPt, hfinite A (fun d => (hA d).trans (hRc d)) c N hP hQ hPQ u
    (show 0 < η/3 by linarith)] with x hx hfN
  intro v
  change ‖F (P x) (hP x) univ v - F Q hQ univ v‖ ≤ _
  calc
    _ = ‖(F (P x) (hP x) univ v - F (P x) (hP x) (Iic N) v) +
        ((F (P x) (hP x) (Iic N) v - F Q hQ (Iic N) v) -
          (F Q hQ univ v - F Q hQ (Iic N) v))‖ := by congr 1; ring
    _ ≤ (η/3) * ‖v.val‖ + ((η/3) * ‖v.val‖ + (η/3) * ‖v.val‖) :=
      (norm_add_le _ _).trans (add_le_add (he (P x) (hP x) hx v)
        ((norm_sub_le _ _).trans (add_le_add (hfN v) (he Q hQ hQD.le v))))
    _ = _ := by ring

end QG.Scalar.Scattering
