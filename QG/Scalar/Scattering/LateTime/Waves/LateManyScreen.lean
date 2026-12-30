import QG.Scalar.Scattering.LateTime.Waves.LateManyWave
import QG.Scalar.Scattering.LateTime.Waves.LateScreenWave
import QG.Scalar.Scattering.LateTime.Waves.LateScreenLeg
import QG.Scalar.Scattering.Products.FieldPhaseSymmetry

/-! A scalar Cartesian slot gives a regular Bose-symmetric row on
positive split partitions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests

open private late_shellPerm from QG.Scalar.Scattering.LateTime.Waves.LateHardSymmetrize
open private screenCoordinate_norm_le from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen
open private lateScreenLeg_screen_lip from QG.Scalar.Scattering.LateTime.Waves.LateScreenLeg
open private lateScreenWave_average_bound lateScreenWave_amplitude
  from QG.Scalar.Scattering.LateTime.Waves.LateScreenWave
open private signedPhaseRelabel_inverse from QG.Scalar.Scattering.Products.FieldPhaseSymmetry

private theorem lateManyScreen_prod_sub {ι : Type*} (s : Finset ι) (x y : ι → ℂ)
    {Q : ℝ} (hx : ∀ j, ‖x j‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (hd : ∀ j, ‖x j-y j‖ ≤ Q) :
    ‖(∏ j ∈ s, x j) - ∏ j ∈ s, y j‖ ≤ (s.card : ℝ)*Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
      Nat.cast_succ, add_mul, one_mul, add_comm ((s.card : ℝ)*Q)]
    let X := ∏ l ∈ s, x l
    let Y := ∏ l ∈ s, y l
    change ‖x j*X-y j*Y‖ ≤ _
    have hX : ‖X‖ ≤ 1 := by
      dsimp only [X]
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => hx l)
    rw [show x j*X-y j*Y = (x j-y j)*X + y j*(X-Y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hX).trans (hd j))
      ((mul_le_of_le_one_left (norm_nonneg _) (hy j)).trans ih)

/-- Project a scalar slot to the physical screens and Bose-average.
Component size is preserved, and the coefficient Lipschitz bound on
the Lebesgue shell costs one inverse power of the leg floor. -/
theorem late_many_screen (c : Constants) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {t E δ D L : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → 0 ≤ L →
      ∀ (π : SignedPhasePartition n), FieldMany π →
      ∀ (a : Spins n) (f : Shell n → ℂ),
        (∀ k, f k ≠ 0 → ‖k‖ ≤ 1 ∧ (freeTotal c.hbar k).1 ≤ E ∧ ∀ i, δ ≤ ‖k i‖) →
        (∀ k, ‖f k‖ ≤ D) → (∀ k l, ‖f k - f l‖ ≤ L*‖k-l‖) →
        ∃ U : Sector n, SymmetricSector U ∧ LateManyRow c t E D (C*(D+L)/δ) U ∧
          ∀ V, SymmetricSector V →
            sectorInner V U = ∫ k, conj (V k a) * (signedPhaseFactor c π t k * f k) := by
  classical
  obtain ⟨B, hB, hDeriv⟩ := QG.Scalar.Geometry.radialMeshScreen_weighted_fderiv_bound
  let Q := 4+2*B
  let C := 1+(n : ℝ)*Q
  have hQ : 0 ≤ Q := by positivity
  have hNQ : 0 ≤ (n : ℝ)*Q := mul_nonneg (Nat.cast_nonneg _) hQ
  refine ⟨C, by positivity, ?_⟩
  intro t E δ D L hδ hD hL π hπ a f hSupport hSize hLip
  let J := C*(D+L)/δ
  have hJ : 0 ≤ J := by positivity [hδ.1]
  have hPrice : D*((n : ℝ)*(Q/δ))+L ≤ J := by
    apply (le_div_iff₀ hδ.1).mpr
    calc
      _ = D*((n : ℝ)*Q) + L*δ := by field_simp [hδ.1.ne']
      _ ≤ D*((n : ℝ)*Q) + L :=
        add_le_add le_rfl (mul_le_of_le_one_right hL hδ.2)
      _ ≤ _ := by dsimp only [C]; nlinarith only [hD, mul_nonneg hL hNQ]
  let p (k : Shell n) (i : Spins n) := ∏ j, screenCoordinate (a j) (k j) (i j)
  let W : Sector n := fun k i => f k * p k i
  have hProd (k : Shell n) (i : Spins n) : ‖p k i‖ ≤ 1 := by
    dsimp only [p]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => screenCoordinate_norm_le (k j) (a j) (i j))
  have hWSize (k : Shell n) (i : Spins n) : ‖W k i‖ ≤ D := by
    rw [show W k i = f k * p k i from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hProd k i)).trans (hSize k)
  have hWSupport (k : Shell n) (i : Spins n) (hk : W k i ≠ 0) :
      ‖k‖ ≤ 1 ∧ (freeTotal c.hbar k).1 ≤ E :=
    ⟨(hSupport k (left_ne_zero_of_mul hk)).1, (hSupport k (left_ne_zero_of_mul hk)).2.1⟩
  have hWLip (k l : Shell n) (i : Spins n) : ‖W k i - W l i‖ ≤ J*‖k-l‖ := by
    have hDiff : ‖f k‖ * ‖p k i-p l i‖ ≤ (D*((n : ℝ)*(Q/δ)))*‖k-l‖ := by
      by_cases hk : f k = 0
      · simp only [hk, norm_zero, zero_mul]
        positivity [hδ.1]
      have hδk := (hSupport k hk).2.2
      have hLeg (j : Fin n) :
          ‖screenCoordinate (a j) (k j) (i j) - screenCoordinate (a j) (l j) (i j)‖ ≤
            (Q/δ)*‖k-l‖ :=
        (lateScreenLeg_screen_lip hB hDeriv hδ.1 (a j) (i j) (k j) (l j) (hδk j)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (k-l) j) (div_nonneg hQ hδ.1.le))
      have hP : ‖p k i-p l i‖ ≤ (n : ℝ)*((Q/δ)*‖k-l‖) := by
        simpa only [p, Finset.card_univ, Fintype.card_fin] using
          lateManyScreen_prod_sub Finset.univ
            (fun j => screenCoordinate (a j) (k j) (i j))
            (fun j => screenCoordinate (a j) (l j) (i j))
            (fun j => screenCoordinate_norm_le (k j) (a j) (i j))
            (fun j => screenCoordinate_norm_le (l j) (a j) (i j)) hLeg
      exact (mul_le_mul (hSize k) hP (norm_nonneg _) hD).trans_eq (by ring)
    change ‖f k * p k i - f l * p l i‖ ≤ _
    rw [show f k * p k i - f l * p l i =
      f k*(p k i-p l i) + (f k-f l)*p l i by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (D*((n : ℝ)*(Q/δ)))*‖k-l‖ + L*‖k-l‖ := add_le_add hDiff
        ((mul_le_of_le_one_right (norm_nonneg _) (hProd l i)).trans (hLip k l))
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
  let A : Sector n := fun k i => signedPhaseFactor c π t k * W k i
  have hAEntry (k : Shell n) (i : Spins n) :
      A k i = (signedPhaseFactor c π t k * f k) * p k i := by
    dsimp only [A, W]
    rw [mul_assoc]
  have hPhase : Continuous (signedPhaseFactor c π t) := by
    unfold signedPhaseFactor cis
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (signedPhaseEnergy_continuous c π))))
  have hAMem (i : Spins n) : MemLp (fun k => A k i) 2 volume := by
    have hWLipschitz : LipschitzWith ⟨J,hJ⟩ (fun k => W k i) := by
      apply LipschitzWith.of_dist_le_mul
      intro k l
      rw [dist_eq_norm, dist_eq_norm]
      exact hWLip k l i
    refine (hPhase.mul hWLipschitz.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Shell n) 1) fun k hk => ?_)
    change A k i = 0
    by_contra hn
    exact hk (mem_closedBall_zero_iff.mpr (hWSupport k i (right_ne_zero_of_mul hn)).1)
  let χ (j : Fin n) : Amp :=
    (Metric.closedBall (0 : Space3) 1).indicator (screenCoordinate (a j))
  have hAFactor (k : Shell n) (i : Spins n) :
      A k i = (signedPhaseFactor c π t k * f k) * productSector χ k i := by
    rw [hAEntry]
    by_cases hk : f k = 0
    · simp only [hk, mul_zero, zero_mul]
    · have hχ (j : Fin n) : χ j (k j) = screenCoordinate (a j) (k j) :=
        indicator_of_mem (mem_closedBall_zero_iff.mpr
          ((norm_le_pi_norm k j).trans (hSupport k hk).1)) _
      simp only [p, productSector, hχ]
  have hOrd : Ordered A := by
    refine ⟨hAMem, ?_⟩
    filter_upwards [product_screen (f := χ) (fun j => lateScreenWave_amplitude (a j))]
      with k hk i j
    have h := screen_smul (signedPhaseFactor c π t k * f k) (hk i j)
    change Screen (k j) (fun b => (signedPhaseFactor c π t k * f k) *
      productSector χ k (Function.update i j b)) at h
    simpa only [hAFactor] using h
  let U := symmetrize A
  let w (q : SignedPhasePartition n) : Sector n := if q = π then W else 0
  have hW (q : SignedPhasePartition n) : LateManyProfile c E D J (w q) := by
    by_cases hq : q = π
    · simpa only [w, ite_eq_left hq] using
        (show LateManyProfile c E D J W from ⟨hWSize, hWSupport, hWLip⟩)
    · rw [show w q = 0 from ite_eq_right hq]
      refine ⟨fun _ _ => ?_, fun _ _ hn => (hn rfl).elim, fun k l i => ?_⟩
      · simpa only [Pi.zero_apply, norm_zero] using hD
      · simpa only [Pi.zero_apply, sub_self, norm_zero] using mul_nonneg hJ (norm_nonneg (k-l))
  have hSingle (k : Shell n) (i : Spins n) : signedPhaseSector c t w k i = A k i := by
    unfold signedPhaseSector
    rw [Finset.sum_eq_single_of_mem π (Finset.mem_univ _)]
    · simp [w, A]
    · intro q _ hq
      simp only [w, ite_eq_right hq, Pi.zero_apply, mul_zero]
  let G (q : SignedPhasePartition n) : Sector n := fun k i =>
    (∑ σ : Equiv.Perm (Fin n), w (signedPhaseRelabel σ q) (k ∘ σ) (i ∘ σ)) / n.factorial
  have hAvg (q : SignedPhasePartition n) (k : Shell n) (i : Spins n) :
      G q k i = (n.factorial : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), w (signedPhaseRelabel σ q) (k ∘ σ) (i ∘ σ) :=
    div_eq_inv_mul _ _
  have hRelabel (q : SignedPhasePartition n) (σ : Equiv.Perm (Fin n)) (hq : FieldMany q) :
      FieldMany (signedPhaseRelabel σ q) := by
    obtain ⟨g, hg, hTwo, hSplit⟩ := hq
    exact ⟨g, hg.relabel σ, hTwo, hSplit⟩
  refine ⟨U, ordered_symmetrize hOrd, ⟨G, ?_, ?_, ?_⟩, ?_⟩
  · intro q
    constructor
    · intro k i
      rw [hAvg]
      exact lateScreenWave_average_bound _
        (fun σ => (hW (signedPhaseRelabel σ q)).size (k ∘ σ) (i ∘ σ))
    · intro k i hk
      obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n),
          w (signedPhaseRelabel σ q) (k ∘ σ) (i ∘ σ) ≠ 0 := by
        by_contra! hall
        exact hk (by simp only [G, hall, Finset.sum_const_zero, zero_div])
      have hS := (hW (signedPhaseRelabel σ q)).support (k ∘ σ) (i ∘ σ) hσ
      refine ⟨?_, ?_⟩
      · rw [← (late_shellPerm σ).norm_map k]
        exact hS.1
      · have he : (freeTotal c.hbar (k ∘ σ)).1 = (freeTotal c.hbar k).1 := by
          simp only [freeTotal_time, Function.comp_apply]
          exact Equiv.sum_comp σ (fun j => c.hbar * ‖k j‖)
        exact he ▸ hS.2
    · intro k l i
      rw [hAvg q k i, hAvg q l i, ← smul_sub, ← Finset.sum_sub_distrib]
      apply lateScreenWave_average_bound
      intro σ
      have hDist : ‖(k ∘ σ)-(l ∘ σ)‖ = ‖k-l‖ := (late_shellPerm σ).norm_map (k-l)
      rw [← hDist]
      exact (hW (signedPhaseRelabel σ q)).lip (k ∘ σ) (l ∘ σ) (i ∘ σ)
  · intro q hq
    have hOff (σ : Equiv.Perm (Fin n)) : signedPhaseRelabel σ q ≠ π := by
      intro he
      apply hq
      have h : FieldMany (signedPhaseRelabel σ q) := he.symm ▸ hπ
      exact signedPhaseRelabel_inverse σ q ▸ hRelabel _ σ.symm h
    funext k i
    simp only [G, w, ite_eq_right (hOff _), Pi.zero_apply, Finset.sum_const_zero, zero_div]
  · refine Eventually.of_forall fun k => ?_
    funext i
    have hEntry (σ : Equiv.Perm (Fin n)) :
        A (k ∘ σ) (i ∘ σ) =
          ∑ q, signedPhaseFactor c q t k * w (signedPhaseRelabel σ q) (k ∘ σ) (i ∘ σ) := by
      rw [← hSingle]
      unfold signedPhaseSector
      rw [← (signedPhaseRelabel σ).sum_comp]
      exact Finset.sum_congr rfl fun q _ => by rw [signedPhaseFactor_relabel]
    simp only [U, ScalarModel.symmetrize, hEntry]
    simp only [signedPhaseSector, G, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  · intro V hV
    change sectorInner V (symmetrize A) = _
    rw [sectorInner_symmetrize_right hV hAMem, sectorInner]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.2 fun j : Fin n =>
      Measure.ae_eval_ne (fun _ => volume) j (0 : Space3), hV.2.2] with k hk hScreen
    have hCoordinate := congrArg (starRingEnd ℂ) (sum_coordinate_products k a (V k) hk hScreen)
    simp only [map_sum, map_mul, map_prod, starRingEnd_apply, star_star] at hCoordinate
    calc
      _ = (∑ i, p k i * conj (V k i)) * (signedPhaseFactor c π t k * f k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hAEntry]; ring
      _ = _ := by rw [show (∑ i, p k i * conj (V k i)) = conj (V k a) from hCoordinate]

end QG.Scalar.Scattering
