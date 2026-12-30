import QG.Scalar.Scattering.Collision.Mixed.WeightedPhysicalExitHigherLogJets
import QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogBound

/-! Cubic small-mass bounds for the exact weighted measured exit jets. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

open private markedExitMass markedExitMass_pos from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private ordinaryExitEnvelope from QG.Scalar.Scattering.Collision.Generators.OrdinaryMeasuredExitLogJet
open private exitSpinInclusion from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
open private spinWeight spinWeight_pos spinWeight_eq physicalColumn_norm_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn

set_option maxHeartbeats 2200000 in
private theorem exists_weightedOrdinaryExitLogJet_cubic_majorant (A₀ : CollisionData) (k : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      (∀ d, R d ≤ Real.exp (-2)) ∧
      ∀ α ≥ (0 : ℝ), ∃ B : ℕ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧
        ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
          ∀ (c : Constants) (n : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)),
            c.vertex * Real.exp (logMassOfLogCollision c x) < 1 →
            ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n
              (ordinaryMeasuredExitLogJet A c n k x hR)‖ ≤
                B n * (markedExitMass c x ^ 3 * (1 + Real.log (1 / markedExitMass c x))^15) := by
  choose C hC hEntry using fun n => exists_ordinaryMeasuredExitLogJet_bound A₀ n k
  let cap' (d : ℕ) := min (Real.exp 2 * cap d) 1
  obtain ⟨S,hSa,hSp,hSc,hRes⟩ := exists_ordinary_mass_ceilings (fun d => C (d-4)) cap'
    (fun d => (d-2)*d) (fun d => lt_min (mul_pos (Real.exp_pos _) (hcap d)) zero_lt_one)
  let R (d : ℕ) := Real.exp (-2) * S d
  have hES : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  refine ⟨R, fun i j hij => mul_le_mul_of_nonneg_left (hSa hij) (Real.exp_nonneg _),
    fun d => mul_pos (Real.exp_pos _) (hSp d), ?_, ?_, ?_⟩
  · intro d
    calc
      R d ≤ Real.exp (-2) * (Real.exp 2 * cap d) :=
        mul_le_mul_of_nonneg_left ((hSc d).trans (min_le_left _ _)) (Real.exp_nonneg _)
      _ = cap d := by rw [← mul_assoc, hES, one_mul]
  · intro d
    exact (mul_le_mul_of_nonneg_left ((hSc d).trans (min_le_right _ _))
      (Real.exp_nonneg (-2))).trans_eq (mul_one _)
  intro α hα
  let θ := α + 2 * Real.log 10
  let M := Real.exp α * (spinWeight 1 * C 1)
  let B₀ (n : ℕ) := 2 * ordinaryDegreeBudget 1 θ univ (n+4)
  let B (n : ℕ) := B₀ n + (if n = 1 then M else 0)
  have hM : 0 ≤ M := by dsimp [M]; positivity [spinWeight_pos 1, hC 1]
  have hB₀ (n : ℕ) : 0 ≤ B₀ n :=
    mul_nonneg (by norm_num) (ordinaryDegreeBudget_nonneg zero_le_one θ univ _)
  have hBs₀ : Summable B₀ :=
    ((summable_nat_add_iff 4).2 (summable_ordinaryDegreeBudget zero_le_one θ univ)).mul_left 2
  have hBs : Summable B := hBs₀.add (summable_of_hasFiniteSupport (by
    refine (Set.finite_singleton (1 : ℕ)).subset ?_
    intro n hn
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    exact hn (ite_eq_right hne)))
  have hB (n : ℕ) : 0 ≤ B n := add_nonneg (hB₀ n) (by split <;> positivity)
  refine ⟨B, hBs, hB, ?_⟩
  intro A hχ hA c n x hR hz
  let z := c.vertex * Real.exp (logMassOfLogCollision c x)
  let J := ordinaryMeasuredExitLogJet A c n k x hR
  have hz₀ : 0 < z := mul_pos (vertex_pos c) (Real.exp_pos _)
  let L := 1 + Real.log (1/z)
  have hℓ : 1 ≤ L := le_add_of_nonneg_right
    (Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa only [one_mul] using hz.le)))
  have hL : 0 ≤ L := zero_le_one.trans hℓ
  have hPrice : 0 ≤ z^3 * L^15 := by positivity
  change ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n J‖ ≤ B n * (z^3 * L^15)
  by_cases hJ : J = 0
  · rw [hJ, map_zero, smul_zero, norm_zero]
    exact mul_nonneg (hB n) hPrice
  have hSpin : ‖exitSpinInclusion n J‖ ≤ spinWeight n * ‖J‖ :=
    physicalColumn_norm_le n ⟨(1,0), unitOccupationTotal_future⟩ J
  have hRaw : ‖J‖ ≤ C n * z^(n+2) * L^((n+2)*(n+4)) := by
    have h := (hEntry n A hχ hR c x).1
    change ‖J‖ ≤ C n * z^(n+2) * (max 1 L)^((n+2)*(n+4)) at h
    simpa only [max_eq_right hℓ] using h
  obtain ⟨hN, hSupport⟩ := (hEntry n A hχ hR c x).2 hJ
  by_cases hn : n = 1
  · subst n
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Nat.cast_one, mul_one]
    have h := mul_le_mul_of_nonneg_left
      (hSpin.trans (mul_le_mul_of_nonneg_left hRaw (spinWeight_pos 1).le)) (Real.exp_nonneg α)
    norm_num at h
    refine h.trans ?_
    rw [show B 1 = B₀ 1 + M by simp [B], show M = Real.exp α * (spinWeight 1 * C 1) by rfl]
    calc
      _ = (Real.exp α * (spinWeight 1 * C 1)) * (z^3 * L^15) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hB₀ 1)) hPrice
  have hzS : z < S (n+4) := by
    calc
      z < Real.exp 2 * A.R (2+(2+n)) := hSupport
      _ ≤ Real.exp 2 * R (n+4) :=
        mul_le_mul_of_nonneg_left (by simpa only [show 2+(2+n) = n+4 by omega] using hA (n+4))
          (Real.exp_nonneg _)
      _ = S (n+4) := by
        dsimp only [R]
        rw [← mul_assoc, mul_comm (Real.exp 2), hES, one_mul]
  have hd : 5 ≤ n+4 ∧ n+4 ∈ (univ : Set ℕ) := ⟨by omega, mem_univ _⟩
  have hr := hRes (n+4) z hz₀ hzS
  rw [show n+4-4 = n by omega, show n+4-2 = n+2 by omega] at hr
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have he : z^(n+2) = z^3 * (z^(1/4 : ℝ) * z^((n : ℝ)-1-1/4)) := by
    rw [← Real.rpow_add hz₀, ← Real.rpow_natCast z 3, ← Real.rpow_add hz₀, ← Real.rpow_natCast]
    push_cast
    congr 1
    ring
  have hpow : 0 ≤ (n : ℝ)-1-1/4 := by linarith
  have hrp : z^((n : ℝ)-1-1/4) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hz₀.le hz.le hpow
  have hJb : ‖J‖ ≤ Real.exp (-((n+4 : ℕ) : ℝ)^3) * (z^3 * L^15) := by
    refine hRaw.trans ?_
    change C n * z^(1/4 : ℝ) * L^((n+2)*(n+4)) ≤ _ at hr
    rw [he, show C n * (z^3 * (z^(1/4 : ℝ) * z^((n : ℝ)-1-1/4))) * L^((n+2)*(n+4)) =
      (C n * z^(1/4 : ℝ) * L^((n+2)*(n+4))) * z^((n : ℝ)-1-1/4) * z^3 by ring]
    calc
      _ ≤ Real.exp (-((n+4 : ℕ) : ℝ)^3) * z^3 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hz₀.le _)).trans
            (mul_le_of_le_one_right (Real.exp_nonneg _) hrp)) (pow_nonneg hz₀.le _)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (pow_nonneg hz₀.le _) (one_le_pow₀ hℓ)) (Real.exp_nonneg _)
  have hθ : 0 ≤ θ := add_nonneg hα (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hExp : Real.exp (α * (n : ℝ) + (2 * Real.log 10) * ((n+2 : ℕ) : ℝ)) ≤
      Real.exp (θ * ((n+4 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ θ * ((n+2 : ℕ) : ℝ) := by
        unfold θ
        rw [add_mul]
        have hn : (n : ℝ) ≤ ((n+2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        exact add_le_add (mul_le_mul_of_nonneg_left hn hα) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hθ
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (α*n) * (spinWeight n * ‖J‖) :=
      mul_le_mul_of_nonneg_left hSpin (Real.exp_nonneg _)
    _ = 2 * (Real.exp (α * (n : ℝ) + (2 * Real.log 10) * ((n+2 : ℕ) : ℝ)) * ‖J‖) := by
      rw [spinWeight_eq, Real.exp_add]
      ring
    _ ≤ 2 * (Real.exp (θ * ((n+4 : ℕ) : ℝ)) *
        (Real.exp (-((n+4 : ℕ) : ℝ)^3) * (z^3 * L^15))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hExp hJb (norm_nonneg _) (Real.exp_nonneg _)) (by norm_num)
    _ = B n * (z^3 * L^15) := by
      simp only [B, B₀, ordinaryDegreeBudget, ite_eq_left hd, Real.one_rpow, mul_one,
        ite_eq_right hn, add_zero]
      ring

set_option maxHeartbeats 1800000 in
private theorem exists_weightedPhysicalExitLogJet_cubic (A₀ : CollisionData) (j : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (α : ℝ), 0 ≤ α → ∀ (hA : A.Rs ≤ 1/2)
          (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)),
          ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ x, markedExitMass c x < 1 →
            ‖weightedPhysicalExitLogJet A c α hA hR j x‖ ≤
              C * (markedExitMass c x)^3 * (1+Real.log (1 / markedExitMass c x))^b := by
  obtain ⟨R,hRa,hRp,hRc,_,h⟩ := exists_weightedOrdinaryExitLogJet_cubic_majorant A₀ j cap hcap
  refine ⟨R,hRa,hRp,hRc,?_⟩
  intro A hχ hR c α hα hA hCut
  obtain ⟨B,hBs,hB₀,hB⟩ := h α hα
  obtain ⟨D,hD,b,hMark⟩ := exists_markedMeasuredExitLogJet_cubic A c j hA
  let M := Real.exp α * (spinWeight 1 * D)
  have hM : 0 ≤ M := by dsimp [M]; positivity [spinWeight_pos 1]
  refine ⟨(∑' n, B n)+M, add_nonneg (tsum_nonneg hB₀) hM, max 15 b, ?_⟩
  intro x hx
  let z := markedExitMass c x
  let L := 1+Real.log (1/z)
  have hz := markedExitMass_pos c x
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hz).2 hx.le))
  let g (n : ℕ) := (Real.exp (α*n) : ℂ) • exitSpinInclusion n
      (ordinaryMeasuredExitLogJet A c n j x (hCut n))
  have hG (n : ℕ) : ‖g n‖ ≤ B n * (z^3 * L^15) := hB A hχ hR c n x (hCut n) hx
  have hGs := (hBs.mul_right (z^3 * L^15)).of_nonneg_of_le (fun n => norm_nonneg (g n)) hG
  have hOrd : ‖∑' n, g n‖ ≤ (∑' n, B n) * z^3 * L^15 := by
    refine (norm_tsum_le_tsum_norm hGs).trans ((hGs.tsum_le_tsum hG (hBs.mul_right _)).trans ?_)
    rw [tsum_mul_right]
    exact (mul_assoc _ _ _).symm.le
  have hAdded : ‖(Real.exp α : ℂ) • exitSpinInclusion 1 (markedMeasuredExitLogJet A c j x hA)‖ ≤
      M * z^3 * L^b := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hSpin := physicalColumn_norm_le 1 ⟨(1,0), unitOccupationTotal_future⟩
      (markedMeasuredExitLogJet A c j x hA)
    refine (mul_le_mul_of_nonneg_left
      (hSpin.trans (mul_le_mul_of_nonneg_left (hMark x hx) (spinWeight_pos 1).le))
      (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [M, z, L]
    ring
  calc
    _ ≤ (∑' n, B n) * z^3 * L^15 + M * z^3 * L^b :=
      (norm_add_le _ _).trans (add_le_add hOrd hAdded)
    _ ≤ (∑' n, B n) * z^3 * L^(max 15 b) + M * z^3 * L^(max 15 b) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left _ _))
          (mul_nonneg (tsum_nonneg hB₀) (pow_nonneg hz.le _)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right _ _))
          (mul_nonneg hM (pow_nonneg hz.le _)))
    _ = _ := by ring

/-- The literal ordinary occupation sum and the added mark keep their cubic
mass price at all prescribed finite jet orders on a common reserve. -/
theorem exists_weightedPhysicalExitLogJet_cubic_through (A₀ : CollisionData) (m : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (α : ℝ), 0 ≤ α → ∀ (hA : A.Rs ≤ 1/2)
          (hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2)),
          ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ j ≤ m, ∀ x, markedExitMass c x < 1 →
            ‖weightedPhysicalExitLogJet A c α hA hR j x‖ ≤
              C * (markedExitMass c x)^3 * (1+Real.log (1 / markedExitMass c x))^b := by
  induction m generalizing cap with
  | zero =>
    obtain ⟨R,hRa,hRp,hRc,h⟩ := exists_weightedPhysicalExitLogJet_cubic A₀ 0 cap hcap
    refine ⟨R,hRa,hRp,hRc,?_⟩
    intro A hχ hR c α hα hA hCut
    obtain ⟨C,hC,b,hB⟩ := h A hχ hR c α hα hA hCut
    exact ⟨C,hC,b,fun j hj => by simpa only [Nat.eq_zero_of_le_zero hj] using hB⟩
  | succ m ih =>
    obtain ⟨Q,_,hQp,hQc,h⟩ := ih cap hcap
    obtain ⟨R,hRa,hRp,hRc,hTop⟩ := exists_weightedPhysicalExitLogJet_cubic A₀ (m+1) Q hQp
    refine ⟨R,hRa,hRp,fun d => (hRc d).trans (hQc d),?_⟩
    intro A hχ hR c α hα hA hCut
    obtain ⟨C,hC,b,hB⟩ := h A hχ (fun d => (hR d).trans (hRc d)) c α hα hA hCut
    obtain ⟨C',hC',b',hB'⟩ := hTop A hχ hR c α hα hA hCut
    refine ⟨max C C',hC.trans (le_max_left _ _),max b b',?_⟩
    intro j hj x hx
    have hz := markedExitMass_pos c x
    have hL : 1 ≤ 1 + Real.log (1 / markedExitMass c x) :=
      le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hz).2 hx.le))
    rcases eq_or_lt_of_le hj with rfl | hj
    · refine (hB' x hx).trans ?_
      gcongr
      · exact le_max_right _ _
      · exact le_max_right _ _
    · refine (hB j (Nat.lt_succ_iff.mp hj) x hx).trans ?_
      gcongr
      · exact le_max_left _ _
      · exact le_max_left _ _

end QG.Scalar.Scattering
