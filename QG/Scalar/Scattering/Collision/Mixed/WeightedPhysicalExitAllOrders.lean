import QG.Scalar.Scattering.Collision.Mixed.WeightedPhysicalExitHigherLogJets
import QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogBound

/-! One weighted measured exit reserve for all logarithmic orders. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private markedExitMass markedExitMass_pos continuous_markedExitMass from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private ordinaryExitEnvelope from QG.Scalar.Scattering.Collision.Generators.OrdinaryMeasuredExitLogJet
open private exitSpinInclusion from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
open private spinWeight spinWeight_pos spinWeight_eq physicalColumn_norm_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn

open private physicalRestLogCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
open private physicalRestLogCentre_mass from QG.Scalar.Scattering.Collision.Mixed.WeightedMeasuredExitDerivative

set_option maxHeartbeats 2200000 in
private theorem exists_weightedOrdinaryExitLogJet_cubic_majorants (A₀ : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      (∀ d, R d ≤ Real.exp (-2)) ∧
      ∀ (k : ℕ) (α : ℝ), 0 ≤ α → ∃ b : ℕ, ∃ B : ℕ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧
        ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
          ∀ (c : Constants) (n : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)),
            c.vertex * Real.exp (logMassOfLogCollision c x) < 1 →
            ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n
              (ordinaryMeasuredExitLogJet A c n k x hR)‖ ≤
                B n * (markedExitMass c x ^ 3 * (1 + Real.log (1 / markedExitMass c x))^b) := by
  choose C hC hEntry using fun n k => exists_ordinaryMeasuredExitLogJet_bound A₀ n k
  let Cd (n : ℕ) := ∑ k ∈ Finset.range (n+5), C n k
  have hCd (n k : ℕ) (hk : k ≤ n+4) : C n k ≤ Cd n :=
    Finset.single_le_sum (fun j _ => hC n j) (Finset.mem_range.mpr (by omega))
  let cap' (d : ℕ) := min (Real.exp 2 * cap d) 1
  obtain ⟨S,hSa,hSp,hSc,hRes⟩ := exists_ordinary_mass_ceilings (fun d => Cd (d-4)) cap'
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
  intro k α hα
  let b := max 15 ((k+2)*(k+4))
  let θ := α + 2 * Real.log 10
  let M (n : ℕ) := Real.exp (α*n) * (spinWeight n * C n k)
  let B₀ (n : ℕ) := 2 * ordinaryDegreeBudget 1 θ univ (n+4)
  let B (n : ℕ) := B₀ n + (if n = 1 ∨ n+4 < k then M n else 0)
  have hM (n : ℕ) : 0 ≤ M n := by dsimp [M]; positivity [spinWeight_pos n, hC n k]
  have hB₀ (n : ℕ) : 0 ≤ B₀ n :=
    mul_nonneg (by norm_num) (ordinaryDegreeBudget_nonneg zero_le_one θ univ _)
  have hBs₀ : Summable B₀ :=
    ((summable_nat_add_iff 4).2 (summable_ordinaryDegreeBudget zero_le_one θ univ)).mul_left 2
  have hBs : Summable B := hBs₀.add (summable_of_hasFiniteSupport (by
    refine ((Set.finite_singleton (1 : ℕ)).union
      (Set.finite_lt_nat k)).subset ?_
    intro n hn
    by_contra h
    have hn' : ¬ (n = 1 ∨ n+4 < k) := by
      change ¬ (n = 1 ∨ n < k) at h
      omega
    exact hn (ite_eq_right hn')))
  have hB (n : ℕ) : 0 ≤ B n := add_nonneg (hB₀ n) (by split; exact hM n; exact le_rfl)
  refine ⟨b, B, hBs, hB, ?_⟩
  intro A hχ hA c n x hR hz
  let z := c.vertex * Real.exp (logMassOfLogCollision c x)
  let J := ordinaryMeasuredExitLogJet A c n k x hR
  have hz₀ : 0 < z := mul_pos (vertex_pos c) (Real.exp_pos _)
  let L := 1 + Real.log (1/z)
  have hℓ : 1 ≤ L := le_add_of_nonneg_right
    (Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa only [one_mul] using hz.le)))
  have hL : 0 ≤ L := zero_le_one.trans hℓ
  have hPrice : 0 ≤ z^3 * L^b := by positivity
  change ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n J‖ ≤ B n * (z^3 * L^b)
  by_cases hJ : J = 0
  · rw [hJ, map_zero, smul_zero, norm_zero]
    exact mul_nonneg (hB n) hPrice
  have hSpin : ‖exitSpinInclusion n J‖ ≤ spinWeight n * ‖J‖ :=
    physicalColumn_norm_le n ⟨(1,0), unitOccupationTotal_future⟩ J
  have hRaw : ‖J‖ ≤ C n k * z^(n+2) * L^((n+2)*(n+4)) := by
    have h := (hEntry n k A hχ hR c x).1
    change ‖J‖ ≤ C n k * z^(n+2) * (max 1 L)^((n+2)*(n+4)) at h
    simpa only [max_eq_right hℓ] using h
  obtain ⟨hN, hSupport⟩ := (hEntry n k A hχ hR c x).2 hJ
  by_cases hn : n = 1 ∨ n+4 < k
  · have hp : (n+2)*(n+4) ≤ b := by
      rcases hn with rfl | hn
      · exact le_max_left _ _
      · exact (Nat.mul_le_mul (by omega) (by omega)).trans (le_max_right _ _)
    have hMass : z^(n+2) ≤ z^3 := pow_le_pow_of_le_one hz₀.le hz.le (by omega)
    have hPrice' : z^(n+2) * L^((n+2)*(n+4)) ≤ z^3 * L^b :=
      mul_le_mul hMass (pow_le_pow_right₀ hℓ hp) (pow_nonneg hL _) (pow_nonneg hz₀.le _)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (α*n) * (spinWeight n * (C n k * z^(n+2) * L^((n+2)*(n+4)))) :=
        mul_le_mul_of_nonneg_left (hSpin.trans
          (mul_le_mul_of_nonneg_left hRaw (spinWeight_pos n).le)) (Real.exp_nonneg _)
      _ = M n * (z^(n+2) * L^((n+2)*(n+4))) := by unfold M; ring
      _ ≤ (B₀ n + M n) * (z^3 * L^b) :=
        mul_le_mul (le_add_of_nonneg_left (hB₀ n)) hPrice'
          (mul_nonneg (pow_nonneg hz₀.le _) (pow_nonneg hL _))
          (add_nonneg (hB₀ n) (hM n))
      _ = _ := by simp only [B, ite_eq_left hn]
  have hn₂' : 2 ≤ n := by omega
  have hk : k ≤ n+4 := by omega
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
  have hJb : ‖J‖ ≤ Real.exp (-((n+4 : ℕ) : ℝ)^3) * (z^3 * L^b) := by
    refine hRaw.trans ?_
    have hPaid : C n k * z^(1/4 : ℝ) * L^((n+2)*(n+4)) ≤
        Real.exp (-((n+4 : ℕ) : ℝ)^3) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCd n k hk)
        (Real.rpow_nonneg hz₀.le _)) (pow_nonneg hL _)).trans hr
    rw [he, show C n k * (z^3 * (z^(1/4 : ℝ) * z^((n : ℝ)-1-1/4))) * L^((n+2)*(n+4)) =
      (C n k * z^(1/4 : ℝ) * L^((n+2)*(n+4))) * z^((n : ℝ)-1-1/4) * z^3 by ring]
    calc
      _ ≤ Real.exp (-((n+4 : ℕ) : ℝ)^3) * z^3 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hPaid (Real.rpow_nonneg hz₀.le _)).trans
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
        (Real.exp (-((n+4 : ℕ) : ℝ)^3) * (z^3 * L^b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hExp hJb (norm_nonneg _) (Real.exp_nonneg _)) (by norm_num)
    _ = B n * (z^3 * L^b) := by
      simp only [B, B₀, ordinaryDegreeBudget, ite_eq_left hd, Real.one_rpow, mul_one,
        ite_eq_right hn, add_zero]
      ring

private theorem weightedPhysicalExitLogJet_cubic_of_majorant
    (A : CollisionData) (c : Constants) (α : ℝ) (j b : ℕ) (B : ℕ → ℝ)
    (hBs : Summable B) (hB₀ : ∀ n, 0 ≤ B n) (hA : A.Rs ≤ 1/2)
    (hCut : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2))
    (hB : ∀ (n : ℕ) (x : ℝ), markedExitMass c x < 1 →
      ‖(Real.exp (α*n) : ℂ) • exitSpinInclusion n
        (ordinaryMeasuredExitLogJet A c n j x (hCut n))‖ ≤
          B n * (markedExitMass c x ^ 3 * (1 + Real.log (1 / markedExitMass c x))^b)) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ x, markedExitMass c x < 1 →
      ‖weightedPhysicalExitLogJet A c α hA hCut j x‖ ≤
        C * (markedExitMass c x)^3 * (1+Real.log (1 / markedExitMass c x))^b := by
  obtain ⟨D,hD,bMark,hMark⟩ := exists_markedMeasuredExitLogJet_cubic A c j hA
  let M := Real.exp α * (spinWeight 1 * D)
  have hM : 0 ≤ M := by dsimp [M]; positivity [spinWeight_pos 1]
  refine ⟨(∑' n, B n)+M, add_nonneg (tsum_nonneg hB₀) hM, max b bMark, ?_⟩
  intro x hx
  let z := markedExitMass c x
  let L := 1+Real.log (1/z)
  have hz := markedExitMass_pos c x
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hz).2 hx.le))
  let g (n : ℕ) := (Real.exp (α*n) : ℂ) • exitSpinInclusion n
      (ordinaryMeasuredExitLogJet A c n j x (hCut n))
  have hG (n : ℕ) : ‖g n‖ ≤ B n * (z^3 * L^b) := hB n x hx
  have hGs := (hBs.mul_right (z^3 * L^b)).of_nonneg_of_le (fun n => norm_nonneg (g n)) hG
  have hOrd : ‖∑' n, g n‖ ≤ (∑' n, B n) * z^3 * L^b := by
    refine (norm_tsum_le_tsum_norm hGs).trans ((hGs.tsum_le_tsum hG (hBs.mul_right _)).trans ?_)
    rw [tsum_mul_right]
    exact (mul_assoc _ _ _).symm.le
  have hAdded : ‖(Real.exp α : ℂ) • exitSpinInclusion 1 (markedMeasuredExitLogJet A c j x hA)‖ ≤
      M * z^3 * L^bMark := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hSpin := physicalColumn_norm_le 1 ⟨(1,0), unitOccupationTotal_future⟩
      (markedMeasuredExitLogJet A c j x hA)
    refine (mul_le_mul_of_nonneg_left
      (hSpin.trans (mul_le_mul_of_nonneg_left (hMark x hx) (spinWeight_pos 1).le))
      (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [M, z, L]
    ring
  calc
    _ ≤ (∑' n, B n) * z^3 * L^b + M * z^3 * L^bMark :=
      (norm_add_le _ _).trans (add_le_add hOrd hAdded)
    _ ≤ (∑' n, B n) * z^3 * L^(max b bMark) + M * z^3 * L^(max b bMark) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left _ _))
          (mul_nonneg (tsum_nonneg hB₀) (pow_nonneg hz.le _)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right _ _))
          (mul_nonneg hM (pow_nonneg hz.le _)))
    _ = _ := by ring

set_option maxHeartbeats 3000000 in
/-- One occupation reserve gives the exact measured bare column and its
cubic jet bounds at every finite order. -/
theorem exists_weightedPhysicalExit_allOrders (A₀ : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (α : ℝ) (hα : 0 ≤ α) (hA : A.Rs ≤ 1/2),
        ∃ hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2),
          let S := {x | markedExitMass c x < 1}
          let J := weightedPhysicalExitLogJet A c α hA hR
          (∀ j, ∀ x ∈ S, HasDerivAt (J j) (J (j+1) x) x) ∧
          (∀ x ∈ S, (fixedTotalWeightDecode α hα).compLp (J 0 x) =
            fixedTotalPhysicalMixedColumnLp A c (physicalRestLogCentre c x)) ∧
          (∀ m : ℕ, ContDiffOn ℝ m (J 0) S) ∧
          ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ j ≤ m, ∀ x ∈ S,
            ‖J j x‖ ≤ C * (markedExitMass c x)^3 * (1+Real.log (1 / markedExitMass c x))^b := by
  obtain ⟨R₀,_,hR₀p,hR₀c,hValue⟩ := exists_fixedTotalWeightedPhysicalMixedColumn_bound cap hcap
  obtain ⟨R,hRa,hRp,hRc,hSmall,hBudget⟩ :=
    exists_weightedOrdinaryExitLogJet_cubic_majorants A₀ R₀ hR₀p
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans (hR₀c d),?_⟩
  intro A hχ hR c α hα hA
  let hCut (n : ℕ) : A.R (2+(2+n)) ≤ Real.exp (-2) := (hR _).trans (hSmall _)
  refine ⟨hCut,?_⟩
  intro S J
  have hOpen : IsOpen S := isOpen_lt (continuous_markedExitMass c) continuous_const
  have hJ (j : ℕ) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (J j) (J (j+1) x) x := by
    obtain ⟨b,B,hBs,hBn,hB⟩ := hBudget (j+1) α hα
    obtain ⟨b₀,B₀,hB₀s,_,hB₀⟩ := hBudget j α hα
    let price (b : ℕ) (y : ℝ) := markedExitMass c y ^ 3 *
      (1+Real.log (1 / markedExitMass c y))^b
    have hPrice : ContinuousAt (price b) x :=
      ((continuous_markedExitMass c).continuousAt.pow 3).mul
        ((continuousAt_const.add ((Real.continuousAt_log
          (one_div_ne_zero (markedExitMass_pos c x).ne')).comp_of_eq
            (continuousAt_const.div (continuous_markedExitMass c).continuousAt
              (markedExitMass_pos c x).ne') rfl)).pow b)
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ S ∧ price b y < price b x + 1 :=
      (show ∀ᶠ y in 𝓝 x, y ∈ S from hOpen.mem_nhds hx).and
        (hPrice.eventually (Iio_mem_nhds (lt_add_one _)))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hNear
    let F (n : ℕ) (y : ℝ) := (Real.exp (α*n) : ℂ) • exitSpinInclusion n
      (ordinaryMeasuredExitLogJet A c n j y (hCut n))
    let E (n : ℕ) (y : ℝ) := (Real.exp (α*n) : ℂ) • exitSpinInclusion n
      (ordinaryMeasuredExitLogJet A c n (j+1) y (hCut n))
    have hOp (n : ℕ) (y : ℝ) : HasDerivAt (F n) (E n y) y :=
      ((((Real.exp (α*n) : ℂ) • exitSpinInclusion n)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_ordinaryMeasuredExitLogJet A c n j y (hCut n))
    have h0 : Summable (fun n => F n x) :=
      (hB₀s.mul_right (price b₀ x)).of_norm_bounded fun n => hB₀ A hχ hR c n x (hCut n) hx
    have hxB : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
    have hSum := hasDerivAt_tsum_of_isPreconnected (hBs.mul_right (price b x + 1)) Metric.isOpen_ball
      (convex_ball x δ).isPreconnected (fun n y _ => hOp n y)
      (fun n y hy => (hB A hχ hR c n y (hCut n) (hball hy).1).trans
        (mul_le_mul_of_nonneg_left (hball hy).2.le (hBn n))) hxB h0 hxB
    have hMark :=
      ((((Real.exp α : ℂ) • exitSpinInclusion 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_markedMeasuredExitLogJet A c j x hA hx)
    exact hSum.add hMark
  have hDecode (x : ℝ) (hx : x ∈ S) :
      (fixedTotalWeightDecode α hα).compLp (J 0 x) =
        fixedTotalPhysicalMixedColumnLp A c (physicalRestLogCentre c x) := by
    obtain ⟨_,_,_,hVal⟩ := hValue c α hα
    have hSum := (hVal A (fun d => (hR d).trans (hRc d)) hA (physicalRestLogCentre c x)
      (by rwa [physicalRestLogCentre_mass])).1.of_norm
    change (fixedTotalWeightDecode α hα).compLp
      (weightedPhysicalExitLogJet A c α hA hCut 0 x) =
        fixedTotalPhysicalMixedColumnLp A c (physicalRestLogCentre c x)
    rw [weightedPhysicalExitLogJet_zero]
    exact fixedTotalWeightedPhysicalMixedColumn_decode A c (physicalRestLogCentre c x) hα hSum
  refine ⟨hJ,hDecode,?_,?_⟩
  · intro m
    exact contDiffOn_of_prescribed_logJets hOpen J m
      (fun j _ x hx => (hJ j x hx).continuousAt.continuousWithinAt) (fun j _ => hJ j)
  · have hOne (j : ℕ) : ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ x ∈ S,
        ‖J j x‖ ≤ C * (markedExitMass c x)^3 * (1+Real.log (1 / markedExitMass c x))^b := by
      obtain ⟨b,B,hBs,hBn,hB⟩ := hBudget j α hα
      exact weightedPhysicalExitLogJet_cubic_of_majorant A c α j b B hBs hBn hA hCut
        (fun n x hx => hB A hχ hR c n x (hCut n) hx)
    intro m
    induction m with
    | zero =>
      obtain ⟨C,hC,b,hB⟩ := hOne 0
      exact ⟨C,hC,b,fun j hj => by simpa only [Nat.eq_zero_of_le_zero hj] using hB⟩
    | succ m ih =>
      obtain ⟨C,hC,b,hB⟩ := ih
      obtain ⟨D,hD,d,hD'⟩ := hOne (m+1)
      refine ⟨max C D,hC.trans (le_max_left _ _),max b d,?_⟩
      intro j hj x hx
      have hz := markedExitMass_pos c x
      have hL : 1 ≤ 1 + Real.log (1 / markedExitMass c x) :=
        le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hz).2 hx.le))
      rcases eq_or_lt_of_le hj with rfl | hj
      · refine (hD' x hx).trans ?_
        gcongr
        · exact le_max_right _ _
        · exact le_max_right _ _
      · refine (hB j (Nat.lt_succ_iff.mp hj) x hx).trans ?_
        gcongr
        · exact le_max_left _ _
        · exact le_max_left _ _

end QG.Scalar.Scattering
