import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

/-! The scalar energy current and its uniform finite-mode comparison. -/

noncomputable section

open QG.ScalarModel.Null
open scoped BigOperators ContDiff

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt radial_angular_comm
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterReduced_angular_smooth seedMasterReduced_radial_mul
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1300000

def seedMasterEnergy (D k : QuotientPoint → ℝ) (a : ℝ) (Y : QuotientPoint → ℝ)
    (p : QuotientPoint) : ℝ :=
  D p * (radialSliceDeriv Y p)^2 + (1+a*k p/p.2^2)*(Y p)^2

def seedMasterFlux (D Y : QuotientPoint → ℝ) (p : QuotientPoint) : ℝ :=
  2*(angularSliceDeriv Y p)^2 - 2*D p*radialSliceDeriv Y p*angularSliceDeriv Y p

def seedMasterResidual (D k : QuotientPoint → ℝ) (a : ℝ) (Y : QuotientPoint → ℝ)
    (p : QuotientPoint) : ℝ :=
  2*radialSliceDeriv (angularSliceDeriv Y) p - radialSliceDeriv (fun q => D q*radialSliceDeriv Y q) p +
    a*k p/p.2^2*Y p

/-- The signed scalar current is `C¹` and its divergence is the equation
residual plus the two time-dependent coefficient terms and the unit mass term. -/
theorem seedMasterCurrent_identity (D k : QuotientPoint → ℝ) (a : ℝ) (Y : QuotientPoint → ℝ)
    {p : QuotientPoint} (hr : 0 < p.2) (hD : ContDiffAt ℝ 1 D p) (hk : ContDiffAt ℝ 1 k p)
    (hY : ContDiffAt ℝ 2 Y p) :
    ContDiffAt ℝ 1 (seedMasterEnergy D k a Y) p ∧ ContDiffAt ℝ 1 (seedMasterFlux D Y) p ∧
      angularSliceDeriv (seedMasterEnergy D k a Y) p + radialSliceDeriv (seedMasterFlux D Y) p =
        angularSliceDeriv D p * (radialSliceDeriv Y p)^2 +
          a*angularSliceDeriv k p/p.2^2*(Y p)^2 +
          2*angularSliceDeriv Y p*(seedMasterResidual D k a Y p+Y p) := by
  rcases p with ⟨u,r⟩
  let p : QuotientPoint := (u,r)
  let Yr := radialSliceDeriv Y
  let Yu := angularSliceDeriv Y
  have hYr := radialSliceDeriv_contDiffAt (m := 1) hY
  have hYu := seedMasterReduced_angular_smooth hY
  have hY₁ : ContDiffAt ℝ 1 Y p := hY.of_le (by decide)
  have hPotential : ContDiffAt ℝ 1 (fun q : QuotientPoint => 1+a*k q/q.2^2) p :=
    contDiffAt_const.add (((contDiffAt_const.mul hk).div (contDiffAt_snd.pow 2)
      (pow_ne_zero 2 hr.ne')))
  refine ⟨(hD.mul (hYr.pow 2)).add (hPotential.mul (hY₁.pow 2)),
    ((contDiffAt_const.mul (hYu.pow 2)).sub (((contDiffAt_const.mul hD).mul hYr).mul hYu)),?_⟩
  have hDu := seedUpper_sliceU hD.differentiableAt_one
  have hkU := seedUpper_sliceU hk.differentiableAt_one
  have hYu₀ := seedUpper_sliceU hY₁.differentiableAt_one
  have hYru := seedUpper_sliceU hYr.differentiableAt_one
  have hDr := seedUpper_sliceR hD.differentiableAt_one
  have hYrr := seedUpper_sliceR hYr.differentiableAt_one
  have hYur := seedUpper_sliceR hYu.differentiableAt_one
  have hEU : angularSliceDeriv (seedMasterEnergy D k a Y) p =
      angularSliceDeriv D p*(Yr p)^2 + D p*(2*(Yr p)^1*angularSliceDeriv Yr p) +
        (a*angularSliceDeriv k p/r^2*(Y p)^2 + (1+a*k p/r^2)*(2*(Y p)^1*Yu p)) :=
    ((hDu.mul (hYru.fun_pow 2)).add
      ((((hkU.const_mul a).div_const (r^2)).const_add 1).mul (hYu₀.fun_pow 2))).deriv
  have hFR : radialSliceDeriv (seedMasterFlux D Y) p =
      2*(2*(Yu p)^1*radialSliceDeriv Yu p) -
        ((2*radialSliceDeriv D p*Yr p + 2*D p*radialSliceDeriv Yr p)*Yu p +
          2*D p*Yr p*radialSliceDeriv Yu p) :=
    (((hYur.fun_pow 2).const_mul 2).sub (((hDr.const_mul 2).mul hYrr).mul hYur)).deriv
  have hDY : radialSliceDeriv (fun q => D q*Yr q) p =
      radialSliceDeriv D p*Yr p+D p*radialSliceDeriv Yr p :=
    seedMasterReduced_radial_mul hD.differentiableAt_one hYr.differentiableAt_one
  have hMixed : angularSliceDeriv Yr p = radialSliceDeriv Yu p := (radial_angular_comm hY).symm
  change angularSliceDeriv (seedMasterEnergy D k a Y) p + radialSliceDeriv (seedMasterFlux D Y) p =
    angularSliceDeriv D p*(Yr p)^2 + a*angularSliceDeriv k p/r^2*(Y p)^2 +
      2*Yu p*(2*radialSliceDeriv Yu p-radialSliceDeriv (fun q => D q*Yr q) p+a*k p/r^2*Y p+Y p)
  rw [hEU,hFR,hDY,hMixed]
  ring

private theorem seedMasterCurrent_tilted_scalar (d k A B s R U Z : ℝ)
    (hB : 1 ≤ B) (hd : B⁻¹ ≤ d ∧ d ≤ B) (hk : B⁻¹ ≤ k ∧ k ≤ B)
    (hs : 0 < s) (hsB : s*B ≤ 1/2) (hA : 0 ≤ A) :
    let N := R^2+U^2+(1+A)*Z^2
    let Q := d*R^2+(1+A*k)*Z^2+s*(2*U^2-2*d*R*U)
    min (1/(2*B)) s * N ≤ Q ∧ Q ≤ (2*B+3*s)*N := by
  intro N Q
  have hBp : 0 < B := by linarith
  have hd₀ : 0 ≤ d := (inv_pos.mpr hBp).le.trans hd.1
  have hInv : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
  have hsD : s*d ≤ 1/2 := (mul_le_mul_of_nonneg_left hd.2 hs.le).trans hsB
  have hU : 2*s^2*d*U^2 ≤ s*U^2 := by
    have h := mul_le_mul_of_nonneg_right hsD (mul_nonneg (show 0 ≤ 2*s by positivity) (sq_nonneg U))
    nlinarith only [h]
  have hdHalf : 0 ≤ d / 2 := div_nonneg hd₀ (by norm_num)
  have hMinus := mul_nonneg hdHalf (sq_nonneg (R-2*s*U))
  have hPlus := mul_nonneg hdHalf (sq_nonneg (R+2*s*U))
  have hLowQ : d/2*R^2+s*U^2+(1+A*k)*Z^2 ≤ Q := by
    dsimp only [Q]
    nlinarith only [hU,hMinus]
  have hHighQ : Q ≤ 3*d/2*R^2+3*s*U^2+(1+A*k)*Z^2 := by
    dsimp only [Q]
    nlinarith only [hU,hPlus]
  let l := min (1/(2*B)) s
  let H := 2*B+3*s
  have hlB : l ≤ B⁻¹/2 := by
    simpa only [l,div_eq_mul_inv,one_mul,mul_inv_rev] using (min_le_left (1/(2*B)) s)
  have hlR : l ≤ d/2 := hlB.trans (div_le_div_of_nonneg_right hd.1 (by norm_num))
  have hlU : l ≤ s := min_le_right _ _
  have hlG : l ≤ B⁻¹ := hlB.trans (by linarith [(inv_pos.mpr hBp).le])
  have hlZ : l*(1+A) ≤ 1+A*k := by
    calc
      _ ≤ B⁻¹*(1+A) := mul_le_mul_of_nonneg_right hlG (by linarith)
      _ ≤ _ := by nlinarith only [hInv,mul_le_mul_of_nonneg_left hk.1 hA]
  have hHR : 3*d/2 ≤ H := by dsimp only [H]; linarith [hd.2,hs.le,hBp.le]
  have hHU : 3*s ≤ H := by dsimp only [H]; linarith
  have hHZ : 1+A*k ≤ H*(1+A) := by
    calc
      _ ≤ B*(1+A) := by nlinarith only [hB,mul_le_mul_of_nonneg_left hk.2 hA]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith) (by linarith)
  constructor
  · apply le_trans _ hLowQ
    change l*N ≤ _
    dsimp only [N]
    rw [mul_add,mul_add,←mul_assoc]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hlR (sq_nonneg R))
      (mul_le_mul_of_nonneg_right hlU (sq_nonneg U))) (mul_le_mul_of_nonneg_right hlZ (sq_nonneg Z))
  · apply le_trans hHighQ
    change _ ≤ H*N
    dsimp only [N]
    rw [mul_add,mul_add,←mul_assoc]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hHR (sq_nonneg R))
      (mul_le_mul_of_nonneg_right hHU (sq_nonneg U))) (mul_le_mul_of_nonneg_right hHZ (sq_nonneg Z))

/-- The tilted current controls the radial and temporal derivatives and
scalar amplitude uniformly over any finite family, with explicit constants. -/
theorem seedMasterCurrent_tilted_modes {ι : Type*} [Fintype ι] (D k : QuotientPoint → ℝ)
    (a : ι → ℝ) (B s : ℝ) (Y : ι → QuotientPoint → ℝ) {p : QuotientPoint} (hr : 0 < p.2)
    (hB : 1 ≤ B) (hD : B⁻¹ ≤ D p ∧ D p ≤ B) (hk : B⁻¹ ≤ k p ∧ k p ≤ B)
    (hs : 0 < s) (hsB : s*B ≤ 1/2) (ha : ∀ i, 0 ≤ a i) :
    let E (q : QuotientPoint) := ∑ i, seedMasterEnergy D k (a i) (Y i) q
    let F (q : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) q
    let N := ∑ i, ((radialSliceDeriv (Y i) p)^2 + (angularSliceDeriv (Y i) p)^2 +
      (1+a i/p.2^2)*(Y i p)^2)
    min (1/(2*B)) s * N ≤ E p+s*F p ∧ E p+s*F p ≤ (2*B+3*s)*N := by
  intro E F N
  let A (i : ι) := a i/p.2^2
  have hA (i : ι) : 0 ≤ A i := div_nonneg (ha i) (pow_pos hr 2).le
  have hScale (i : ι) : a i*k p/p.2^2 = A i*k p := by dsimp only [A]; ring
  have hLocal (i : ι) :
      min (1/(2*B)) s * ((radialSliceDeriv (Y i) p)^2+(angularSliceDeriv (Y i) p)^2+(1+A i)*(Y i p)^2) ≤
        seedMasterEnergy D k (a i) (Y i) p+s*seedMasterFlux D (Y i) p ∧
      seedMasterEnergy D k (a i) (Y i) p+s*seedMasterFlux D (Y i) p ≤
        (2*B+3*s) * ((radialSliceDeriv (Y i) p)^2+(angularSliceDeriv (Y i) p)^2+(1+A i)*(Y i p)^2) := by
    simpa only [seedMasterEnergy,seedMasterFlux,hScale] using
      seedMasterCurrent_tilted_scalar (D p) (k p) (A i) B s
        (radialSliceDeriv (Y i) p) (angularSliceDeriv (Y i) p) (Y i p) hB hD hk hs hsB (hA i)
  have hTilt : E p+s*F p = ∑ i, (seedMasterEnergy D k (a i) (Y i) p+s*seedMasterFlux D (Y i) p) := by
    simp only [E,F,Finset.mul_sum,Finset.sum_add_distrib]
  rw [hTilt]
  dsimp only [N]
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (hLocal i).1,Finset.sum_le_sum fun i _ => (hLocal i).2⟩

/-- The tilted current comparison for a common angular coefficient. -/
theorem seedMasterCurrent_tilted {ι : Type*} [Fintype ι] (D k : QuotientPoint → ℝ)
    (a B s : ℝ) (Y : ι → QuotientPoint → ℝ) {p : QuotientPoint} (hr : 0 < p.2)
    (hB : 1 ≤ B) (hD : B⁻¹ ≤ D p ∧ D p ≤ B) (hk : B⁻¹ ≤ k p ∧ k p ≤ B)
    (hs : 0 < s) (hsB : s*B ≤ 1/2) (ha : 0 ≤ a) :
    let E (q : QuotientPoint) := ∑ i, seedMasterEnergy D k a (Y i) q
    let F (q : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) q
    let N := ∑ i, ((radialSliceDeriv (Y i) p)^2 + (angularSliceDeriv (Y i) p)^2 +
      (1+a/p.2^2)*(Y i p)^2)
    min (1/(2*B)) s * N ≤ E p+s*F p ∧ E p+s*F p ≤ (2*B+3*s)*N :=
  seedMasterCurrent_tilted_modes D k (fun _ => a) B s Y hr hB hD hk hs hsB (fun _ => ha)

private theorem seedMasterCurrent_scalar_bound (b du ku A R U Z W : ℝ)
    (hb : 1 ≤ b) (hdu : |du| ≤ b) (hku : |ku| ≤ b) (hA : 0 ≤ A) :
    |du*R^2+A*ku*Z^2+2*U*(W+Z)| ≤ (b+2)*(R^2+U^2+(1+A)*Z^2)+2*W^2 := by
  have hR : |du*R^2| ≤ b*R^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg R)]
    exact mul_le_mul_of_nonneg_right hdu (sq_nonneg R)
  have hK : |A*ku*Z^2| ≤ (A*b)*Z^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg (sq_nonneg Z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hku hA) (sq_nonneg Z)
  have hU : |2*U*(W+Z)| ≤ U^2+2*W^2+2*Z^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := two_mul_le_add_sq |U| |W+Z|
    rw [sq_abs,sq_abs] at h
    nlinarith only [h,sq_nonneg (W-Z)]
  have hYw : A*b+2 ≤ (b+2)*(1+A) := by nlinarith only [hb,hA]
  calc
    _ ≤ |du*R^2|+|A*ku*Z^2|+|2*U*(W+Z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ b*R^2+(A*b)*Z^2+(U^2+2*W^2+2*Z^2) := add_le_add (add_le_add hR hK) hU
    _ ≤ _ := by
      have hr := mul_le_mul_of_nonneg_right (show b ≤ b+2 by linarith) (sq_nonneg R)
      have hu := mul_le_mul_of_nonneg_right (show 1 ≤ b+2 by linarith) (sq_nonneg U)
      have hz := mul_le_mul_of_nonneg_right hYw (sq_nonneg Z)
      nlinarith only [hr,hu,hz]

/-- An additive error in the summed squared residuals contributes twice
that error to the divergence bound. -/
theorem seedMasterCurrent_divergence_error {ι : Type*} [Fintype ι] (D k : QuotientPoint → ℝ)
    (a : ι → ℝ) (B s H : ℝ) (Y : ι → QuotientPoint → ℝ) {p : QuotientPoint} (hr : 0 < p.2)
    (hB : 1 ≤ B) (hD : B⁻¹ ≤ D p ∧ D p ≤ B) (hk : B⁻¹ ≤ k p ∧ k p ≤ B)
    (hs : 0 < s) (hsB : s*B ≤ 1/2) (ha : ∀ i, 0 ≤ a i)
    (hDdiff : ContDiffAt ℝ 1 D p) (hkdiff : ContDiffAt ℝ 1 k p)
    (hYdiff : ∀ i, ContDiffAt ℝ 2 (Y i) p) (hDu : |angularSliceDeriv D p| ≤ B)
    (hku : |angularSliceDeriv k p| ≤ B)
    (hRes : ∑ i, (seedMasterResidual D k (a i) (Y i) p)^2 ≤
      B * (∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2)) + H) :
    let E (q : QuotientPoint) := ∑ i, seedMasterEnergy D k (a i) (Y i) q
    let F (q : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) q
    |angularSliceDeriv E p + radialSliceDeriv F p| ≤
      ((3*B+2)/min (1/(2*B)) s)*(E p+s*F p) + 2*H := by
  intro E F
  let A (i : ι) := a i/p.2^2
  let ε (i : ι) := seedMasterResidual D k (a i) (Y i) p
  let Nr (i : ι) := (radialSliceDeriv (Y i) p)^2 + (angularSliceDeriv (Y i) p)^2 + (1+A i)*(Y i p)^2
  let N := ∑ i, Nr i
  let term (i : ι) := angularSliceDeriv D p*(radialSliceDeriv (Y i) p)^2 +
    A i*angularSliceDeriv k p*(Y i p)^2 + 2*angularSliceDeriv (Y i) p*(ε i+Y i p)
  have hA (i : ι) : 0 ≤ A i := div_nonneg (ha i) (pow_pos hr 2).le
  have hCurr (i : ι) := seedMasterCurrent_identity D k (a i) (Y i) hr hDdiff hkdiff (hYdiff i)
  have hSumE : angularSliceDeriv E p = ∑ i, angularSliceDeriv (seedMasterEnergy D k (a i) (Y i)) p :=
    (HasDerivAt.fun_sum fun i _ => seedUpper_sliceU (hCurr i).1.differentiableAt_one).deriv
  have hSumF : radialSliceDeriv F p = ∑ i, radialSliceDeriv (seedMasterFlux D (Y i)) p :=
    (HasDerivAt.fun_sum fun i _ => seedUpper_sliceR (hCurr i).2.1.differentiableAt_one).deriv
  have hSum : angularSliceDeriv E p+radialSliceDeriv F p = ∑ i, term i := by
    rw [hSumE,hSumF,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hCurr i).2.2]
    dsimp only [term,A,ε]
    ring
  have hTerms : ∑ i, |term i| ≤ (B+2)*N+2*∑ i, (ε i)^2 := by
    dsimp only [N]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => seedMasterCurrent_scalar_bound B (angularSliceDeriv D p)
      (angularSliceDeriv k p) (A i) (radialSliceDeriv (Y i) p) (angularSliceDeriv (Y i) p) (Y i p) (ε i) hB hDu hku (hA i)
  have hResN : ∑ i, (ε i)^2 ≤ B*N+H := by
    refine hRes.trans (add_le_add ?_ le_rfl)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Finset.sum_le_sum
    intro i _
    dsimp only [Nr]
    nlinarith only [sq_nonneg (angularSliceDeriv (Y i) p),mul_nonneg (hA i) (sq_nonneg (Y i p))]
  have hSN : |angularSliceDeriv E p+radialSliceDeriv F p| ≤ (3*B+2)*N+2*H := by
    rw [hSum]
    apply le_trans (Finset.abs_sum_le_sum_abs term Finset.univ)
    exact hTerms.trans (by nlinarith only [hResN])
  have hLower : min (1/(2*B)) s * N ≤ E p+s*F p :=
    (seedMasterCurrent_tilted_modes D k a B s Y hr hB hD hk hs hsB ha).1
  have hPos : 0 < min (1/(2*B)) s := lt_min (by positivity) hs
  have hNorm : N ≤ (E p+s*F p)/min (1/(2*B)) s :=
    (le_div_iff₀ hPos).2 (by simpa only [mul_comm N] using hLower)
  apply hSN.trans
  calc
    _ ≤ (3*B+2)*((E p+s*F p)/min (1/(2*B)) s)+2*H :=
      add_le_add (mul_le_mul_of_nonneg_left hNorm (by linarith)) le_rfl
    _ = _ := by ring

/-- A sum of signed currents has a divergence bound with no dependence
on the angular coefficient or the number of modes. -/
theorem seedMasterCurrent_divergence_modes {ι : Type*} [Fintype ι] (D k : QuotientPoint → ℝ)
    (a : ι → ℝ) (B s : ℝ) (Y : ι → QuotientPoint → ℝ) {p : QuotientPoint} (hr : 0 < p.2)
    (hB : 1 ≤ B) (hD : B⁻¹ ≤ D p ∧ D p ≤ B) (hk : B⁻¹ ≤ k p ∧ k p ≤ B)
    (hs : 0 < s) (hsB : s*B ≤ 1/2) (ha : ∀ i, 0 ≤ a i)
    (hDdiff : ContDiffAt ℝ 1 D p) (hkdiff : ContDiffAt ℝ 1 k p)
    (hYdiff : ∀ i, ContDiffAt ℝ 2 (Y i) p) (hDu : |angularSliceDeriv D p| ≤ B)
    (hku : |angularSliceDeriv k p| ≤ B)
    (hRes : ∑ i, (seedMasterResidual D k (a i) (Y i) p)^2 ≤
      B * ∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2)) :
    let E (q : QuotientPoint) := ∑ i, seedMasterEnergy D k (a i) (Y i) q
    let F (q : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) q
    |angularSliceDeriv E p + radialSliceDeriv F p| ≤
      ((3*B+2)/min (1/(2*B)) s)*(E p+s*F p) := by
  simpa only [mul_zero,add_zero] using
    seedMasterCurrent_divergence_error D k a B s 0 Y hr hB hD hk hs hsB ha
      hDdiff hkdiff hYdiff hDu hku (by simpa only [add_zero] using hRes)

/-- The divergence estimate for a common angular coefficient. -/
theorem seedMasterCurrent_divergence {ι : Type*} [Fintype ι] (D k : QuotientPoint → ℝ)
    (a B s : ℝ) (Y : ι → QuotientPoint → ℝ) {p : QuotientPoint} (hr : 0 < p.2)
    (hB : 1 ≤ B) (hD : B⁻¹ ≤ D p ∧ D p ≤ B) (hk : B⁻¹ ≤ k p ∧ k p ≤ B)
    (hs : 0 < s) (hsB : s*B ≤ 1/2) (ha : 0 ≤ a)
    (hDdiff : ContDiffAt ℝ 1 D p) (hkdiff : ContDiffAt ℝ 1 k p)
    (hYdiff : ∀ i, ContDiffAt ℝ 2 (Y i) p) (hDu : |angularSliceDeriv D p| ≤ B)
    (hku : |angularSliceDeriv k p| ≤ B)
    (hRes : ∑ i, (seedMasterResidual D k a (Y i) p)^2 ≤
      B * ∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2)) :
    let E (q : QuotientPoint) := ∑ i, seedMasterEnergy D k a (Y i) q
    let F (q : QuotientPoint) := ∑ i, seedMasterFlux D (Y i) q
    |angularSliceDeriv E p + radialSliceDeriv F p| ≤
      ((3*B+2)/min (1/(2*B)) s)*(E p+s*F p) :=
  seedMasterCurrent_divergence_modes D k (fun _ => a) B s Y hr hB hD hk hs hsB
    (fun _ => ha) hDdiff hkdiff hYdiff hDu hku hRes

end QG.Scalar.Laboratory
