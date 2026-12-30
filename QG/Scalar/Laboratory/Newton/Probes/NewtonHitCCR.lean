import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedCoherentIterated

/-! Canonical commutators on the smaller total count projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition
open private coherentCreator_tangent from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedCoherentIterated

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def hitCoherentKernel (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), z ^ k / k.factorial

private theorem hit_coherent_pair (n : ℕ) {f r : Amp} (hf : Amplitude f) (hr : Amplitude r) :
    ⟪completedSectors.expVec f, newtonHitQ n (completedSectors.expVec r)⟫_ℂ =
      hitCoherentKernel n (pairAmp f r) := by
  let S := completedSectors
  rw [← (S.inner (S.expVec f) (newtonHitQ n (S.expVec r))).tsum_eq]
  have hCoeff (k : ℕ) : sectorInner (S.wave k (S.expVec f))
      (S.wave k (newtonHitQ n (S.expVec r))) =
        if k < n+1 then pairAmp f r ^ k / k.factorial else 0 := by
    have hWave : S.wave k (newtonHitQ n (S.expVec r)) =ᵐ[volume]
        if k < n+1 then exponentialSector r k else 0 := by
      have hCut : S.wave k (newtonHitQ n (S.expVec r)) =ᵐ[volume]
          if k ≤ n then S.wave k (S.expVec r) else 0 := Fields.particleCut_wave S n k (S.expVec r)
      filter_upwards [hCut, S.exponential hr k] with x hx hExp
      by_cases hk : k ≤ n
      · simpa only [Nat.lt_succ_iff, hk, ite_true, hExp] using hx
      · simpa only [Nat.lt_succ_iff, hk, ite_false] using hx
    rw [sectorInner_congr (S.exponential hf k) hWave]
    by_cases hk : k < n+1
    · simp only [hk, ite_true, exponential_inner]
    · simp [hk, sectorInner]
  simp_rw [hCoeff]
  rw [tsum_eq_sum (s := Finset.range (n+1)) (by
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [ite_eq_right hk])]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)

private theorem hit_kernel_deriv (n : ℕ) (a b : ℂ) :
    HasDerivAt (fun t : ℝ => hitCoherentKernel (n+1) ((t : ℂ) * b + a))
      (b * hitCoherentKernel n a) 0 := by
  let L (t : ℝ) := (t : ℂ) * b + a
  have hL : HasDerivAt L b 0 := by
    simpa only [Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const b).add_const a
  have hTerm (k : ℕ) : HasDerivAt (fun t => L t ^ (k+1) / (k+1).factorial)
      (b * (a ^ k / k.factorial)) 0 := by
    refine ((hL.fun_pow (k+1)).div_const ((k+1).factorial : ℂ)).congr_deriv ?_
    simp only [L, Complex.ofReal_zero, zero_mul, zero_add, Nat.cast_succ, Nat.succ_sub_one,
      Nat.factorial_succ, Nat.cast_mul]
    have hFactor : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hSucc : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
  have hSum := HasDerivAt.sum (u := Finset.range (n+1)) fun k _ => hTerm k
  have hShift (t : ℝ) : hitCoherentKernel (n+1) (L t) =
      (∑ k ∈ Finset.range (n+1), L t ^ (k+1) / (k+1).factorial) + 1 := by
    simp only [hitCoherentKernel, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
  change HasDerivAt (fun t => hitCoherentKernel (n+1) (L t)) _ 0
  simp_rw [hShift]
  simpa only [Finset.sum_apply, hitCoherentKernel, Finset.mul_sum] using hSum.add_const 1

private theorem hit_projected_tangent (n : ℕ) {g r : Amp} (hg : Amplitude g) (hr : Amplitude r) :
    HasDerivAt (fun t : ℝ => newtonHitQ (n+1) (completedSectors.expVec ((t : ℂ) • g + r)))
      ((newtonHitLower (n+1) hg).adjoint (completedSectors.expVec r)) 0 := by
  let S := completedSectors
  obtain ⟨G⟩ := oneDateLadder_exists S hg
  obtain ⟨b, _, hb⟩ := oneDateLadder_coherent hg hr G
  have hTangent := coherentCreator_tangent S hg hr hb
  let P := newtonHitQ (n+1)
  have hCut := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hTangent
  change HasDerivAt (fun t : ℝ => P (S.expVec ((t : ℂ) • g + r))) (P b) 0 at hCut
  refine hCut.congr_deriv ?_
  apply eqByTotal S.total
  rintro ⟨f, hf⟩
  change ⟪S.expVec f, P b⟫_ℂ = ⟪S.expVec f, (newtonHitLower (n+1) hg).adjoint (S.expVec r)⟫_ℂ
  have hScalar := ((innerSL ℂ (S.expVec f)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hCut
  change HasDerivAt (fun t : ℝ => ⟪S.expVec f, P (S.expVec ((t : ℂ) • g + r))⟫_ℂ)
    ⟪S.expVec f, P b⟫_ℂ 0 at hScalar
  simp_rw [show ∀ t : ℝ, ⟪S.expVec f, P (S.expVec ((t : ℂ) • g + r))⟫_ℂ =
      hitCoherentKernel (n+1) ((t : ℂ) * pairAmp f g + pairAmp f r) from fun t => by
    rw [hit_coherent_pair _ hf (amplitude_add (amplitude_smul _ hg) hr),
      pair_add_right (amplitude_smul _ hg) hr hf, pair_smul_right]] at hScalar
  rw [ContinuousLinearMap.adjoint_inner_right, newtonHitLower_coherent n hg hf, inner_smul_left,
    pair_conj, ← ContinuousLinearMap.adjoint_inner_right, newtonHitQ_adj, hit_coherent_pair n hf hr]
  exact hScalar.unique (hit_kernel_deriv n (pairAmp f r) (pairAmp f g))

private theorem hit_lower_cut {n m : ℕ} (h : n ≤ m) {f r : Amp}
    (hf : Amplitude f) (hr : Amplitude r) :
    newtonHitLower m hf (newtonHitQ n (completedSectors.expVec r)) =
      pairAmp f r • (if n = 0 then 0 else newtonHitQ (n-1) (completedSectors.expVec r)) := by
  rw [show newtonHitLower m hf (newtonHitQ n (completedSectors.expVec r)) =
      newtonHitLower n hf (completedSectors.expVec r) from
    DFunLike.congr_fun (newtonHitLower_right h hf) _]
  cases n with
  | zero => simp [newtonHitLower]
  | succ n => simpa only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] using
      newtonHitLower_coherent n hf hr

private theorem hit_creator_cut {n m : ℕ} (h : n < m) {g : Amp} (hg : Amplitude g) :
    (newtonHitLower m hg).adjoint * newtonHitQ n = (newtonHitLower (n+1) hg).adjoint := by
  have he := congrArg star (newtonHitLower_left h hg)
  simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint, newtonHitQ_adj] using he

/-- Both physical ladder commutators hold away from the upper count boundary. -/
theorem newton_hit_ccr {n m : ℕ} (hn : n < m) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let A := newtonHitLower m hf
    let B := newtonHitLower m hg
    let Q := newtonHitQ n
    (A*B-B*A)*Q = 0 ∧ (A*B.adjoint-B.adjoint*A)*Q = pairAmp f g • Q := by
  intro A B Q
  let S := completedSectors
  constructor
  · apply onTotal S.total
    rintro ⟨r, hr⟩
    let u := S.expVec r
    change A (B (Q u)) - B (A (Q u)) = 0
    rw [hit_lower_cut hn.le hg hr, hit_lower_cut hn.le hf hr, map_smul, map_smul]
    by_cases hZero : n = 0
    · simp [hZero]
    · simp only [hZero, ite_false]
      have hPred : n-1 ≤ m := (Nat.sub_le n 1).trans hn.le
      rw [hit_lower_cut hPred hf hr, hit_lower_cut hPred hg hr,
        smul_comm (pairAmp g r) (pairAmp f r), sub_self]
  · apply onTotal S.total
    rintro ⟨r, hr⟩
    let u := S.expVec r
    let x (t : ℝ) := S.expVec ((t : ℂ) • g + r)
    let w := (newtonHitLower n hg).adjoint u
    have hCut (k : ℕ) (hk : k < m) : B.adjoint (newtonHitQ k u) =
        (newtonHitLower (k+1) hg).adjoint u := DFunLike.congr_fun (hit_creator_cut hk hg) u
    have hUpper : HasDerivAt (fun t => newtonHitQ (n+1) (x t)) (B.adjoint (Q u)) 0 := by
      rw [hCut n hn]
      exact hit_projected_tangent n hg hr
    have hLower : HasDerivAt (fun t => Q (x t)) w 0 := by
      have h := (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hit_projected_tangent n hg hr)
      change HasDerivAt (fun t => Q (newtonHitQ (n+1) (x t)))
        (Q ((newtonHitLower (n+1) hg).adjoint u)) 0 at h
      have hQ (v : completedHilbert.E) : Q (newtonHitQ (n+1) v) = Q v :=
        DFunLike.congr_fun (newtonHitQ_mul (Nat.le_succ n)).1 v
      have hOut : Q ((newtonHitLower (n+1) hg).adjoint u) = w := by
        have he := congrArg star (newtonHitLower_right (Nat.le_succ n) hg)
        simp only [star_mul, ContinuousLinearMap.star_eq_adjoint, newtonHitQ_adj] at he
        exact DFunLike.congr_fun he u
      simpa only [hQ, hOut] using h
    have hAction (t : ℝ) : A (newtonHitQ (n+1) (x t)) =
        pairAmp f ((t : ℂ) • g + r) • Q (x t) := by
      rw [show A (newtonHitQ (n+1) (x t)) = newtonHitLower (n+1) hf (x t) from
        DFunLike.congr_fun (newtonHitLower_right hn hf) (x t)]
      exact newtonHitLower_coherent n hf (amplitude_add (amplitude_smul _ hg) hr)
    have hScal : HasDerivAt (fun t : ℝ => pairAmp f ((t : ℂ) • g + r)) (pairAmp f g) 0 := by
      simp_rw [pair_add_right (amplitude_smul _ hg) hr hf, pair_smul_right]
      simpa only [Complex.ofReal_one, one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (pairAmp f g)).add_const (pairAmp f r)
    have hApplied := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hUpper
    change HasDerivAt (fun t => A (newtonHitQ (n+1) (x t))) (A (B.adjoint (Q u))) 0 at hApplied
    simp_rw [hAction] at hApplied
    have hDerivative : A (B.adjoint (Q u)) = pairAmp f r • w + pairAmp f g • Q u := by
      simpa only [x, u, Complex.ofReal_zero, zero_smul, zero_add] using
        hApplied.unique (hScal.fun_smul hLower)
    have hNormal : B.adjoint (A (Q u)) = pairAmp f r • w := by
      rw [hit_lower_cut hn.le hf hr, map_smul]
      congr 1
      by_cases hZero : n = 0
      · simp [hZero, w, newtonHitLower]
      · rw [ite_eq_right hZero, hCut (n-1) ((Nat.sub_le n 1).trans_lt hn)]
        rw [show n-1+1 = n by omega]
    change A (B.adjoint (Q u)) - B.adjoint (A (Q u)) = pairAmp f g • Q u
    rw [hDerivative, hNormal, add_sub_cancel_left]

end QG.Scalar.Laboratory
