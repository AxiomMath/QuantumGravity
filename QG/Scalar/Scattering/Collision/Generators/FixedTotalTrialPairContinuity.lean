import QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel
import QG.Scalar.Scattering.Collision.Mixed.MixedTrialPrescription

/-! Regularity of every trial quartic spin entry at a positive active total. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel

open private pairChargeMultiplier_continuousAt ae_mixedPairFraction_pos
  from QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel

private theorem continuousAt_positive_loopInput {t r μ C : ℝ} (ht : 0 < t)
    (hr₀ : 0 < r) (hr₁ : r < 1) (hμ : 0 < μ) :
    ContinuousAt (fun s => loopInput s r μ C) t := by
  let σ : Fin 3 → ℝ := ![1, -r, -(1-r)]
  have hσ (i : Fin 3) : σ i ≠ 0 := by
    fin_cases i <;> simp [σ, hr₀.ne', sub_ne_zero.mpr hr₁.ne]
  let a (s : ℝ) (i : Fin 3) := s * σ i
  let L (s : ℝ) (i : Fin 3) := (Real.log (|a s i| / μ^2) : ℂ) -
    if 0 < σ i then Complex.I * Real.pi else 0
  let A (s : ℝ) (i j : Fin 3) := (a s i ^ 4 + a s j ^ 4) / (8 * a s i * a s j)
  let B (s : ℝ) (i : Fin 3) := (163*(a s (i+1)^2+a s (i+2)^2) + 43*a s (i+1)*a s (i+2)) / 960
  have ca (i : Fin 3) : Continuous (fun s => a s i) := continuous_id.mul continuous_const
  have ha (i : Fin 3) : a t i ≠ 0 := mul_ne_zero ht.ne' (hσ i)
  have cL (i : Fin 3) : ContinuousAt (fun s => L s i) t := by
    have hc : ContinuousAt (fun s => Real.log (|a s i| / μ^2)) t :=
      ((ca i).abs.div_const (μ^2)).continuousAt.log (div_ne_zero (abs_ne_zero.mpr (ha i)) (pow_ne_zero _ hμ.ne'))
    exact (Complex.continuous_ofReal.continuousAt.comp hc).sub continuousAt_const
  have cA (i j : Fin 3) : ContinuousAt (fun s => (A s i j : ℂ)) t := by
    apply Complex.continuous_ofReal.continuousAt.comp
    exact (((ca i).pow 4).add ((ca j).pow 4)).continuousAt.div
      (((continuous_const.mul (ca i)).mul (ca j)).continuousAt)
      (mul_ne_zero (mul_ne_zero (by norm_num) (ha i)) (ha j))
  have cB (i : Fin 3) : Continuous (fun s => (B s i : ℂ)) := by
    unfold B
    fun_prop
  have cTerm (i j : Fin 3) : ContinuousAt
      (fun s => if i < j then (A s i j : ℂ) * (L s i - L s j)^2 else 0) t := by
    split_ifs
    · exact (cA i j).mul (((cL i).sub (cL j)).pow 2)
    · exact continuousAt_const
  let F (s : ℝ) := (-16 : ℂ) * (∑ i, ∑ j, if i < j then (A s i j : ℂ) * (L s i - L s j)^2 else 0) -
    32 * (∑ i, (B s i : ℂ) * L s i) + C * (∑ i, (a s i)^2 : ℝ)
  have csum {E : Type} [NormedAddCommGroup E] {f : Fin 3 → ℝ → E}
      (h : ∀ i, ContinuousAt (f i) t) : ContinuousAt (fun s => ∑ i, f i s) t := by
    rw [show (fun s => ∑ i, f i s) = (fun s => f 0 s + f 1 s + f 2 s) from
      funext fun s => Fin.sum_univ_three _]
    exact ((h 0).add (h 1)).add (h 2)
  have cF : ContinuousAt F t := by
    unfold F
    apply ContinuousAt.add
    · apply ContinuousAt.sub
      · exact continuousAt_const.mul (csum fun i => csum fun j => cTerm i j)
      · exact continuousAt_const.mul (csum fun i => (cB i).continuousAt.mul (cL i))
    · exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (csum fun i => (ca i).continuousAt.pow 2))
  apply cF.congr
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hval (i : Fin 3) : a s i = (![s, -s*r, -s*(1-r)] : Fin 3 → ℝ) i := by
    fin_cases i
    · simp [a, σ]
    · simp [a, σ]
    · simp [a, σ]; ring
  have hL (i : Fin 3) : L s i = (Real.log (|a s i| / μ^2) : ℂ) -
      if 0 < a s i then Complex.I * Real.pi else 0 := by
    simp only [L, a, mul_pos_iff_of_pos_left (show 0 < s from hs)]
  simp only [F, hL, A, B, hval, loopInput]

private theorem continuousAt_scalarTrialValue (A : CollisionData) {t x : ℝ} (ht : 0 < t)
    (hd : 0 < (1-x)/2*(1-(1-x)/2)) :
    ContinuousAt (fun s =>
      let r := (1-x)/2
      let d := r*(1-r)
      let w := s * Real.sqrt (1-d)
      let v := d / (1-d)^(3/2 : ℝ)
      let z := 4*w/v
      let α := A.zeta (w/A.edge)
      let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
      α*(Real.pi*z*Q + Q^2*(loopInput s r A.μ A.contact).re) + (1-α)*Real.pi*A.u z) t := by
  let r := (1-x)/2
  let d := r*(1-r)
  let w (s : ℝ) := s * Real.sqrt (1-d)
  let v := d / (1-d)^(3/2 : ℝ)
  let z (s : ℝ) := 4*w s/v
  let α (s : ℝ) := A.zeta (w s/A.edge)
  let Q (s : ℝ) := edgeQ A.χ (w s) v
  have hd₁ : d < 1 := by dsimp [d]; nlinarith [sq_nonneg (r-1/2)]
  change 0 < r*(1-r) at hd
  have hr₀ : 0 < r := by nlinarith [sq_nonneg r]
  have hr₁ : r < 1 := by nlinarith [sq_nonneg (1-r)]
  have hw : 0 < w t := mul_pos ht (Real.sqrt_pos.mpr (sub_pos.mpr hd₁))
  have hz : 0 < z t := by
    exact div_pos (mul_pos (by norm_num) hw) (div_pos hd (Real.rpow_pos_of_pos (sub_pos.mpr hd₁) _))
  have cw : Continuous w := continuous_id.mul continuous_const
  have cz : Continuous z := (cw.const_mul 4).div_const _
  have cα : Continuous α := continuous_const.sub ((A.smooth 0).continuous.comp ((cw.div_const _).const_mul 2))
  have cQ : ContinuousAt Q t := by
    have hQ := (contDiffOn_edgeQ A 0).continuousOn.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (w t,v) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hw,mem_univ _⟩))
    have hwv : ContinuousAt (fun s => (w s,v)) t := cw.continuousAt.prodMk continuousAt_const
    exact hQ.comp_of_eq hwv rfl
  have cL := Complex.continuous_re.continuousAt.comp (continuousAt_positive_loopInput ht hr₀ hr₁ A.small.1
    (C := A.contact))
  have cU := ((A.positive.2.2.2.1).continuousAt (Ioi_mem_nhds hz)).comp cz.continuousAt
  have hc : ContinuousAt (fun s => α s * (Real.pi*z s*Q s + (Q s)^2*(loopInput s r A.μ A.contact).re) +
      (1-α s)*Real.pi*A.u (z s)) t :=
    (cα.continuousAt.mul (((cz.continuousAt.const_mul _).mul cQ).add ((cQ.pow 2).mul cL))).add
      ((((continuousAt_const (y := (1 : ℝ))).sub cα.continuousAt).mul continuousAt_const).mul cU)
  apply hc.congr
  refine Eventually.of_forall fun s => ?_
  by_cases hs : w s ≤ A.edge
  · simp [r, d, w, v, z, α, Q, hs]
  · have hw' : 1 ≤ w s / A.edge := (one_le_div A.small.2.1).mpr (le_of_not_ge hs)
    have hzero : α s = 0 := by
      unfold α CollisionData.zeta
      rw [A.step.2.2 _ (by linarith), sub_self]
    change α s * (Real.pi * z s * Q s + Q s ^ 2 * (loopInput s r A.μ A.contact).re) +
        (1-α s)*Real.pi*A.u (z s) =
      α s * (Real.pi * z s * (if w s ≤ A.edge then Q s else 0) +
        (if w s ≤ A.edge then Q s else 0) ^ 2 * (loopInput s r A.μ A.contact).re) +
        (1-α s)*Real.pi*A.u (z s)
    rw [hzero, zero_mul, zero_mul]

set_option maxHeartbeats 2000000 in
/-- Continuity of the trial quartic along a continuous regular shell chart
whose selected angle is locally constant and away from both pair poles. -/
theorem continuousAt_trialPair_of_pairCos {X : Type*} [TopologicalSpace X]
    (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    {k : X → Shell 2 × Shell 2} {z : X} (ck : ContinuousAt k z)
    (hk : k z ∈ treeRegular 2 2) (i j : Spins 2) {x : ℝ}
    (hx : ∀ᶠ Q in 𝓝 z, pairCos (k Q).1 (k Q).2 i j = x)
    (hd : 0 < (1-x)/2*(1-(1-x)/2)) :
    ContinuousAt (fun Q => trialPrescribedBlock A c β 2 2 (k Q).1 (k Q).2 i j) z := by
  change ContinuousAt (fun Q => pairKernel A c false (k Q).1 (k Q).2 i j +
    trialPairCorrection A c β (k Q).1 (k Q).2 i j) z
  let t (Q : X) := c.G * invariantMass (total (k Q).1) ^ 2 / c.hbar
  have ht : 0 < t z := div_pos (mul_pos c.gravity (pow_pos hk.1.2 _)) c.quantum
  have ct₀ : Continuous (fun p : Shell 2 => c.G * invariantMass (total p) ^ 2 / c.hbar) := by
    have htotal : Continuous (total (n := 2)) := by
      unfold total nullVec
      fun_prop
    have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
    exact (((hm.comp htotal).pow 2).const_mul c.G).div_const c.hbar
  have ct : ContinuousAt t z := ct₀.continuousAt.comp ck.fst
  have ctree : ContinuousAt (fun Q => treeEntry c (k Q).1 (k Q).2 i j) z := by
    exact (smooth_treeEntry c i j _ hk.1.1 hk.2.1.1 hk.2.2).continuousAt.comp ck
  have cbase : ContinuousAt (fun Q => pairKernel A c false (k Q).1 (k Q).2 i j) z := by
    by_cases hs : allScalar i ∧ allScalar j
    · have hc := (continuousAt_scalarTrialValue A ht hd).comp ct
      apply (Complex.continuous_ofReal.continuousAt.comp hc).congr
      filter_upwards [hx] with Q hQ
      simp only [pairKernel, ite_eq_left hs, hQ, t]
      rfl
    · have hlt : (1-x)/2*(1-(1-x)/2) < 1 := by
        nlinarith [sq_nonneg x]
      have hc := (pairChargeMultiplier_continuousAt A ht rfl hd hlt).comp ct
      have h := (ctree.div_const 2).mul (Complex.continuous_ofReal.continuousAt.comp hc)
      apply h.congr
      filter_upwards [hx] with Q hQ
      simp only [pairKernel, ite_eq_right hs, hQ, t,
        Bool.false_eq_true, false_and, ite_false, add_zero, pairChargeMultiplier]
      rfl
  have ccorr : ContinuousAt (fun Q => trialPairCorrection A c β (k Q).1 (k Q).2 i j) z := by
    by_cases hs : mixedPair i ∧ mixedPair j
    · have hc := ((hβ.continuousAt (Ioi_mem_nhds ht)).comp ct).mul
        (continuousAt_const (y := A.bump x))
      have h := (ctree.div_const 2).mul (Complex.continuous_ofReal.continuousAt.comp hc)
      apply h.congr
      filter_upwards [hx] with Q hQ
      simp only [trialPairCorrection, ite_eq_left hs, hQ, t]
      rfl
    · simpa only [trialPairCorrection, ite_eq_right hs] using (continuousAt_const (y := (0 : ℂ)) (x := z))
  exact cbase.add ccorr

set_option maxHeartbeats 2000000 in
/-- The trial quartic has continuous physical entries at every positive
timelike active total for nonpolar angles, in all particle and spin sectors. -/
theorem continuousAt_trialPair_boostedRest (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) {P : Four} (hP : P ∈ futureCone) {a b : Angle}
    (hab : 0 < pairFraction a b) (i j : Spins 2) :
    ContinuousAt (fun Q => trialPrescribedBlock A c β 2 2 (boostedRestPair Q a) (boostedRestPair Q b) i j) P := by
  let k (Q : Four) := (boostedRestPair Q a, boostedRestPair Q b)
  let x := ⟪(if lead i = 0 then a.val else -a.val), (if lead j = 0 then b.val else -b.val)⟫_ℝ
  have cx (Q : Four) (hQ : Q ∈ futureCone) : pairCos (k Q).1 (k Q).2 i j = x :=
    pairCos_boostedRestPair Q hQ a b i j
  have hx : (1-x)/2*(1-(1-x)/2) = pairFraction a b := by
    have he := pairFraction_boostedRestPair P hP a b i j
    change (1-pairCos (k P).1 (k P).2 i j)/2*(1-(1-pairCos (k P).1 (k P).2 i j)/2) = _ at he
    rwa [cx P hP] at he
  have cPair (d : Angle) : ContinuousAt (fun Q => boostedRestPair Q d) P := by
    have hp : ContinuousAt (fun Q : Four => (Q,d)) P := continuousAt_id.prodMk continuousAt_const
    have hd : ContinuousAt (fun z : Four × Angle => boostedRestPair z.1 z.2) (P,d) :=
      continuousAt_boostedRestPair hP
    exact hd.comp (f := fun Q : Four => (Q,d)) hp
  have hk : k P ∈ treeRegular 2 2 := by
    refine ⟨massShell_boostedRestPair P hP a, massShell_boostedRestPair P hP b, ?_⟩
    intro B hB
    change squareMass (signedLegs (boostedRestPair P a) (boostedRestPair P b)) B ≠ 0
    rw [signedLegs_boostedRestPair P hP a b, squareMass_lorentz]
    exact (opposite_regular _ (invariantMass_pos_of_future P hP) a b hab).2.2 B hB
  have ck : ContinuousAt k P := (cPair a).prodMk (cPair b)
  exact continuousAt_trialPair_of_pairCos A c β hβ ck hk i j
    ((show ∀ᶠ Q in 𝓝 P, Q ∈ futureCone from isOpen_futureCone.mem_nhds hP).mono
      (fun Q hQ => cx Q hQ)) (hx.symm ▸ hab)

/-- For any fixed incident angle, continuity holds for almost every output
angle in the invariant two-body phase measure. -/
theorem ae_continuousAt_trialPair_boostedRest (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) (a : Angle) : ∀ᵐ b ∂phaseTwo,
    ∀ P ∈ futureCone, ∀ i j : Spins 2,
      ContinuousAt (fun Q => trialPrescribedBlock A c β 2 2 (boostedRestPair Q a) (boostedRestPair Q b) i j) P :=
  (ae_mixedPairFraction_pos a).mono fun _ hab P hP i j =>
    continuousAt_trialPair_boostedRest A c β hβ (P := P) hP hab i j

end QG.Scalar.Scattering
