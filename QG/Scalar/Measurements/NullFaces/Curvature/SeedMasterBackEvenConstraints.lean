import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackEvenRows

/-! Reconstruction of the original even fields and radial constraints. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReducedP₀ seedMasterReduced_Ar
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints
open private seedMasterReduced_radial_const seedMasterReduced_radial_radius
  seedMasterReduced_radial_radiusFour seedMasterReduced_radial_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Recover the exact reduced reads and physical radial equations on an open
positive patch. The first column is prescribed to vanish at degree one. -/
theorem seedMasterBackEven_constraints (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 2 ≤ a)
    {O : Set QuotientPoint} (hO : IsOpen O) (hSub : O ⊆ (P.realize hχ hz).patch)
    {H n R₀ : QuotientPoint → Duo} (hH : ContDiffOn ℝ ∞ H O)
    (hn : ContDiffOn ℝ ∞ n O) (hR : ContDiffOn ℝ ∞ R₀ O)
    (hRows : ∀ p ∈ O, seedMasterReducedAt P a H n R₀ p)
    (hDipole : a = 2 → ∀ p ∈ O, H p 0 = 0) :
    let s (q : QuotientPoint) := H q 0 / (polarA c a*q.2)
    let ψ (q : QuotientPoint) := H q 1 / q.2
    let U (q : QuotientPoint) := -R₀ q 0
    let ℓ (q : QuotientPoint) := R₀ q 1
    let w (q : QuotientPoint) := c.gamma/2*(seedMasterReducedP₀ P q*H q 1-n q 1) -
      a*q.2^2*U q+P.fields.V q*ℓ q
    ContDiffOn ℝ ∞ s O ∧ ContDiffOn ℝ ∞ ψ O ∧ ContDiffOn ℝ ∞ U O ∧
      ContDiffOn ℝ ∞ ℓ O ∧ ContDiffOn ℝ ∞ w O ∧
      Set.EqOn H (seedMasterReducedH c a s ψ) O ∧
      Set.EqOn n (seedMasterReducedMomentum P a s ψ U ℓ w) O ∧
      Set.EqOn R₀ (seedMasterReducedR U ℓ) O ∧
      (∀ p ∈ O, seedMasterReducedConstraints P a s ψ U ℓ w p ∧
        radialSliceDeriv w p = P.fields.k p*ℓ p +
          c.gamma*(P.fields.k p/p.2^2)*n p 0/2 -
            a*(2*p.2*U p+p.2^2*radialSliceDeriv U p)) := by
  intro s ψ U ℓ w
  let A := polarA c a
  let X (q : QuotientPoint) := H q 0
  let Z (q : QuotientPoint) := H q 1
  let F := radialSliceDeriv P.fields.φ
  let P₀ := seedMasterReducedP₀ P
  let Q := seedMasterReducedQ P U
  have hChart : O ⊆ P.U ×ˢ P.S := fun p hp => ⟨(hSub hp).1,(hSub hp).2.1⟩
  have hRadius (q : QuotientPoint) (hq : q ∈ O) : 0 < q.2 := (hSub hq).2.2
  have hΓ := (QG.Geometry.gamma_pos c).ne'
  have ha₀ : a ≠ 0 := by linarith
  have hA₂ : A^2 = a*(a-2)/c.gamma := seedMasterReduced_Ar c ha
  have hs : ContDiffOn ℝ ∞ s O := by
    have h := ((contDiffOn_pi.mp hH 0).div contDiffOn_snd
      (fun q hq => (hRadius q hq).ne')).div_const A
    apply h.congr
    intro q _
    change X q / (A*q.2) = (X q/q.2)/A
    rw [div_div, mul_comm A q.2]
  have hψ : ContDiffOn ℝ ∞ ψ O :=
    (contDiffOn_pi.mp hH 1).div contDiffOn_snd (fun q hq => (hRadius q hq).ne')
  have hU : ContDiffOn ℝ ∞ U O := (contDiffOn_pi.mp hR 0).neg
  have hℓ : ContDiffOn ℝ ∞ ℓ O := contDiffOn_pi.mp hR 1
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hV := P.fields.smooth.2.1.mono hChart
  have hP₀ : ContDiffOn ℝ ∞ P₀ O :=
    (contDiffOn_const.mul (contDiffOn_snd.mul (hφu.mono hChart))).sub (hV.mul (hφr.mono hChart))
  have hw : ContDiffOn ℝ ∞ w O :=
    ((contDiffOn_const.mul ((hP₀.mul (contDiffOn_pi.mp hH 1)).sub (contDiffOn_pi.mp hn 1))).sub
      ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).mul hU)).add (hV.mul hℓ)
  have hXread (q : QuotientPoint) (hq : q ∈ O) : X q = A*(q.2*s q) := by
    rcases eq_or_lt_of_le ha with heq | hHigh
    · have hA₀ : A = 0 := by simp [A,polarA,← heq]
      simpa only [hA₀,zero_mul] using hDipole heq.symm q hq
    · have hAne : A ≠ 0 := (Real.sqrt_pos.mpr
        (div_pos (mul_pos (by linarith : 0 < a) (sub_pos.mpr hHigh))
          (QG.Geometry.gamma_pos c))).ne'
      change X q = A*(q.2*(X q / (A*q.2)))
      field_simp [hAne,(hRadius q hq).ne']
  have hZread (q : QuotientPoint) (hq : q ∈ O) : Z q = q.2*ψ q := by
    change Z q = q.2*(Z q/q.2)
    field_simp [(hRadius q hq).ne']
  have hHread : Set.EqOn H (seedMasterReducedH c a s ψ) O := by
    intro q hq
    funext i
    fin_cases i
    · exact hXread q hq
    · exact hZread q hq
  have hRread : Set.EqOn R₀ (seedMasterReducedR U ℓ) O := by
    intro q _
    funext i
    fin_cases i
    · change R₀ q 0 = -(-R₀ q 0)
      rw [neg_neg]
    · rfl
  have hComponents (p : QuotientPoint) (hp : p ∈ O) :=
    seedMasterBackEven_rows P (hChart hp) (hRadius p hp) a
      ((hH.contDiffAt (hO.mem_nhds hp)).of_le (by simp))
      ((hn.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
      ((hR.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)) (hRows p hp)
  have hNread : Set.EqOn n (seedMasterReducedMomentum P a s ψ U ℓ w) O := by
    intro p hp
    have hr := (hRadius p hp).ne'
    have hk := (P.fields.k_pos p (hChart hp)).ne'
    have hUr := (hComponents p hp).2.2.1
    rw [seedMasterReducedMomentum, ← hHread hp]
    funext i
    fin_cases i
    · change n p 0 = a/c.gamma*(Q p+p.2^2*ℓ p)+A*p.2*X p
      dsimp only [Q,seedMasterReducedQ]
      change radialSliceDeriv U p =
        c.gamma*P.fields.k p/(a*p.2^4)*(n p 0-A*p.2*X p)-P.fields.k p/p.2^2*ℓ p at hUr
      rw [hUr]
      field_simp [hΓ,ha₀,hk,hr]
      ring
    · change n p 1 = P₀ p*Z p-(2/c.gamma)*(w p+a*p.2^2*U p-P.fields.V p*ℓ p)
      dsimp only [w]
      field_simp [hΓ]
      ring
  refine ⟨hs,hψ,hU,hℓ,hw,hHread,hNread,hRread,?_⟩
  intro p hp
  let r := p.2
  let k := P.fields.k p
  let V := P.fields.V p
  let f := F p
  let m := k/r^2
  let ν := c.gamma*k/(a*r^4)
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ O := hO.mem_nhds hp
  have hRawNear := (P.open_u.prod P.open_s).mem_nhds (hChart hp)
  have hr := (hRadius p hp).ne'
  have hk := (P.fields.k_pos p (hChart hp)).ne'
  have hVd := P.fields.radialEinstein p (hChart hp) (hRadius p hp)
  have hsd := (hs.contDiffAt hNear).differentiableAt (by simp)
  have hψd := (hψ.contDiffAt hNear).differentiableAt (by simp)
  have hUd : ContDiffAt ℝ 2 U p := (hU.contDiffAt hNear).of_le (by simp)
  have hℓd := (hℓ.contDiffAt hNear).differentiableAt (by simp)
  have hZd := ((contDiffOn_pi.mp hH 1).contDiffAt hNear).differentiableAt (by simp)
  have hXd := ((contDiffOn_pi.mp hH 0).contDiffAt hNear).differentiableAt (by simp)
  have hnd := ((contDiffOn_pi.mp hn 1).contDiffAt hNear).differentiableAt (by simp)
  obtain ⟨_,_,hUr,hLr,hN₀,hN₁⟩ := hComponents p hp
  have hXr : radialSliceDeriv X p = A*(s p+r*radialSliceDeriv s p) := by
    rw [seedMasterReduced_radial_congr (hNear.mono hXread), seedMasterReduced_radial_const,
      seedMasterReduced_radial_radius hsd]
  have hZr : radialSliceDeriv Z p = ψ p+r*radialSliceDeriv ψ p := by
    rw [seedMasterReduced_radial_congr (hNear.mono hZread), seedMasterReduced_radial_radius hψd]
  have hZψ : Z p/r = ψ p := by
    rw [hZread p hp]
    exact mul_div_cancel_left₀ _ hr
  have hL : radialSliceDeriv ℓ p = c.gamma/2*r*f*radialSliceDeriv ψ p := by
    change radialSliceDeriv ℓ p = c.gamma/2*f*(radialSliceDeriv Z p-Z p/r) at hLr
    rw [hLr,hZr,hZψ]
    ring
  have hFr := seedUpper_sliceR ((hφr.contDiffAt hRawNear).differentiableAt (by simp))
  have hφur := seedUpper_sliceR ((hφu.contDiffAt hRawNear).differentiableAt (by simp))
  have hGr := (hasDerivAt_id' r).fun_mul hφur
  have hP₀r : HasDerivAt (fun t => P₀ (p.1,t)) (V*f/r) r := by
    apply ((hGr.const_mul 2).sub (hVd.fun_mul hFr)).congr_deriv
    change 2 * (1 * angularSliceDeriv P.fields.φ p +
      r * radialSliceDeriv (angularSliceDeriv P.fields.φ) p) -
      (k*f + V*radialSliceDeriv F p) = V*f/r
    rw [one_mul, P.scalarWave hχ hz (hChart hp) (hRadius p hp)]
    ring
  have hWr : radialSliceDeriv w p =
      k*ℓ p+c.gamma*m*n p 0/2-a*(2*r*U p+r^2*radialSliceDeriv U p) := by
    have hShift := ((((hasDerivAt_id' r).pow 2).const_mul a).fun_mul
      (seedUpper_sliceR (hUd.differentiableAt two_ne_zero)))
    have hd := (((hP₀r.fun_mul (seedUpper_sliceR hZd)).fun_sub
      (seedUpper_sliceR hnd)).const_mul (c.gamma/2)).fun_sub hShift
    have hwRaw := (hd.fun_add (hVd.fun_mul (seedUpper_sliceR hℓd))).deriv
    norm_num [Pi.pow_apply] at hwRaw
    change radialSliceDeriv w p =
      c.gamma/2*(V*f/r*Z p+P₀ p*radialSliceDeriv Z p-radialSliceDeriv (fun q => n q 1) p) -
        (a*(2*r)*U p+a*r^2*radialSliceDeriv U p)+(k*ℓ p+V*radialSliceDeriv ℓ p) at hwRaw
    rw [hwRaw,hN₁,hLr]
    dsimp only [P₀,seedMasterReducedP₀,f,F,V,m,k,r]
    ring
  have hQnum : DifferentiableAt ℝ (fun q : QuotientPoint => q.2^4*radialSliceDeriv U q) p :=
    (differentiableAt_snd.pow 4).mul (radialSliceDeriv_contDiffAt (m := 1) hUd).differentiableAt_one
  have hKd : DifferentiableAt ℝ P.fields.k p :=
    (P.fields.smooth.1.contDiffAt hRawNear).differentiableAt (by simp)
  have hQrd : HasDerivAt (fun t => Q (p.1,t)) (radialSliceDeriv Q p) r :=
    ((seedUpper_sliceR hQnum).fun_div (seedUpper_sliceR hKd) hk).differentiableAt.hasDerivAt
  have hNform : (fun q => n q 0) =ᶠ[𝓝 p] (fun q =>
      a/c.gamma*(Q q+q.2^2*ℓ q)+A*q.2*X q) := hNear.mono fun q hq => by
    have heq := congrFun (hNread hq) (0 : Fin 2)
    change n q 0 = a/c.gamma*(Q q+q.2^2*ℓ q)+A*q.2*seedMasterReducedH c a s ψ q 0 at heq
    rw [← hHread hq] at heq
    exact heq
  have hNder : radialSliceDeriv (fun q => n q 0) p =
      a/c.gamma*(radialSliceDeriv Q p+(2*r*ℓ p+r^2*radialSliceDeriv ℓ p)) +
        (A*X p+A*r*radialSliceDeriv X p) := by
    rw [seedMasterReduced_radial_congr hNform]
    have hd := ((hQrd.fun_add (((hasDerivAt_id' r).pow 2).fun_mul
      (seedUpper_sliceR hℓd))).const_mul (a/c.gamma)).fun_add
        (((hasDerivAt_id' r).const_mul A).fun_mul (seedUpper_sliceR hXd))
    have heq := hd.deriv
    norm_num [Pi.pow_apply] at heq
    exact heq
  have hAXr : a/c.gamma*((a-2)*r^2*radialSliceDeriv s p) =
      A*r*radialSliceDeriv X p-A*X p := by
    rw [hXr,hXread p hp]
    rw [show a/c.gamma*((a-2)*r^2*radialSliceDeriv s p) =
      (a*(a-2)/c.gamma)*r^2*radialSliceDeriv s p by ring, ← hA₂]
    ring
  have hQ' : a/c.gamma*(radialSliceDeriv Q p+(2*r*ℓ p+r^2*radialSliceDeriv ℓ p)) =
      a/c.gamma*((a-2)*r^2*radialSliceDeriv s p+c.gamma*r^2*f*radialSliceDeriv Z p) := by
    rw [mul_add (a/c.gamma) ((a-2)*r^2*radialSliceDeriv s p),hAXr]
    dsimp only [X,Z,f,F,r] at hN₀ ⊢
    linear_combination (norm := (field_simp [hΓ]; ring)) hN₀-hNder
  have hQeq := mul_left_cancel₀ (div_ne_zero ha₀ hΓ) hQ'
  rw [hZr,hL] at hQeq
  have hScale : a*r^2*ν = c.gamma*m := by
    dsimp only [ν,m,r,k]
    field_simp [hr,ha₀]
  have hUinsert : a*r^2*radialSliceDeriv U p =
      c.gamma*m*(n p 0-A*r*X p)-a*k*ℓ p := by
    change radialSliceDeriv U p = ν*(n p 0-A*r*X p)-m*ℓ p at hUr
    rw [hUr,mul_sub,← mul_assoc,hScale]
    dsimp only [m,r,k]
    field_simp [hr]
  have hXinsert : k*a*(a-2)*s p = c.gamma*m*(A*r*X p) := by
    rw [hXread p hp]
    have hAA := (eq_div_iff hΓ).mp hA₂
    dsimp only [m,r,k]
    linear_combination (norm := (field_simp [hr]; ring)) -P.fields.k p * s p * hAA
  refine ⟨⟨hL,?_,?_⟩,hWr⟩
  · change radialSliceDeriv Q p =
      r^2*radialSliceDeriv ℓ p-2*r*ℓ p+(a-2)*r^2*radialSliceDeriv s p+c.gamma*r^2*f*ψ p
    rw [hL]
    linear_combination hQeq
  · change 2*radialSliceDeriv w p = (2+a)*k*ℓ p+k*a*(a-2)*s p -
      a*radialSliceDeriv (fun q => q.2^4*U q) p/r^2
    rw [seedMasterReduced_radial_radiusFour (hUd.differentiableAt two_ne_zero)]
    linear_combination (norm := (dsimp only [r]; field_simp [hr]; ring)) 2*hWr-hUinsert-hXinsert

end QG.Scalar.Laboratory
