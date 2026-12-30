import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

/-! The local even shape and scalar equations after radial constraint insertion. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarX seedHighPolarY seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarD₁ from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarK seedHighPolarN seedHighPolarE seedHighPolarF₀
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMasterReduced_radial_mul seedMasterReduced_radial_radius
  seedMasterReduced_radial_radiusSq seedMasterReduced_angular_smooth seedMasterReduced_radial_congr
  seedMasterReduced_radial_const seedMasterReduced_mixed_const seedMasterReduced_radius_wave
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
open private seedMasterReducedP₀ seedMasterReduced_vector_deriv seedMasterReduced_Ar
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The projected wave equations on a positive cut. The shear equation enters
when the trace-free Hessian of the harmonic survives. -/
def seedMasterReducedWaves (P : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (s ψ U ℓ w : QuotientPoint → ℝ) (p : QuotientPoint) : Prop :=
  let f := radialSliceDeriv P.fields.φ
  (2 < a →
    2*p.2*radialSliceDeriv (angularSliceDeriv (fun q => q.2*s q)) p =
      radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv s q) p +
        P.fields.k p*ℓ p - radialSliceDeriv (fun q => q.2^2*U q) p) ∧
  2*p.2*radialSliceDeriv (angularSliceDeriv (fun q => q.2*ψ q)) p =
    radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv ψ q) p -
      a*P.fields.k p*ψ p + radialSliceDeriv (fun q => q.2*w q*f q) p +
        a*p.2^2*U p*f p

private theorem seedMasterReduced_pair_radial {g h : QuotientPoint → ℝ} {p : QuotientPoint}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    radialSliceDeriv (fun q => ![g q,h q]) p = ![radialSliceDeriv g p,radialSliceDeriv h p] :=
  (seedMasterReduced_vector_deriv (seedUpper_sliceR hg) (seedUpper_sliceR hh)).deriv

private theorem seedMasterReduced_pair_mixed {g h : QuotientPoint → ℝ} {p : QuotientPoint}
    (hg : ContDiffAt ℝ 2 g p) (hh : ContDiffAt ℝ 2 h p) :
    radialSliceDeriv (angularSliceDeriv (fun q => ![g q,h q])) p =
      ![radialSliceDeriv (angularSliceDeriv g) p, radialSliceDeriv (angularSliceDeriv h) p] := by
  have hNear : angularSliceDeriv (fun q => ![g q,h q]) =ᶠ[𝓝 p]
      fun q => ![angularSliceDeriv g q,angularSliceDeriv h q] := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with q hgq hhq
    exact (seedMasterReduced_vector_deriv (seedUpper_sliceU (hgq.differentiableAt two_ne_zero))
      (seedUpper_sliceU (hhq.differentiableAt two_ne_zero))).deriv
  rw [seedMasterReduced_radial_congr hNear]
  exact seedMasterReduced_pair_radial (seedMasterReduced_angular_smooth hg).differentiableAt_one
    (seedMasterReduced_angular_smooth hh).differentiableAt_one

private theorem seedMasterReduced_pair_principal {D g h : QuotientPoint → ℝ}
    {p : QuotientPoint} (hD : DifferentiableAt ℝ D p)
    (hg : ContDiffAt ℝ 2 g p) (hh : ContDiffAt ℝ 2 h p) :
    radialSliceDeriv (fun q => D q • radialSliceDeriv (fun t => ![g t,h t]) q) p =
      ![radialSliceDeriv (fun q => D q*radialSliceDeriv g q) p,
        radialSliceDeriv (fun q => D q*radialSliceDeriv h q) p] := by
  have hNear : (fun q => D q • radialSliceDeriv (fun t => ![g t,h t]) q) =ᶠ[𝓝 p]
      fun q => ![D q*radialSliceDeriv g q,D q*radialSliceDeriv h q] := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with q hgq hhq
    rw [seedMasterReduced_pair_radial (hgq.differentiableAt two_ne_zero)
      (hhq.differentiableAt two_ne_zero)]
    funext i
    fin_cases i <;> rfl
  rw [seedMasterReduced_radial_congr hNear]
  exact seedMasterReduced_pair_radial
    (hD.mul (radialSliceDeriv_contDiffAt (m := 1) hg).differentiableAt_one)
    (hD.mul (radialSliceDeriv_contDiffAt (m := 1) hh).differentiableAt_one)

/-- The evolution, radial constraint and momentum equations of `sp:III:char-reducedfirst`
and `sp:III:char-momder` at one point, in the original coefficients. -/
def seedMasterReducedAt (P : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (H n R₀ : QuotientPoint → Duo) (p : QuotientPoint) : Prop :=
  let D := monopoleD P
  let B := seedHighPolarB P a p
  let B₁ := seedHighPolarB₁ P a p
  let J := seedHighPolarJ P p
  let K := seedHighPolarK P a p
  let N := seedHighPolarN P a p
  let D₁ := seedHighPolarD₁ P p
  let E := seedHighPolarE P a p
  let F₀ := seedHighPolarF₀ P a p
  (2 : ℝ) • radialSliceDeriv (angularSliceDeriv H) p =
    radialSliceDeriv (fun q => D q • radialSliceDeriv H q) p +
      K *ᵥ H p + N *ᵥ n p + (2 : ℝ) • (B₁ *ᵥ R₀ p) ∧
  radialSliceDeriv R₀ p = J *ᵥ R₀ p + D₁ *ᵥ radialSliceDeriv H p + E *ᵥ H p + F₀ *ᵥ n p ∧
  radialSliceDeriv n p + Jᵀ *ᵥ n p = (2 : ℝ) • (Bᵀ *ᵥ radialSliceDeriv H p)

/-- The reduced first-order and momentum equations at a positive radius
of the original signed seed. At degree one the first field vanishes. -/
theorem SeedDiamondRawInputs.seedMaster_reduced
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) {a : ℝ} (ha : 2 ≤ a)
    {s ψ U ℓ w : QuotientPoint → ℝ}
    (hs : ContDiffAt ℝ 2 s p) (hψ : ContDiffAt ℝ 2 ψ p) (hU : ContDiffAt ℝ 2 U p)
    (hℓ : ContDiffAt ℝ 2 ℓ p) (hw : ContDiffAt ℝ 2 w p)
    (hWaves : seedMasterReducedWaves P a s ψ U ℓ w p)
    (hConstraints : seedMasterReducedConstraints P a s ψ U ℓ w p) :
    let H := seedMasterReducedH c a s ψ
    let R₀ := seedMasterReducedR U ℓ
    let n := seedMasterReducedMomentum P a s ψ U ℓ w
    seedMasterReducedAt P a H n R₀ p := by
  intro H R₀ n
  unfold seedMasterReducedAt
  intro D B B₁ J K N D₁ E F₀
  let r := p.2
  let A := polarA c a
  let k := P.fields.k p
  let V := P.fields.V p
  let F := radialSliceDeriv P.fields.φ
  let f := F p
  let μ := radialSliceDeriv F p + f/r
  let m := k/r^2
  let ν := c.gamma*k/(a*r^4)
  let P₀ := seedMasterReducedP₀ P p
  let X (q : QuotientPoint) := A*(q.2*s q)
  let Z (q : QuotientPoint) := q.2*ψ q
  let X₀ (q : QuotientPoint) := q.2*s q
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < r := hp.2.2
  have hr₀ : p.2 ≠ 0 := hr.ne'
  have ha₀ : a ≠ 0 := by linarith
  have hγ := QG.Geometry.gamma_pos c
  have hA₂ : A^2 = a*(a-2)/c.gamma := seedMasterReduced_Ar c ha
  have hOpen := (P.open_u.prod P.open_s).mem_nhds hp'
  have hVd : DifferentiableAt ℝ P.fields.V p :=
    (P.fields.smooth.2.1.contDiffAt hOpen).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ D p := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p
    simp_rw [div_eq_mul_inv]
    exact hVd.mul (differentiableAt_snd.inv hr.ne')
  have hX : ContDiffAt ℝ 2 X p := contDiffAt_const.mul (contDiffAt_snd.mul hs)
  have hZ : ContDiffAt ℝ 2 Z p := contDiffAt_snd.mul hψ
  have hH : H = fun q => ![X q,Z q] := rfl
  obtain ⟨hUr,hLr,hWr,hW₀,hn⟩ := P.seedMaster_reducedConstraints hχ hz hp ha hs hψ hU hℓ hw hConstraints
  change radialSliceDeriv U p = ν*(n p 0-A*r*X p)-m*ℓ p at hUr
  change radialSliceDeriv ℓ p = c.gamma/2*f*(radialSliceDeriv Z p-Z p/r) at hLr
  change radialSliceDeriv w p = k*ℓ p+c.gamma*m*n p 0/2-
    a*(2*r*U p+r^2*radialSliceDeriv U p) at hWr
  change w p = c.gamma/2*(P₀*Z p-n p 1)-a*r^2*U p+V*ℓ p at hW₀
  refine ⟨?_,?_,eq_sub_iff_add_eq.mp hn.deriv⟩
  · obtain ⟨hShape,hScalar⟩ := hWaves
    have hPrincipal {g : QuotientPoint → ℝ} (hg : ContDiffAt ℝ 2 g p) :
        radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv g q) p/r =
          radialSliceDeriv (fun q => D q*radialSliceDeriv (fun t => t.2*g t) q) p -
            radialSliceDeriv D p*g p := by
      have hPositive : ∀ᶠ q : QuotientPoint in 𝓝 p, 0 < q.2 :=
        continuous_snd.continuousAt (isOpen_Ioi.mem_nhds hr)
      have hNear : (fun q => q.2*P.fields.V q*radialSliceDeriv g q) =ᶠ[𝓝 p]
          fun q => q.2^2*D q*radialSliceDeriv g q := by
        filter_upwards [hPositive] with q hq
        dsimp only [D,monopoleD]
        field_simp [hq.ne']
      rw [seedMasterReduced_radial_congr hNear]
      exact seedMasterReduced_radius_wave hD hg hr.ne'
    have hShift := seedMasterReduced_radial_radiusSq (hU.differentiableAt two_ne_zero)
    have hScaleX : radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p =
        A*radialSliceDeriv (fun q => D q*radialSliceDeriv X₀ q) p := by
      have hEqual : (fun q => D q*radialSliceDeriv X q) =
          fun q => A*(D q*radialSliceDeriv X₀ q) := by
        funext q
        dsimp only [X,X₀]
        rw [seedMasterReduced_radial_const]
        ring
      rw [hEqual,seedMasterReduced_radial_const]
    have hFieldX : 2*radialSliceDeriv (angularSliceDeriv X) p =
        radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p -
          radialSliceDeriv D p*X p/r + A*(k*ℓ p-(2*r*U p+r^2*radialSliceDeriv U p))/r := by
      rw [hScaleX,show radialSliceDeriv (angularSliceDeriv X) p =
        A*radialSliceDeriv (angularSliceDeriv X₀) p from seedMasterReduced_mixed_const A]
      rcases eq_or_lt_of_le ha with hDipole | hHigh
      · have hA₀ : A = 0 := by simp [A,polarA,← hDipole]
        simp [X,hA₀]
      · have hS := hShape hHigh
        rw [hShift] at hS
        dsimp only [X,k,r,X₀]
        linear_combination (norm := (dsimp only [r,X₀]; field_simp [hr₀]; ring))
          A/p.2*hS+A*hPrincipal hs
    obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
    have hFd : DifferentiableAt ℝ F p := (hφr.contDiffAt hOpen).differentiableAt (by simp)
    have hφud := (hφu.contDiffAt hOpen).differentiableAt (by simp)
    have hWf : radialSliceDeriv (fun q => q.2*w q*F q) p/r =
        μ*w p + f*radialSliceDeriv w p := by
      have hRw : DifferentiableAt ℝ (fun q : QuotientPoint => q.2*w q) p :=
        differentiableAt_snd.mul (hw.differentiableAt two_ne_zero)
      rw [seedMasterReduced_radial_mul hRw hFd,
        seedMasterReduced_radial_radius (hw.differentiableAt two_ne_zero)]
      dsimp only [μ,r,f]
      field_simp [hr₀]
      ring
    have hZψ : Z p/r = ψ p := by
      dsimp only [Z,r]
      field_simp [hr₀]
    have hFieldZ : 2*radialSliceDeriv (angularSliceDeriv Z) p =
        radialSliceDeriv (fun q => D q*radialSliceDeriv Z q) p -
          radialSliceDeriv D p*ψ p - a*m*Z p + μ*w p + f*radialSliceDeriv w p + a*r*U p*f := by
      dsimp only [r,m,Z,k,f] at hWf ⊢
      linear_combination (norm := (dsimp only [r,F]; field_simp [hr₀]; ring))
        hScalar/p.2+hPrincipal hψ+hWf
    have hGr : 2*radialSliceDeriv (monopoleG P) p = k*f+V*μ := by
      change 2*radialSliceDeriv (fun q => q.2*angularSliceDeriv P.fields.φ q) p = _
      rw [seedMasterReduced_radial_radius hφud]
      exact P.scalarWave hχ hz hp' hr
    have hXRow : 2*radialSliceDeriv (angularSliceDeriv X) p =
        radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p +
          ((a-2)*m-radialSliceDeriv D p/r)*X p + (-ν*A*r)*n p 0 +
            2*(A*(-U p)+(m*(A*r))*ℓ p) := by
      rw [hFieldX,hUr]
      have hνA : ν*A^2*r^2 = (a-2)*m := by
        rw [hA₂]
        dsimp only [ν,m]
        field_simp [ha₀,hr.ne',hγ.ne']
      linear_combination (norm := (dsimp only [m]; field_simp [hr.ne']; ring)) X p*hνA
    have hZRow : 2*radialSliceDeriv (angularSliceDeriv Z) p =
        radialSliceDeriv (fun q => D q*radialSliceDeriv Z q) p +
          (c.gamma*k*A*f/r*X p+(-radialSliceDeriv D p/r-a*m+c.gamma*P₀*μ/2)*Z p) +
          (-c.gamma*m*f/2*n p 0+ -c.gamma*μ/2*n p 1) +
          2*((a*r*f+a*r^2*radialSliceDeriv F p/2)*(-U p) +
            (radialSliceDeriv (monopoleG P) p+m*(a*r^2*f/2))*ℓ p) := by
      rw [hFieldZ,hWr,hW₀,hUr,← hZψ]
      dsimp only [ν,m,μ]
      dsimp only [μ] at hGr
      linear_combination (norm := (field_simp [ha₀,hr.ne']; ring)) -ℓ p*hGr
    rw [hH,seedMasterReduced_pair_principal hD hX hZ,seedMasterReduced_pair_mixed hX hZ]
    change _ = _ + K *ᵥ ![X p,Z p] + N *ᵥ n p + (2 : ℝ) • (B₁ *ᵥ ![-U p,ℓ p])
    dsimp only [K,N,B₁]
    rw [seedHighPolarB₁_eq P a hp']
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_two,
      seedHighPolarK,seedHighPolarN,seedHighPolarX,seedHighPolarY]
    fin_cases i
    · change 2*radialSliceDeriv (angularSliceDeriv X) p =
        radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p +
          (((a-2)*m-radialSliceDeriv D p/r)*X p+0*Z p) +
          ((-ν*A*r)*n p 0+0*n p 1) + 2*(A*(-U p)+(m*(A*r))*ℓ p)
      simpa only [zero_mul,add_zero] using hXRow
    · exact hZRow
  · have hNegd : DifferentiableAt ℝ (fun q => -U q) p := (hU.differentiableAt two_ne_zero).neg
    rw [show R₀ = (fun q => ![-U q,ℓ q]) from rfl,
      seedMasterReduced_pair_radial hNegd
        (hℓ.differentiableAt two_ne_zero), hH,
      seedMasterReduced_pair_radial (hX.differentiableAt two_ne_zero) (hZ.differentiableAt two_ne_zero)]
    have hNeg : radialSliceDeriv (fun q => -U q) p = -radialSliceDeriv U p :=
      (seedUpper_sliceR (hU.differentiableAt two_ne_zero)).neg.deriv
    rw [hNeg,hUr,hLr]
    funext i
    fin_cases i <;>
      simp [J,D₁,E,F₀,seedHighPolarJ,seedHighPolarD₁,seedHighPolarE,seedHighPolarF₀,
        dotProduct,Fin.sum_univ_two,m,r,f,ν,A] <;> ring

end QG.Scalar.Laboratory
