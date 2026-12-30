import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackEvenConstraints

/-! Reverse the even scalar and shape reduction on an open positive patch. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReducedP₀ seedMasterReduced_Ar
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints
open private seedMasterReduced_radial_mul seedMasterReduced_radial_radius
  seedMasterReduced_radial_radiusSq seedMasterReduced_radial_congr seedMasterReduced_radial_const
  seedMasterReduced_mixed_const seedMasterReduced_radius_wave
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterBackEven_mixed_congr {X Y : QuotientPoint → ℝ} {p : QuotientPoint}
    (heq : X =ᶠ[𝓝 p] Y) :
    radialSliceDeriv (angularSliceDeriv X) p = radialSliceDeriv (angularSliceDeriv Y) p := by
  apply seedMasterReduced_radial_congr
  refine heq.eventuallyEq_nhds.mono fun q hq => ?_
  have hLine : Tendsto (fun u : ℝ => (u,q.2)) (𝓝 q.1) (𝓝 q) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (hq.comp_tendsto hLine).deriv_eq

/-- A smooth reduced even solution on an open positive patch reconstructs the
literal physical waves, constraints and fields, including the degree-one case. -/
theorem seedMasterBackEven (P : SeedDiamondRawInputs e z τ b)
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
        seedMasterReducedWaves P a s ψ U ℓ w p) ∧
      (∀ p : QuotientPoint, H =ᶠ[𝓝 p] 0 → n =ᶠ[𝓝 p] 0 → R₀ =ᶠ[𝓝 p] 0 →
        s =ᶠ[𝓝 p] 0 ∧ ψ =ᶠ[𝓝 p] 0 ∧ U =ᶠ[𝓝 p] 0 ∧ ℓ =ᶠ[𝓝 p] 0 ∧ w =ᶠ[𝓝 p] 0) := by
  intro s ψ U ℓ w
  obtain ⟨hs,hψ,hU,hℓ,hw,hHread,hNread,hRread,hConstraints⟩ :=
    seedMasterBackEven_constraints P hχ hz ha hO hSub hH hn hR hRows hDipole
  refine ⟨hs,hψ,hU,hℓ,hw,hHread,hNread,hRread,?_,?_⟩
  · intro p hp
    let r := p.2
    let k := P.fields.k p
    let V := P.fields.V p
    let F := radialSliceDeriv P.fields.φ
    let f := F p
    let μ := radialSliceDeriv F p+f/r
    let m := k/r^2
    let ν := c.gamma*k/(a*r^4)
    let A := polarA c a
    let D := monopoleD P
    let X (q : QuotientPoint) := H q 0
    let Z (q : QuotientPoint) := H q 1
    let X₀ (q : QuotientPoint) := q.2*s q
    let Z₀ (q : QuotientPoint) := q.2*ψ q
    have hpPatch := hSub hp
    have hpChart : p ∈ P.U ×ˢ P.S := ⟨hpPatch.1,hpPatch.2.1⟩
    have hr : 0 < r := hpPatch.2.2
    have hr₀ : p.2 ≠ 0 := hr.ne'
    have hγ := (QG.Geometry.gamma_pos c).ne'
    have ha₀ : a ≠ 0 := by linarith
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ O := hO.mem_nhds hp
    have hChart := P.open_u.prod P.open_s
    have hVd : DifferentiableAt ℝ P.fields.V p :=
      (P.fields.smooth.2.1.contDiffAt (hChart.mem_nhds hpChart)).differentiableAt (by simp)
    have hD : DifferentiableAt ℝ D p := by
      change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p
      simp_rw [div_eq_mul_inv]
      exact hVd.mul (differentiableAt_snd.inv hr.ne')
    have hXNear : X =ᶠ[𝓝 p] (fun q => A*X₀ q) :=
      hNear.mono fun _ hq => congrFun (hHread hq) (0 : Fin 2)
    have hZNear : Z =ᶠ[𝓝 p] Z₀ :=
      hNear.mono fun _ hq => congrFun (hHread hq) (1 : Fin 2)
    have hRadX : radialSliceDeriv X =ᶠ[𝓝 p] (fun q => A*radialSliceDeriv X₀ q) :=
      hXNear.eventuallyEq_nhds.mono fun _ hq =>
        (seedMasterReduced_radial_congr hq).trans (seedMasterReduced_radial_const A)
    have hRadZ : radialSliceDeriv Z =ᶠ[𝓝 p] radialSliceDeriv Z₀ :=
      hZNear.eventuallyEq_nhds.mono fun _ hq => seedMasterReduced_radial_congr hq
    have hs₂ : ContDiffAt ℝ 2 s p := (hs.contDiffAt hNear).of_le (by simp)
    have hψ₂ : ContDiffAt ℝ 2 ψ p := (hψ.contDiffAt hNear).of_le (by simp)
    have hUd : DifferentiableAt ℝ U p := (hU.contDiffAt hNear).differentiableAt (by simp)
    have hwd : DifferentiableAt ℝ w p := (hw.contDiffAt hNear).differentiableAt (by simp)
    have hPrincipal {g : QuotientPoint → ℝ} (hg : ContDiffAt ℝ 2 g p) :
        radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv g q) p/r =
          radialSliceDeriv (fun q => D q*radialSliceDeriv (fun t => t.2*g t) q) p -
            radialSliceDeriv D p*g p := by
      have hPositive : ∀ᶠ q : QuotientPoint in 𝓝 p, 0 < q.2 :=
        continuous_snd.continuousAt (isOpen_Ioi.mem_nhds hr)
      have heq : (fun q => q.2*P.fields.V q*radialSliceDeriv g q) =ᶠ[𝓝 p]
          fun q => q.2^2*D q*radialSliceDeriv g q := hPositive.mono fun q hq => by
        dsimp only [D,monopoleD]
        field_simp [hq.ne']
      rw [seedMasterReduced_radial_congr heq]
      exact seedMasterReduced_radius_wave hD hg hr.ne'
    obtain ⟨hXRow,hZRow,hUr,_,_,_⟩ := seedMasterBackEven_rows P hpChart hr a
      ((hH.contDiffAt hNear).of_le (by simp)) ((hn.contDiffAt hNear).differentiableAt (by simp))
      ((hR.contDiffAt hNear).differentiableAt (by simp)) (hRows p hp)
    obtain ⟨hConstraint,hWr⟩ := hConstraints p hp
    change 2*radialSliceDeriv (angularSliceDeriv X) p =
      radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p +
        ((a-2)*m-radialSliceDeriv D p/r)*X p + (-ν*A*r)*n p 0 +
          2*(A*(-U p)+(m*(A*r))*ℓ p) at hXRow
    change 2*radialSliceDeriv (angularSliceDeriv Z) p =
      radialSliceDeriv (fun q => D q*radialSliceDeriv Z q) p +
        (c.gamma*k*A*f/r*X p+
          (-radialSliceDeriv D p/r-a*m+c.gamma*seedMasterReducedP₀ P p*μ/2)*Z p) +
        (-c.gamma*m*f/2*n p 0+ -c.gamma*μ/2*n p 1) +
        2*((a*r*f+a*r^2*radialSliceDeriv F p/2)*(-U p) +
          (radialSliceDeriv (monopoleG P) p+m*(a*r^2*f/2))*ℓ p) at hZRow
    change radialSliceDeriv U p = ν*(n p 0-A*r*X p)-m*ℓ p at hUr
    change radialSliceDeriv w p =
      k*ℓ p+c.gamma*m*n p 0/2-a*(2*r*U p+r^2*radialSliceDeriv U p) at hWr
    refine ⟨hConstraint,?_,?_⟩
    · intro hHigh
      have hAne : A ≠ 0 := (Real.sqrt_pos.mpr
        (div_pos (mul_pos (by linarith : 0 < a) (sub_pos.mpr hHigh))
          (QG.Geometry.gamma_pos c))).ne'
      have hνA : ν*A^2*r^2 = (a-2)*m := by
        rw [seedMasterReduced_Ar c ha]
        dsimp only [ν,m,k,r]
        field_simp [ha₀,hr₀,hγ]
      have hFieldX : 2*radialSliceDeriv (angularSliceDeriv X) p =
          radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p -
            radialSliceDeriv D p*X p/r + A*(k*ℓ p-(2*r*U p+r^2*radialSliceDeriv U p))/r := by
        rw [hXRow,hUr]
        linear_combination (norm := (dsimp only [m,ν,k,r]; field_simp [ha₀,hr₀]; ring))
          -X p*hνA
      have hScaleX : radialSliceDeriv (fun q => D q*radialSliceDeriv X q) p =
          A*radialSliceDeriv (fun q => D q*radialSliceDeriv X₀ q) p := by
        have heq : (fun q => D q*radialSliceDeriv X q) =ᶠ[𝓝 p]
            fun q => A*(D q*radialSliceDeriv X₀ q) := hRadX.mono fun q hq => by
          change D q*radialSliceDeriv X q = A*(D q*radialSliceDeriv X₀ q)
          rw [hq]
          ring
        rw [seedMasterReduced_radial_congr heq,seedMasterReduced_radial_const]
      rw [seedMasterBackEven_mixed_congr hXNear,seedMasterReduced_mixed_const,hScaleX,
        hXNear.eq_of_nhds] at hFieldX
      have hShift := seedMasterReduced_radial_radiusSq hUd
      change 2*r*radialSliceDeriv (angularSliceDeriv X₀) p =
        radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv s q) p +
          k*ℓ p-radialSliceDeriv (fun q => q.2^2*U q) p
      rw [hShift]
      apply mul_left_cancel₀ hAne
      linear_combination (norm := (dsimp only [X₀,r]; field_simp [hr₀]; ring))
        r*hFieldX-A*r*hPrincipal hs₂
    · obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hChart P.fields.smooth.2.2
      have hFd : DifferentiableAt ℝ F p := (hφr.contDiffAt (hChart.mem_nhds hpChart)).differentiableAt
        (by simp)
      have hφud := (hφu.contDiffAt (hChart.mem_nhds hpChart)).differentiableAt (by simp)
      have hWf : radialSliceDeriv (fun q => q.2*w q*F q) p/r =
          μ*w p+f*radialSliceDeriv w p := by
        have hRw : DifferentiableAt ℝ (fun q : QuotientPoint => q.2*w q) p :=
          differentiableAt_snd.mul hwd
        rw [seedMasterReduced_radial_mul hRw hFd,seedMasterReduced_radial_radius hwd]
        dsimp only [μ,r,f]
        field_simp [hr₀]
        ring
      have hGr : 2*radialSliceDeriv (monopoleG P) p = k*f+V*μ := by
        change 2*radialSliceDeriv (fun q => q.2*angularSliceDeriv P.fields.φ q) p = _
        rw [seedMasterReduced_radial_radius hφud]
        exact P.scalarWave hχ hz hpChart hr
      have hZψ : Z p/r = ψ p := by
        rw [hZNear.eq_of_nhds]
        exact mul_div_cancel_left₀ _ hr.ne'
      have hW₀ : w p = c.gamma/2*(seedMasterReducedP₀ P p*Z p-n p 1)-a*r^2*U p+V*ℓ p := rfl
      have hFieldZ : 2*radialSliceDeriv (angularSliceDeriv Z) p =
          radialSliceDeriv (fun q => D q*radialSliceDeriv Z q) p -
            radialSliceDeriv D p*ψ p-a*m*Z p+μ*w p+f*radialSliceDeriv w p+a*r*U p*f := by
        rw [hZRow,hW₀,hWr,hUr,← hZψ]
        dsimp only [ν,m,μ,r,k,f,F,V] at hGr ⊢
        linear_combination (norm := (field_simp [ha₀,hr₀]; ring)) ℓ p*hGr
      have hZPrincipal := hPrincipal hψ₂
      rw [seedMasterReduced_radial_congr
        (hRadZ.symm.mono fun q hq => congrArg (D q * ·) hq)] at hZPrincipal
      change 2*r*radialSliceDeriv (angularSliceDeriv Z₀) p =
        radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv ψ q) p-a*k*ψ p+
          radialSliceDeriv (fun q => q.2*w q*F q) p+a*r^2*U p*f
      rw [← seedMasterBackEven_mixed_congr hZNear]
      rw [hZNear.eq_of_nhds] at hFieldZ
      linear_combination (norm := (dsimp only [Z₀,m,r,k,f]; field_simp [hr₀]; ring))
        r*hFieldZ-r*hZPrincipal-r*hWf
  · intro p hH₀ hn₀ hR₀
    have hAll : ∀ᶠ q in 𝓝 p, s q = 0 ∧ ψ q = 0 ∧ U q = 0 ∧ ℓ q = 0 ∧ w q = 0 := by
      filter_upwards [hH₀,hn₀,hR₀] with q hqH hqn hqR
      simp [s,ψ,U,ℓ,w,show H q = 0 from hqH,show n q = 0 from hqn,show R₀ q = 0 from hqR]
    exact ⟨hAll.mono fun _ h => h.1,hAll.mono fun _ h => h.2.1,hAll.mono fun _ h => h.2.2.1,
      hAll.mono fun _ h => h.2.2.2.1,hAll.mono fun _ h => h.2.2.2.2⟩

end QG.Scalar.Laboratory
