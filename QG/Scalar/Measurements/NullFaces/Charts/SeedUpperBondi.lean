import QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

/-! Incoming Bondi coefficients and scalar pullback on a signed raw areal tube. -/

noncomputable section
open Filter Set MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Geometry.Gauge
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open NativePilotAdmission
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private radialADMBilinear linear_variation_pos primitive_deriv
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1300000

def seedUpper_speed (ψ α β : (ℝ × ℝ) → ℝ) (a : ℝ × ℝ) : ℝ :=
  α a / ψ a^2 + β a

def seedUpper_transverse (v : (ℝ × ℝ) → ℝ) (q : (ℝ × ℝ) → ℝ × ℝ)
    (a : ℝ × ℝ) : ℝ :=
  angularSliceDeriv (Prod.snd ∘ q) a + v (q a) * angularSliceDeriv (Prod.fst ∘ q) a

def seedUpper_k (ψ α β : (ℝ × ℝ) → ℝ) (q : (ℝ × ℝ) → ℝ × ℝ)
    (a : ℝ × ℝ) : ℝ :=
  α (q a) * ψ (q a)^2 * radialSliceDeriv (Prod.fst ∘ q) a *
    seedUpper_transverse (seedUpper_speed ψ α β) q a

def seedUpper_negTimeTime (ψ α β : (ℝ × ℝ) → ℝ) (q : (ℝ × ℝ) → ℝ × ℝ)
    (a : ℝ × ℝ) : ℝ :=
  α (q a)^2 * (angularSliceDeriv (Prod.fst ∘ q) a)^2 -
    ψ (q a)^4 * (angularSliceDeriv (Prod.snd ∘ q) a +
      β (q a)*angularSliceDeriv (Prod.fst ∘ q) a)^2

def seedUpper_V (ψ α β : (ℝ × ℝ) → ℝ) (q : (ℝ × ℝ) → ℝ × ℝ)
    (a : ℝ × ℝ) : ℝ := a.2 * (seedUpper_negTimeTime ψ α β q a / seedUpper_k ψ α β q a)

private theorem seedUpper_partialApply {f : (ℝ × ℝ) → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (v : ℝ × ℝ) :
    fderiv ℝ f p v = angularSliceDeriv f p*v.1 + radialSliceDeriv f p*v.2 := by
  conv_lhs => rw [show v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) by simp]
  rw [map_add,map_smul,map_smul,← angularSliceDeriv_eq hf,← radialSliceDeriv_eq hf]
  simp only [smul_eq_mul,mul_comm]

/-- Exact metric pullback before using the angular Einstein equation. -/
theorem seedUpper_metricPullback {g : Metric4} {q : (ℝ × ℝ) → ℝ × ℝ}
    {ψ α β : (ℝ × ℝ) → ℝ} {a : ℝ × ℝ} (hq : DifferentiableAt ℝ q a)
    (hψ : ψ (q a) ≠ 0) (hAreal : ψ (q a)^2 * (q a).2 = a.2)
    (hRay : radialSliceDeriv (Prod.snd ∘ q) a =
      -seedUpper_speed ψ α β (q a) * radialSliceDeriv (Prod.fst ∘ q) a)
    {n : Space3} (hn : ‖n‖ = 1)
    (hg : g (radialMap q a n) = pilotRadialADM (ψ (q a)) (α (q a)) (β (q a)) n)
    (v w : ℝ × ℝ) (Y Z : Space3) :
    let P := polarFrame q a n
    metricPair (g (radialMap q a n)) (P v Y) (P w Z) =
      -seedUpper_negTimeTime ψ α β q a*v.1*w.1 -
        seedUpper_k ψ α β q a*(v.1*w.2+v.2*w.1) +
      a.2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ) := by
  dsimp only
  let t := Prod.fst ∘ q
  let ρ := Prod.snd ∘ q
  let dt (b : ℝ × ℝ) := fderiv ℝ t a b
  let dr (b : ℝ × ℝ) := fderiv ℝ ρ a b
  have hFrame (b : ℝ × ℝ) (W : Space3) : polarFrame q a n b W =
      (dt b,dr b • n + (q a).2 • (W - ⟪n, W⟫_ℝ • n)) := by
    have hD : HasFDerivAt (fun s => radialMap q s n) _ a :=
      hq.fst.hasFDerivAt.prodMk (hq.snd.hasFDerivAt.smul_const n)
    rw [polarFrame,hD.fderiv]
    change (dt b,dr b • n) + (0,(q a).2 • (W - ⟪n, W⟫_ℝ • n)) = _
    simp only [Prod.mk_add_mk,add_zero]
  rw [hg,hFrame,hFrame,radialADMBilinear _ _ _ _ hn (dt v,dr v) (dt w,dr w) Y Z]
  have hAng : ψ (q a)^4 * (q a).2^2 = a.2^2 := by rw [← hAreal]; ring
  change -(α (q a))^2 * dt v * dt w + ψ (q a)^4 *
      ((dr v+β (q a)*dt v)*(dr w+β (q a)*dt w) +
        (q a).2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ *⟪n, Z⟫_ℝ)) = _
  rw [mul_add, ← mul_assoc (ψ (q a)^4) ((q a).2^2), hAng]
  dsimp only [dt,dr]
  rw [seedUpper_partialApply (show DifferentiableAt ℝ t a from hq.fst),
    seedUpper_partialApply (show DifferentiableAt ℝ t a from hq.fst),
    seedUpper_partialApply (show DifferentiableAt ℝ ρ a from hq.snd),
    seedUpper_partialApply (show DifferentiableAt ℝ ρ a from hq.snd)]
  dsimp only [t,ρ,seedUpper_negTimeTime,seedUpper_k,seedUpper_transverse]
  rw [hRay,seedUpper_speed]
  field_simp [hψ]
  ring

open private base pole_coords stereoChart stereoChart_smooth stereoChart_pullback stereo_norm stereo
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open QG.Scalar.Geometry

/-- The stereographic angular Einstein calculation extends to the incoming
sign by using `-K` as the mixed coefficient in the same coordinate metric. -/
theorem seedUpper_angularEinstein {c : Constants} {g : Metric4} {f : Function4}
    {q : (ℝ × ℝ) → ℝ × ℝ} {K E : (ℝ × ℝ) → ℝ} {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hq : ContDiffOn ℝ 3 q P) (hK : ContDiffOn ℝ 1 K P) (hE : ContDiffOn ℝ 1 E P)
    {a : ℝ × ℝ} (ha : a ∈ P) (hr : a.2 ≠ 0) (hk : K a ≠ 0)
    {O : Set Four} (hO : IsOpen O) (hg : ContDiffOn ℝ 2 g O)
    (hgSymm : ∀ p ∈ O, (g p)ᵀ = g p)
    (hf : ∀ p ∈ O, DifferentiableAt ℝ f p)
    (hField : ∀ p ∈ O, fieldEq c g f p = 0)
    (hImage : ∀ n : Space3, ‖n‖ = 1 → radialMap q a n ∈ O)
    (hPolar : ∀ b ∈ P, ∀ n : Space3, ‖n‖ = 1 → ∀ v w Y Z,
      let X := polarFrame q b n
      metricPair (g (radialMap q b n)) (X v Y) (X w Z) =
        -E b*v.1*w.1 - K b*(v.1*w.2+v.2*w.1) +
          b.2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)) :
    HasDerivAt (fun r => r * (E (a.1,r) / K (a.1,r))) (K a) a.2 := by
  let p := facePastArealPole a.1 a.2
  let χ := stereoChart q
  have hb : base p = a := (pole_coords a.1 a.2).1
  have hBase : ContinuousAt base p := ((coordinate 0).prod (coordinate 1)).continuous.continuousAt
  have hBt : Tendsto base (𝓝 p) (𝓝 a) := hb ▸ hBase
  have hχ : ContDiffAt ℝ 3 χ p := stereoChart_smooth (hb.symm ▸ hq.contDiffAt (hP.mem_nhds ha))
  have hpO : χ p ∈ O := by
    change radialMap q (base p) (stereo p) ∈ O
    rw [hb]
    exact hImage _ (stereo_norm p)
  have hPull : pullMetric χ g =ᶠ[𝓝 p] facePastArealMetric (-K) E := by
    filter_upwards [hBt.eventually (hP.mem_nhds ha)] with w hw
    apply stereoChart_pullback ((hq.contDiffAt (hP.mem_nhds hw)).differentiableAt (by decide))
    intro v x Y Z
    simpa only [stereoChart,Pi.neg_apply,neg_mul,sub_eq_add_neg] using
      hPolar (base w) hw (stereo w) (stereo_norm w) v x Y Z
  have hD := facePast_angularEinstein_of_pullback hO hr
    ((hK.neg.contDiffAt (hP.mem_nhds ha)) : ContDiffAt ℝ 1 (-K) (a.1,a.2))
    ((hE.contDiffAt (hP.mem_nhds ha)) : ContDiffAt ℝ 1 E (a.1,a.2))
    (show (-K) (a.1,a.2) ≠ 0 from neg_ne_zero.mpr hk) hχ hpO hg hgSymm (hf _ hpO) hPull (hField _ hpO)
  have hN := hD.neg
  have hEq : (fun r => -(r * (E (a.1,r) / (-K) (a.1,r)))) =
      (fun r => r * (E (a.1,r) / K (a.1,r))) := by
    funext r
    simp [div_neg,mul_neg]
  simp only [neg_neg] at hN
  change HasDerivAt (fun r => -(r * (E (a.1,r) / (-K) (a.1,r)))) (K a) a.2 at hN
  rwa [hEq] at hN

private theorem seedUpper_sliceSmooth {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f P) :
    ContDiffOn ℝ ∞ (angularSliceDeriv f) P ∧ ContDiffOn ℝ ∞ (radialSliceDeriv f) P := by
  have hD := hf.fderiv_of_isOpen hP (m := ∞) (by simp)
  have hd (x : ℝ × ℝ) (hx : x ∈ P) := (hf.contDiffAt (hP.mem_nhds hx)).differentiableAt (by simp)
  exact ⟨(hD.clm_apply contDiffOn_const).congr (fun x hx => angularSliceDeriv_eq (hd x hx)),
    (hD.clm_apply contDiffOn_const).congr (fun x hx => radialSliceDeriv_eq (hd x hx))⟩

private theorem seedUpper_sliceU {f : (ℝ × ℝ) → ℝ} {a : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f a) : HasDerivAt (fun u => f (u,a.2)) (angularSliceDeriv f a) a.1 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt a.1 ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))
  exact h.congr_deriv (angularSliceDeriv_eq hf).symm

private theorem seedUpper_sliceR {f : (ℝ × ℝ) → ℝ} {a : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f a) : HasDerivAt (fun r => f (a.1,r)) (radialSliceDeriv f a) a.2 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt a.2 ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))
  exact h.congr_deriv (radialSliceDeriv_eq hf).symm

/-- The transverse variation solves a scalar linear ODE on each incoming ray.
Its sign at the axis therefore persists over the signed areal interval. -/
theorem seedUpper_transverse_negative {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hConv : Convex ℝ S) (hZero : 0 ∈ S)
    {q : (ℝ × ℝ) → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q (U ×ˢ S))
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hImage : MapsTo q (U ×ˢ S) W)
    {v : (ℝ × ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v W)
    (hRay : ∀ a ∈ U ×ˢ S, radialSliceDeriv (Prod.snd ∘ q) a =
      -v (q a) * radialSliceDeriv (Prod.fst ∘ q) a)
    (hStart : ∀ u ∈ U, seedUpper_transverse v q (u,0) < 0)
    {a : ℝ × ℝ} (ha : a ∈ U ×ˢ S) : seedUpper_transverse v q a < 0 := by
  let t := Prod.fst ∘ q
  let ρ := Prod.snd ∘ q
  let V := v ∘ q
  let w := seedUpper_transverse v q
  let B (b : ℝ × ℝ) := -(radialSliceDeriv v (q b)) * radialSliceDeriv t b
  have hP := hU.prod hS
  have hTC : ContDiffOn ℝ ∞ t (U ×ˢ S) := hq.fst
  have hρC : ContDiffOn ℝ ∞ ρ (U ×ˢ S) := hq.snd
  have hTuC := (seedUpper_sliceSmooth hP hTC).1
  have hTrC := (seedUpper_sliceSmooth hP hTC).2
  have hρuC := (seedUpper_sliceSmooth hP hρC).1
  have hBC : ContDiffOn ℝ ∞ B (U ×ˢ S) :=
    (((seedUpper_sliceSmooth hW hv).2.comp hq hImage).neg).mul hTrC
  have hVar (b : ℝ × ℝ) (hb : b ∈ U ×ˢ S) : HasDerivAt (fun r => w (b.1,r)) (B b*w b) b.2 := by
    have hN := hP.mem_nhds hb
    have ht := hTC.contDiffAt hN
    have hρ := hρC.contDiffAt hN
    have hV := (hv.contDiffAt (hW.mem_nhds (hImage hb))).differentiableAt (by simp)
    have hQU : HasDerivAt (fun u => q (u,b.2)) (angularSliceDeriv t b,angularSliceDeriv ρ b) b.1 :=
      (seedUpper_sliceU (ht.differentiableAt (by simp))).prodMk
        (seedUpper_sliceU (hρ.differentiableAt (by simp)))
    have hQR : HasDerivAt (fun r => q (b.1,r)) (radialSliceDeriv t b,radialSliceDeriv ρ b) b.2 :=
      (seedUpper_sliceR (ht.differentiableAt (by simp))).prodMk
        (seedUpper_sliceR (hρ.differentiableAt (by simp)))
    have hVU := hV.hasFDerivAt.comp_hasDerivAt_of_eq b.1 hQU rfl
    have hVR := hV.hasFDerivAt.comp_hasDerivAt_of_eq b.2 hQR rfl
    rw [seedUpper_partialApply hV] at hVU hVR
    have hEq : (fun u => radialSliceDeriv ρ (u,b.2)) =ᶠ[𝓝 b.1]
        (fun u => -V (u,b.2) * radialSliceDeriv t (u,b.2)) := by
      filter_upwards [hU.mem_nhds hb.1] with u hu
      exact hRay (u,b.2) ⟨hu,hb.2⟩
    have hRev := (hVU.neg.mul (seedUpper_sliceU
      ((hTrC.contDiffAt hN).differentiableAt (by simp)))).congr_of_eventuallyEq hEq
    have hRevEq := hRev.deriv
    change angularSliceDeriv (radialSliceDeriv ρ) b = _ at hRevEq
    have hTu := seedUpper_sliceR ((hTuC.contDiffAt hN).differentiableAt (by simp))
    have hρu := seedUpper_sliceR ((hρuC.contDiffAt hN).differentiableAt (by simp))
    have hOut := hρu.add (hVR.mul hTu)
    rw [radial_angular_comm (ht.of_le (by simp)),radial_angular_comm (hρ.of_le (by simp)),hRevEq] at hOut
    have hRE : radialSliceDeriv ρ b = -V b * radialSliceDeriv t b := hRay b hb
    rw [hRE] at hOut
    convert hOut using 1
    · rfl
    · simp only [B,w,seedUpper_transverse,V,Pi.neg_apply,Function.comp_apply]
      ring
  have hBCline : ContinuousOn (fun r => B (a.1,r)) S :=
    hBC.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨ha.1,hr⟩)
  have hNeg (r : ℝ) (hr : r ∈ S) :
      HasDerivAt (fun s => -w (a.1,s)) (B (a.1,r)*(-w (a.1,r))) r := by
    have h := (hVar (a.1,r) ⟨ha.1,hr⟩).neg
    change HasDerivAt (fun s => -w (a.1,s)) (-(B (a.1,r)*w (a.1,r))) r at h
    simpa only [mul_neg] using h
  exact neg_pos.mp (linear_variation_pos hS hConv hBCline hNeg hZero
    (neg_pos.mpr (hStart a.1 ha.1)) ha.2)

private theorem seedUpper_axisSlices {U : Set ℝ} (hU : IsOpen U)
    {q : (ℝ × ℝ) → ℝ × ℝ} {T : ℝ → ℝ} {α : (ℝ × ℝ) → ℝ}
    (hAxis : ∀ u ∈ U, q (u,0) = (T u,0))
    (hClock : ∀ u ∈ U, HasDerivAt T (-(α (T u,0))⁻¹) u) {u : ℝ} (hu : u ∈ U) :
    angularSliceDeriv (Prod.fst ∘ q) (u,0) = -(α (T u,0))⁻¹ ∧
    angularSliceDeriv (Prod.snd ∘ q) (u,0) = 0 := by
  have hNear : ∀ᶠ s in 𝓝 u, s ∈ U := hU.mem_nhds hu
  have hTime : (fun s => (q (s,0)).1) =ᶠ[𝓝 u] T :=
    hNear.mono (fun s hs => congrArg Prod.fst (hAxis s hs))
  have hRad : (fun s => (q (s,0)).2) =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) :=
    hNear.mono (fun s hs => congrArg Prod.snd (hAxis s hs))
  exact ⟨hTime.deriv_eq.trans (hClock u hu).deriv,hRad.deriv_eq.trans (by simp)⟩

private theorem seedUpper_metricScale (g : Tensor) (a b : ℝ) (v w : Four) :
    metricPair g (a • v) (b • w) = a*b*metricPair g v w := by
  simp only [metricPair,← coordinate_apply,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- At every signed axis point the label carries unit central proper time,
and the incoming Bondi coefficients have their normalized vertex values. -/
theorem seedUpper_vertex {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S) (hZero : 0 ∈ S)
    {q : (ℝ × ℝ) → ℝ × ℝ} {T : ℝ → ℝ} {ψ α β : (ℝ × ℝ) → ℝ} {g : Metric4}
    (hAxis : ∀ u ∈ U, q (u,0) = (T u,0))
    (hClock : ∀ u ∈ U, HasDerivAt T (-(α (T u,0))⁻¹) u)
    (hAreal : ∀ a ∈ U ×ˢ S, ψ (q a)^2 * (q a).2 = a.2)
    {u : ℝ} (hu : u ∈ U) (hψ : DifferentiableAt ℝ ψ (q (u,0))) (hψ₀ : ψ (q (u,0)) ≠ 0)
    (hα₀ : 0 < α (T u,0)) (hShift₀ : β (T u,0) = 0)
    (hMetric₀ : metricPair (g (T u,0)) (1,0) (1,0) = -(α (T u,0))^2)
    {d : ℝ} (hRay : HasDerivAt (fun r => q (u,r)) (-d,seedUpper_speed ψ α β (q (u,0))*d) 0) :
    let p := radialMap q (u,0) 0
    let w := deriv (fun s => radialMap q (s,0) 0) u
    w.1 < 0 ∧ metricPair (g p) w w = -1 ∧
      seedUpper_k ψ α β q (u,0) = 1 ∧ seedUpper_V ψ α β q (u,0) = 0 := by
  dsimp only
  have hα : α (T u,0) ≠ 0 := hα₀.ne'
  have hψT : ψ (T u,0) ≠ 0 := hAxis u hu ▸ hψ₀
  have hQR : HasDerivAt (fun r => (q (u,r)).2) (seedUpper_speed ψ α β (q (u,0))*d) 0 := by
    simpa using hRay.hasFDerivAt.snd.hasDerivAt
  have hQT : HasDerivAt (fun r => (q (u,r)).1) (-d) 0 := by
    simpa using hRay.hasFDerivAt.fst.hasDerivAt
  have hp := hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hRay rfl
  have hProduct := (hp.pow 2).mul hQR
  have hId : HasDerivAt (fun r => ψ (q (u,r))^2 * (q (u,r)).2) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hS.mem_nhds hZero] with r hr
      exact hAreal (u,r) ⟨hu,hr⟩)
  have hNorm := hProduct.unique hId
  change _ * (q (u,0)).2 + ψ (q (u,0))^2*(seedUpper_speed ψ α β (q (u,0))*d) = 1 at hNorm
  rw [hAxis u hu,seedUpper_speed,hShift₀,add_zero,mul_zero,zero_add] at hNorm
  have hd : α (T u,0)*d = 1 := by
    convert hNorm using 1
    field_simp [hψT]
  have hSlices := seedUpper_axisSlices hU hAxis hClock hu
  have hTR : radialSliceDeriv (Prod.fst ∘ q) (u,0) = -d := hQT.deriv
  have hK : seedUpper_k ψ α β q (u,0) = 1 := by
    rw [seedUpper_k,seedUpper_transverse,hTR,hSlices.1,hSlices.2,hAxis u hu,
      seedUpper_speed,hShift₀,add_zero,zero_add]
    calc
      _ = α (T u,0)*d := by field_simp [hψT,hα]
      _ = 1 := hd
  have hW : HasDerivAt (fun s => radialMap q (s,0) 0) (-(α (T u,0))⁻¹,(0 : Space3)) u := by
    apply ((hClock u hu).prodMk (hasDerivAt_const u (0 : Space3))).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hu] with s hs
    simp [radialMap,hAxis s hs]
  rw [hW.deriv]
  refine ⟨neg_lt_zero.mpr (inv_pos.mpr hα₀),?_,hK,by simp [seedUpper_V]⟩
  change metricPair (g ((q (u,0)).1,(q (u,0)).2 • (0 : Space3)))
    (-(α (T u,0))⁻¹,0) (-(α (T u,0))⁻¹,0) = -1
  rw [hAxis u hu,zero_smul]
  have hScale : (-(α (T u,0))⁻¹,(0 : Space3)) = (-(α (T u,0))⁻¹) • ((1,0) : Four) := by simp
  rw [hScale,seedUpper_metricScale,hMetric₀]
  field_simp [hα]

/-- A signed radius interval can be chosen inside the open raw areal collar
while preserving the whole closed marked cone. -/
theorem seedUpper_signedInterval {S : Set ℝ} {rim : ℝ} (hS : IsOpen S)
    (hRim : 0 < rim) (hArc : Icc 0 rim ⊆ S) :
    ∃ l < 0, ∃ r > rim, Ioo l r ⊆ S := by
  obtain ⟨l,_,hl,hLS⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hS.mem_nhds (hArc ⟨le_rfl,hRim.le⟩))
  obtain ⟨_,r,hr,hRS⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hS.mem_nhds (hArc ⟨hRim.le,le_rfl⟩))
  refine ⟨l,hl.1,r,hr.2,fun a ha => ?_⟩
  by_cases h : a < 0
  · exact hLS ⟨ha.1,h.trans hl.2⟩
  by_cases h' : a ≤ rim
  · exact hArc ⟨le_of_not_gt h,h'⟩
  exact hRS ⟨hr.1.trans (lt_of_not_ge h'),ha.2⟩

/-- The metric and scalar fields on the signed incoming areal chart, with
the regular central normalization and the radial Einstein equation. -/
structure SeedUpperBondiFields (g : Metric4) (f : Function4)
    (q : (ℝ × ℝ) → ℝ × ℝ) (U S : Set ℝ) where
  k : (ℝ × ℝ) → ℝ
  V : (ℝ × ℝ) → ℝ
  φ : (ℝ × ℝ) → ℝ
  smooth : ContDiffOn ℝ ∞ k (U ×ˢ S) ∧ ContDiffOn ℝ ∞ V (U ×ˢ S) ∧
    ContDiffOn ℝ ∞ φ (U ×ˢ S)
  k_pos : ∀ a ∈ U ×ˢ S, 0 < k a
  orientation : ∀ a ∈ U ×ˢ S, 0 < a.2 →
    0 < (q a).2 ∧ deriv (fun r => (q (a.1,r)).1) a.2 < 0
  metric : ∀ a ∈ U ×ˢ S, 0 < a.2 → ∀ n : Space3, ‖n‖ = 1 →
    let p := radialMap q a n
    let P := polarFrame q a n
    f p = φ a ∧ ∀ v w Y Z,
      metricPair (g p) (P v Y) (P w Z) =
        -k a*(V a/a.2*v.1*w.1 + v.1*w.2 + v.2*w.1) +
          a.2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)
  radialEinstein : ∀ a ∈ U ×ˢ S, 0 < a.2 → HasDerivAt (fun r => V (a.1,r)) (k a) a.2
  vertex : ∀ u ∈ U,
    let p := radialMap q (u,0) 0
    let w := deriv (fun s => radialMap q (s,0) 0) u
    (q (u,0)).2 = 0 ∧ w.1 < 0 ∧ metricPair (g p) w w = -1 ∧ k (u,0) = 1 ∧ V (u,0) = 0

/-- Form the Bondi fields on the original signed incoming tube. The spherical
metric and scalar descriptions and the original Einstein equation are supplied
on the raw slab. The causal frontier is independent of this construction. -/
theorem seedUpper_bondiFields_eq {c : Constants} {g : Metric4} {f : Function4}
    {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S) (hConv : Convex ℝ S) (hZero : 0 ∈ S)
    {q : (ℝ × ℝ) → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q (U ×ˢ S))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hImage : MapsTo q (U ×ˢ S) O)
    {ψ α β fAxis : (ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ O) (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O)
    (hFAxis : ContDiffOn ℝ ∞ fAxis O)
    (hψPos : ∀ a ∈ O, 0 < ψ a) (hαPos : ∀ a ∈ O, 0 < α a)
    (hAreal : ∀ a ∈ U ×ˢ S, ψ (q a)^2 * (q a).2 = a.2)
    (hRad : ∀ a ∈ U ×ˢ S, 0 < a.2 → 0 < (q a).2)
    (hSpeed : ∀ a ∈ U ×ˢ S, 0 < seedUpper_speed ψ α β (q a))
    (hRay : ∀ a ∈ U ×ˢ S, ∃ d > 0,
      HasDerivAt (fun r => q (a.1,r)) (-d,seedUpper_speed ψ α β (q a)*d) a.2)
    {T : ℝ → ℝ} (hAxis : ∀ u ∈ U, q (u,0) = (T u,0))
    (hClock : ∀ u ∈ U, HasDerivAt T (-(α (T u,0))⁻¹) u)
    (hCenter : ∀ t, (t,0) ∈ O → β (t,0) = 0 ∧
      metricPair (g (t,0)) (1,0) (1,0) = -(α (t,0))^2)
    {A : Set Four} (hA : IsOpen A) (hg : ContDiffOn ℝ 2 g A)
    (hSymm : ∀ p ∈ A, (g p)ᵀ = g p) (hf : ∀ p ∈ A, DifferentiableAt ℝ f p)
    (hField : ∀ p ∈ A, fieldEq c g f p = 0)
    (hSpherical : ∀ a ∈ O, 0 < a.2 → ∀ n : Space3, ‖n‖ = 1 →
      (a.1,a.2 • n) ∈ A ∧ g (a.1,a.2 • n) = pilotRadialADM (ψ a) (α a) (β a) n ∧
        f (a.1,a.2 • n) = fAxis a) : ∃ F : SeedUpperBondiFields g f q U S, F.k = seedUpper_k ψ α β q := by
  let P := U ×ˢ S
  let v := seedUpper_speed ψ α β
  let K := seedUpper_k ψ α β q
  let E := seedUpper_negTimeTime ψ α β q
  let V := seedUpper_V ψ α β q
  let Φ := fAxis ∘ q
  let t := Prod.fst ∘ q
  let ρ := Prod.snd ∘ q
  have hP : IsOpen P := hU.prod hS
  have hx (a : ℝ × ℝ) (ha : a ∈ P) : q a ∈ O := hImage ha
  have hv : ContDiffOn ℝ ∞ v O :=
    (hα.div (hψ.pow 2) (fun a ha => pow_ne_zero 2 (hψPos a ha).ne')).add hβ
  have hDir (a : ℝ × ℝ) (ha : a ∈ P) :
      radialSliceDeriv t a < 0 ∧ radialSliceDeriv ρ a = -v (q a)*radialSliceDeriv t a := by
    obtain ⟨d,hd,h⟩ := hRay a ha
    have ht : HasDerivAt (fun r => t (a.1,r)) (-d) a.2 := by
      simpa [t] using h.hasFDerivAt.fst.hasDerivAt
    have hr : HasDerivAt (fun r => ρ (a.1,r)) (v (q a)*d) a.2 := by
      simpa [ρ,v] using h.hasFDerivAt.snd.hasDerivAt
    have ht' : radialSliceDeriv t a = -d := ht.deriv
    have hr' : radialSliceDeriv ρ a = v (q a)*d := hr.deriv
    rw [ht',hr']
    exact ⟨neg_lt_zero.mpr hd,by ring⟩
  have hStart (u : ℝ) (hu : u ∈ U) : seedUpper_transverse v q (u,0) < 0 := by
    rw [seedUpper_transverse,(seedUpper_axisSlices hU hAxis hClock hu).1,
      (seedUpper_axisSlices hU hAxis hClock hu).2,zero_add]
    have hαu : 0 < α (T u,0) := hαPos _ (hAxis u hu ▸ hx _ ⟨hu,hZero⟩)
    exact mul_neg_of_pos_of_neg (hSpeed _ ⟨hu,hZero⟩) (neg_lt_zero.mpr (inv_pos.mpr hαu))
  have hKPos (a : ℝ × ℝ) (ha : a ∈ P) : 0 < K a := by
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (hαPos _ (hx a ha)) (sq_pos_of_pos (hψPos _ (hx a ha))))
        (hDir a ha).1)
      (seedUpper_transverse_negative hU hS hConv hZero hq hO hImage hv
        (fun a ha => (hDir a ha).2) hStart ha)
  have htc : ContDiffOn ℝ ∞ t P := hq.fst
  have hρc : ContDiffOn ℝ ∞ ρ P := hq.snd
  have ht := seedUpper_sliceSmooth hP htc
  have hρ := seedUpper_sliceSmooth hP hρc
  have hψc := hψ.comp hq hImage
  have hαc := hα.comp hq hImage
  have hβc := hβ.comp hq hImage
  have hvc := hv.comp hq hImage
  have hKc : ContDiffOn ℝ ∞ K P :=
    (((hαc.mul (hψc.pow 2)).mul ht.2).mul (hρ.1.add (hvc.mul ht.1)))
  have hEc : ContDiffOn ℝ ∞ E P :=
    ((hαc.pow 2).mul (ht.1.pow 2)).sub ((hψc.pow 4).mul ((hρ.1.add (hβc.mul ht.1)).pow 2))
  have hVc : ContDiffOn ℝ ∞ V P := contDiffOn_snd.mul (hEc.div hKc (fun a ha => (hKPos a ha).ne'))
  let Ppos := U ×ˢ (S ∩ Ioi (0 : ℝ))
  have hPosOpen : IsOpen Ppos := hU.prod (hS.inter isOpen_Ioi)
  have hPosSub : Ppos ⊆ P := fun _ ha => ⟨ha.1,ha.2.1⟩
  have hPolar (a : ℝ × ℝ) (ha : a ∈ Ppos) (n : Space3) (hn : ‖n‖ = 1) (v w : ℝ × ℝ) (Y Z : Space3) :
      let X := polarFrame q a n
      metricPair (g (radialMap q a n)) (X v Y) (X w Z) =
        -E a*v.1*w.1 - K a*(v.1*w.2+v.2*w.1) +
          a.2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ) := by
    have ha' := hPosSub ha
    exact seedUpper_metricPullback ((hq.contDiffAt (hP.mem_nhds ha')).differentiableAt (by simp))
      (hψPos _ (hx _ ha')).ne' (hAreal _ ha') (hDir _ ha').2 hn
      (hSpherical _ (hx _ ha') (hRad _ ha' ha.2.2) n hn).2.1 v w Y Z
  refine ⟨⟨K,V,Φ,⟨hKc,hVc,hFAxis.comp hq hImage⟩,hKPos,?_,?_,?_,?_⟩,rfl⟩
  · intro a ha hr
    exact ⟨hRad a ha hr,(hDir a ha).1⟩
  · intro a ha hr n hn
    refine ⟨(hSpherical _ (hx _ ha) (hRad _ ha hr) n hn).2.2,fun v w Y Z => ?_⟩
    have hkv : K a * (V a/a.2) = E a := by
      change K a * (a.2 * (E a/K a)/a.2) = E a
      field_simp [hr.ne',(hKPos a ha).ne']
    rw [hPolar a ⟨ha.1,ha.2,hr⟩ n hn]
    linear_combination (v.1*w.1) * hkv
  · intro a ha hr
    exact seedUpper_angularEinstein hPosOpen ((hq.of_le (by simp)).mono hPosSub)
      ((hKc.of_le (by simp)).mono hPosSub) ((hEc.of_le (by simp)).mono hPosSub)
      ⟨ha.1,ha.2,hr⟩ hr.ne' (hKPos a ha).ne' hA hg hSymm hf hField
      (fun n hn => (hSpherical _ (hx _ ha) (hRad _ ha hr) n hn).1) hPolar
  · intro u hu
    have ha : (u,0) ∈ P := ⟨hu,hZero⟩
    have htO : (T u,0) ∈ O := hAxis u hu ▸ hx _ ha
    obtain ⟨d,_,hd⟩ := hRay _ ha
    exact ⟨congrArg Prod.snd (hAxis u hu),seedUpper_vertex hU hS hZero hAxis hClock hAreal hu
      ((hψ.contDiffAt (hO.mem_nhds (hx _ ha))).differentiableAt (by simp))
      (hψPos _ (hx _ ha)).ne' (hαPos _ htO) (hCenter _ htO).1 (hCenter _ htO).2 hd⟩

/-- Form the Bondi fields on the original signed incoming tube. The spherical
metric and scalar descriptions and the original Einstein equation are supplied
on the raw slab. The causal frontier is independent of this construction. -/
theorem seedUpper_bondiFields {c : Constants} {g : Metric4} {f : Function4}
    {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S) (hConv : Convex ℝ S) (hZero : 0 ∈ S)
    {q : (ℝ × ℝ) → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q (U ×ˢ S))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hImage : MapsTo q (U ×ˢ S) O)
    {ψ α β fAxis : (ℝ × ℝ) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ O) (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O)
    (hFAxis : ContDiffOn ℝ ∞ fAxis O)
    (hψPos : ∀ a ∈ O, 0 < ψ a) (hαPos : ∀ a ∈ O, 0 < α a)
    (hAreal : ∀ a ∈ U ×ˢ S, ψ (q a)^2 * (q a).2 = a.2)
    (hRad : ∀ a ∈ U ×ˢ S, 0 < a.2 → 0 < (q a).2)
    (hSpeed : ∀ a ∈ U ×ˢ S, 0 < seedUpper_speed ψ α β (q a))
    (hRay : ∀ a ∈ U ×ˢ S, ∃ d > 0,
      HasDerivAt (fun r => q (a.1,r)) (-d,seedUpper_speed ψ α β (q a)*d) a.2)
    {T : ℝ → ℝ} (hAxis : ∀ u ∈ U, q (u,0) = (T u,0))
    (hClock : ∀ u ∈ U, HasDerivAt T (-(α (T u,0))⁻¹) u)
    (hCenter : ∀ t, (t,0) ∈ O → β (t,0) = 0 ∧
      metricPair (g (t,0)) (1,0) (1,0) = -(α (t,0))^2)
    {A : Set Four} (hA : IsOpen A) (hg : ContDiffOn ℝ 2 g A)
    (hSymm : ∀ p ∈ A, (g p)ᵀ = g p) (hf : ∀ p ∈ A, DifferentiableAt ℝ f p)
    (hField : ∀ p ∈ A, fieldEq c g f p = 0)
    (hSpherical : ∀ a ∈ O, 0 < a.2 → ∀ n : Space3, ‖n‖ = 1 →
      (a.1,a.2 • n) ∈ A ∧ g (a.1,a.2 • n) = pilotRadialADM (ψ a) (α a) (β a) n ∧
        f (a.1,a.2 • n) = fAxis a) : Nonempty (SeedUpperBondiFields g f q U S) := by
  obtain ⟨F,_⟩ := seedUpper_bondiFields_eq hU hS hConv hZero hq hO hImage hψ hα hβ hFAxis
    hψPos hαPos hAreal hRad hSpeed hRay hAxis hClock hCenter hA hg hSymm hf hField hSpherical
  exact ⟨F⟩

/-- The reference ray has the centrally normalized affine clock obtained by
integrating its positive mixed coefficient on the same signed radius collar. -/
theorem seedUpper_affineClock {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hConv : Convex ℝ S) (hU₀ : 0 ∈ U) {rim : ℝ} (hRim : 0 < rim) (hArc : Icc 0 rim ⊆ S)
    {K : (ℝ × ℝ) → ℝ} (hK : ContDiffOn ℝ ∞ K (U ×ˢ S))
    (hPos : ∀ a ∈ U ×ˢ S, 0 < K a) (hK₀ : K (0,0) = 1) :
    ∃ affine : ℝ → ℝ, affine 0 = 0 ∧ 0 < affine rim ∧
      ContinuousOn affine (Icc 0 rim) ∧ StrictMonoOn affine (Icc 0 rim) ∧
      (∀ r ∈ S, HasDerivAt affine (K (0,r)) r) ∧
      Tendsto (fun r => K (0,r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let affine (r : ℝ) := ∫ s in 0..r, K (0,s)
  have hS₀ : (0 : ℝ) ∈ S := hArc ⟨le_rfl,hRim.le⟩
  have hC : ContinuousOn (fun r : ℝ => K (0,r)) S :=
    hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨hU₀,hr⟩)
  have hD (r : ℝ) (hr : r ∈ S) : HasDerivAt affine (K (0,r)) r :=
    primitive_deriv hS hConv.ordConnected hC hS₀ hr
  have hAffC : ContinuousOn affine (Icc 0 rim) :=
    fun r hr => (hD r (hArc hr)).continuousAt.continuousWithinAt
  have hMono : StrictMonoOn affine (Icc 0 rim) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hAffC
    intro r hr
    have hs := hArc (interior_subset hr)
    rw [(hD r hs).deriv]
    exact hPos _ ⟨hU₀,hs⟩
  have hAff₀ : affine 0 = 0 := by simp [affine]
  have hAffR : 0 < affine rim := hAff₀ ▸ hMono ⟨le_rfl,hRim.le⟩ ⟨hRim.le,le_rfl⟩ hRim
  have hC₀ := ((hK.contDiffAt ((hU.prod hS).mem_nhds
    (show ((0,0) : ℝ × ℝ) ∈ U ×ˢ S from ⟨hU₀,hS₀⟩))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))
  have ht : Tendsto (fun r : ℝ => K (0,r)) (𝓝 0) (𝓝 (K (0,0))) := hC₀
  exact ⟨affine,hAff₀,hAffR,hAffC,hMono,hD,hK₀ ▸ ht.mono_left nhdsWithin_le_nhds⟩

end QG.Scalar.Laboratory
