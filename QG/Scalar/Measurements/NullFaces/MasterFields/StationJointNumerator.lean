import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPotential
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPhysical

/-! The scaled potential numerator on a family of signed charts. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterScaledPhysical from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPhysical

set_option autoImplicit false

open private seedMasterScaledNumerator from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledNumerator

set_option maxHeartbeats 2200000

private theorem stationJointNumerator_entries {Ω : Set (ℝ × (Param × ℝ) × QuotientPoint)}
    {q r k D t u h f L N c m v : (ℝ × (Param × ℝ) × QuotientPoint) → ℝ}
    (hq : ContDiffOn ℝ ∞ q Ω) (hr : ContDiffOn ℝ ∞ r Ω)
    (hk : ContDiffOn ℝ ∞ k Ω) (hD : ContDiffOn ℝ ∞ D Ω)
    (ht : ContDiffOn ℝ ∞ t Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hh : ContDiffOn ℝ ∞ h Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hL : ContDiffOn ℝ ∞ L Ω) (hN : ContDiffOn ℝ ∞ N Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hm : ContDiffOn ℝ ∞ m Ω)
    (hv : ContDiffOn ℝ ∞ v Ω) :
    ContDiffOn ℝ ∞ (fun a => seedMasterScaledNumerator
      (q a) (r a) (k a) (D a) (t a) (u a) (h a) (f a) (L a) (N a) (c a) (m a) (v a)) Ω := by
  let mat : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hEntry (i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun a => seedMasterScaledNumerator
        (q a) (r a) (k a) (D a) (t a) (u a) (h a) (f a) (L a) (N a) (c a) (m a) (v a) i j) Ω := by
    fin_cases i <;> fin_cases j <;> simp [seedMasterScaledNumerator] <;> fun_prop
  exact mat.contDiff.contDiffOn.comp
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hEntry i)) (fun _ _ => Set.mem_univ _)

private theorem stationJointNumerator_sliceDerivs
    {g : (Param × ℝ) × QuotientPoint → ℝ} {S : QuotientPoint → ℝ}
    {y : Param × ℝ} {p : QuotientPoint} (hg : DifferentiableAt ℝ g (y,p))
    (h : S =ᶠ[𝓝 p] fun r => g (y,r)) :
    angularSliceDeriv S p = fderiv ℝ g (y,p) (0,(1,0)) ∧
    radialSliceDeriv S p = fderiv ℝ g (y,p) (0,(0,1)) := by
  have hu := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hr := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact ⟨(h.comp_tendsto hu.continuousAt).deriv_eq.trans
      (hg.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_const p.1 y).prodMk hu)).deriv,
    (h.comp_tendsto hr.continuousAt).deriv_eq.trans
      (hg.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 y).prodMk hr)).deriv⟩

/-- Joint smoothness and exact recovery of the scaled physical numerator. -/
theorem stationJointNumerator (c : Constants)
    {Ω : Set ((Param × ℝ) × QuotientPoint)} (ho : IsOpen Ω)
    {k F U D f : (Param × ℝ) × QuotientPoint → ℝ}
    (hk : ContDiffOn ℝ ∞ k Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hU : ContDiffOn ℝ ∞ U Ω) (hD : ContDiffOn ℝ ∞ D Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hne : ∀ d ∈ Ω, k d ≠ 0) :
    ∃ N : ℝ × (Param × ℝ) × QuotientPoint → Block2,
      ContDiffOn ℝ ∞ N (Iio (1/2:ℝ) ×ˢ Ω) ∧
      ∀ {x : Realized c} {e : Canonical.Background x} {z : Label} {τ b : ℝ}
        (P : SeedDiamondRawInputs e z τ b) (q : ℝ) (y : Param × ℝ) (p : QuotientPoint),
        (y,p) ∈ Ω →
        (∀ᶠ r in 𝓝 p, P.fields.k r = k (y,r) ∧ radialSliceDeriv P.fields.φ r = F (y,r) ∧
          angularSliceDeriv P.fields.φ r = U (y,r)) →
        seedMasterScaledPhysical P (fun r => D (y,r)) (fun r => f (y,r)) (q,p) = N (q,y,p) := by
  let W := Iio (1/2:ℝ) ×ˢ Ω
  let dt (g : (Param × ℝ) × QuotientPoint → ℝ) (a : ℝ × (Param × ℝ) × QuotientPoint) :=
    fderiv ℝ g a.2 (0,(1,0))
  let dr (g : (Param × ℝ) × QuotientPoint → ℝ) (a : ℝ × (Param × ℝ) × QuotientPoint) :=
    fderiv ℝ g a.2 (0,(0,1))
  let N (a : ℝ × (Param × ℝ) × QuotientPoint) :=
    let q := a.1
    let r := a.2.2.2
    let k₀ := k a.2
    let d := D a.2
    let F₀ := F a.2
    let U₀ := U a.2
    let β := Real.sqrt (c.gamma / (1 - 2*q))
    let t := β * F₀ / 2
    let u := β * U₀
    let θ := r*t
    let Z := q*r*u
    let h := (3*f a.2+c.gamma*d*F₀^2/4)/(1-2*q)
    let L := β * dr F a / 2
    let M := β * dr U a
    let v := -f a.2+c.gamma*(2*U₀-d*F₀)*(r*dr F a+F₀)/2
    let w := ((1-2*q)*h-2*f a.2)*θ-β*dt F a+d*L-c.gamma*F₀^2/4*r*u
    let m := (1-2*q)*θ*Z*u-2*q*r*(β*dt U a)+d*(k₀*t+q*u+q*r*M) -
      2*k₀*d*t+(k₀-q*c.gamma*r^2*U₀*F₀+2*q*r*(dt k a/k₀))*u
    seedMasterScaledNumerator q r k₀ d t u h (f a.2) L M w m v
  refine ⟨N,?_,?_⟩
  · have hProj : MapsTo Prod.snd W Ω := fun _ h => h.2
    have hdt {g : (Param × ℝ) × QuotientPoint → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) :
        ContDiffOn ℝ ∞ (dt g) W :=
      ((hg.fderiv_of_isOpen ho (m := ∞) (by simp)).comp contDiffOn_snd hProj).clm_apply
        contDiffOn_const
    have hdr {g : (Param × ℝ) × QuotientPoint → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) :
        ContDiffOn ℝ ∞ (dr g) W :=
      ((hg.fderiv_of_isOpen ho (m := ∞) (by simp)).comp contDiffOn_snd hProj).clm_apply
        contDiffOn_const
    have hq : ContDiffOn ℝ ∞ (fun a : ℝ × (Param × ℝ) × QuotientPoint => a.1) W := contDiffOn_fst
    have hr : ContDiffOn ℝ ∞ (fun a : ℝ × (Param × ℝ) × QuotientPoint => a.2.2.2) W :=
      contDiffOn_snd.snd.snd
    have hk₀ := hk.comp contDiffOn_snd hProj
    have hD₀ := hD.comp contDiffOn_snd hProj
    have hF₀ := hF.comp contDiffOn_snd hProj
    have hU₀ := hU.comp contDiffOn_snd hProj
    have hf₀ := hf.comp contDiffOn_snd hProj
    have hku := (hdt hk).div hk₀ (fun a ha => hne a.2 ha.2)
    have hden : ContDiffOn ℝ ∞ (fun a : ℝ × (Param × ℝ) × QuotientPoint => 1-2*a.1) W :=
      contDiffOn_const.sub (contDiffOn_const.mul hq)
    have hdenPos (a : ℝ × (Param × ℝ) × QuotientPoint) (ha : a ∈ W) : 0 < 1-2*a.1 := by
      have h : a.1 < 1/2 := ha.1
      linarith
    have two := contDiffOn_const (s := W) (𝕜 := ℝ) (n := ∞) (c := (2:ℝ))
    have γ := contDiffOn_const (s := W) (𝕜 := ℝ) (n := ∞) (c := c.gamma)
    have hβ := (γ.div hden (fun a ha => (hdenPos a ha).ne')).sqrt
      (fun a ha => (div_pos (QG.Geometry.gamma_pos c) (hdenPos a ha)).ne')
    have ht := (hβ.mul hF₀).div_const 2
    have hu := hβ.mul hU₀
    have hL := (hβ.mul (hdr hF)).div_const 2
    have hM := hβ.mul (hdr hU)
    have hh := (((contDiffOn_const (c := (3:ℝ))).mul hf₀).add
      (((γ.mul hD₀).mul (hF₀.pow 2)).div_const 4)).div hden (fun a ha => (hdenPos a ha).ne')
    have hθ := hr.mul ht
    have hZ := (hq.mul hr).mul hu
    have hw := (((((hden.mul hh).sub (two.mul hf₀)).mul hθ).sub (hβ.mul (hdt hF))).add
      (hD₀.mul hL)).sub ((((γ.mul (hF₀.pow 2)).div_const 4).mul hr).mul hu)
    have hm := ((((((hden.mul hθ).mul hZ).mul hu).sub
      (((two.mul hq).mul hr).mul (hβ.mul (hdt hU)))).add
      (hD₀.mul (((hk₀.mul ht).add (hq.mul hu)).add ((hq.mul hr).mul hM)))).sub
      (((two.mul hk₀).mul hD₀).mul ht)).add
      (((hk₀.sub ((((hq.mul γ).mul (hr.pow 2)).mul hU₀).mul hF₀)).add
        (((two.mul hq).mul hr).mul hku)).mul hu)
    have hv := hf₀.neg.add (((γ.mul ((two.mul hU₀).sub (hD₀.mul hF₀))).mul
      ((hr.mul (hdr hF)).add hF₀)).div_const 2)
    exact stationJointNumerator_entries hq hr hk₀ hD₀ ht hu hh hf₀ hL hM hw hm hv
  · intro x e z τ b P q y p hp hRead
    have hkRead : P.fields.k =ᶠ[𝓝 p] fun r => k (y,r) := hRead.mono fun _ h => h.1
    have hFRead : radialSliceDeriv P.fields.φ =ᶠ[𝓝 p] fun r => F (y,r) := hRead.mono fun _ h => h.2.1
    have hURead : angularSliceDeriv P.fields.φ =ᶠ[𝓝 p] fun r => U (y,r) := hRead.mono fun _ h => h.2.2
    have hAt := ho.mem_nhds hp
    have hku := (stationJointNumerator_sliceDerivs
      ((hk.contDiffAt hAt).differentiableAt (by simp)) hkRead).1
    obtain ⟨hFu,hFr⟩ := stationJointNumerator_sliceDerivs
      ((hF.contDiffAt hAt).differentiableAt (by simp)) hFRead
    obtain ⟨hUu,hUr⟩ := stationJointNumerator_sliceDerivs
      ((hU.contDiffAt hAt).differentiableAt (by simp)) hURead
    simp only [seedMasterScaledPhysical,seedMasterScaledB,N,dt,dr,hkRead.eq_of_nhds,
      hFRead.eq_of_nhds,hURead.eq_of_nhds,hku,hFu,hFr,hUu,hUr]

end QG.Scalar.Measurements.Stations
