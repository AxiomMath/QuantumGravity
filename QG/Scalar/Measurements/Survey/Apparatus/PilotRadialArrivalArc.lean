import QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalSpeed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A marked incoming radial arc is a causal piece on the original metric. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel
open private radialADM_pair norm_radial unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

/-- The original characteristic connects each of its spheres to the
future tip. A smooth time parameter has zero tangent at the final axis,
so the radial metric identity is used only at positive radius. -/
theorem pilotRadialArrival_incoming_reaches {g : Metric4} {I : Set ℝ} {a b : ℝ}
    {ψ N V : ℝ × ℝ → ℝ} {R : ℝ → ℝ} (hSmooth : ContDiff ℝ 1 R) (hEnd : R b = 0)
    (hI : Icc a b ⊆ I) (hPos : ∀ t ∈ Ico a b, 0 < R t)
    (hψ : ∀ t ∈ Ico a b, 0 < ψ (t,R t))
    (hMetric : ∀ t ∈ Ico a b, ∀ y : Space3, ‖y‖ = R t →
      g (t,y) = pilotRadialADM (ψ (t,R t)) (N (t,R t)) (V (t,R t)) (grazingUnitRadius y))
    (hRay : ∀ t ∈ Ico a b,
      HasDerivAt R (-(N (t,R t) / ψ (t,R t)^2 + V (t,R t))) t)
    {s : ℝ} (hs : s ∈ Icc a b) {n : Space3} (hn : ‖n‖ = 1) :
    Reaches g I (s,R s • n) (b,0) := by
  rcases hs.2.eq_or_lt with hSame | hBefore
  · subst s
    rw [hEnd,zero_smul]
    exact Relation.ReflTransGen.refl
  apply Relation.ReflTransGen.single
  let date (u : ℝ) := s + (b-s) * Real.smoothTransition u
  let radial (t : ℝ) : Four := (t,R t • n)
  let f (u : ℝ) := radial (date u)
  have hDate (u : ℝ) : date u ∈ Icc s b := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hBefore.le)
        (Real.smoothTransition.nonneg u))
    · change s + (b-s) * Real.smoothTransition u ≤ b
      nlinarith only [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u)
        (sub_nonneg.mpr hBefore.le)]
  have hDateSmooth : ContDiff ℝ 1 date :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hRadialSmooth : ContDiff ℝ 1 radial :=
    contDiff_id.prodMk (hSmooth.smul contDiff_const)
  have hMono : Monotone date := fun _ _ h =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h)
      (sub_nonneg.mpr hBefore.le))
  refine ⟨f, by simp [f,radial,date,Real.smoothTransition.zero],
    by simp [f,radial,date,Real.smoothTransition.one,hEnd],hRadialSmooth.comp hDateSmooth,?_⟩
  intro u _
  let k := deriv date u
  have hD : HasDerivAt date k u := (hDateSmooth.differentiable one_ne_zero u).hasDerivAt
  have hk : 0 ≤ k := hMono.deriv_nonneg
  have hSlab : (f u).1 ∈ I := hI ⟨hs.1.trans (hDate u).1,(hDate u).2⟩
  refine ⟨hSlab,?_⟩
  rcases (hDate u).2.eq_or_lt with hLast | hEarlier
  · have hStop : k = 0 := by
      have hMax : IsLocalMax date u := Filter.Eventually.of_forall fun v =>
        hLast ▸ (hDate v).2
      exact hMax.deriv_eq_zero
    have hDer := ((hRadialSmooth.differentiable one_ne_zero (date u)).hasDerivAt.scomp u hD).deriv
    change 0 ≤ (deriv (radial ∘ date) u).1 ∧
      metricPair (g (f u)) (deriv (radial ∘ date) u) (deriv (radial ∘ date) u) ≤ 0
    rw [hDer,hStop,zero_smul]
    have h0 (i : Index) : at4 (0 : Four) i = 0 := by
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [at4]
    simp [metricPair,h0]
  · let p := (date u,R (date u))
    have hP : date u ∈ Ico a b := ⟨hs.1.trans (hDate u).1,hEarlier⟩
    let v := N p / ψ p^2 + V p
    have hRadD : HasDerivAt radial (1,(-v) • n) (date u) :=
      (hasDerivAt_id (date u)).prodMk ((hRay (date u) hP).smul_const n)
    have hDer : deriv f u = (k,(-k*v) • n) := by
      change deriv (radial ∘ date) u = _
      rw [(hRadD.scomp u hD).deriv]
      change (k*1,k • ((-v) • n)) = _
      rw [mul_one,smul_smul,mul_neg,neg_mul]
    have hG := hMetric (date u) hP (R (date u) • n) (norm_radial hn (hPos _ hP))
    rw [unit_radial hn (hPos _ hP)] at hG
    refine ⟨by rwa [hDer],?_⟩
    rw [hDer,show f u = (p.1,p.2 • n) from rfl,hG,radialADM_pair _ _ _ hn]
    have hψ' : ψ p ≠ 0 := (hψ _ hP).ne'
    change -(N p^2)*k^2 + ψ p^4*(-k*v + V p*k)^2 ≤ 0
    dsimp only [v]
    have hSquare : ψ p^4 * (-k * (N p / ψ p^2 + V p) + V p*k)^2 = N p^2 * k^2 := by
      field_simp [hψ']
      ring
    rw [hSquare]
    linarith

end QG.Scalar.Laboratory.NativePilotAdmission
