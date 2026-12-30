import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A radial lower arc attached to the canonical past tip through the actual ADM metric. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Canonical
open private radialADM_pair norm_radial unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}

/-- The outgoing ADM-coordinate characteristic supplies past reachability
up to each cut of the lower radial face. The radial metric is required
only at positive radius. The smooth time parameter gives a zero tangent
at the initial axis, where no radial expression of the metric is used. -/
theorem pilotBondi_pastReaches_of_radialCharacteristic (A : PilotRadialADM G)
    (lowerRadius : ℝ → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hDates : Icc G.past 0 ⊆ J)
    (hSmooth : ContDiffOn ℝ 1 lowerRadius J) (hAtPast : lowerRadius G.past = 0)
    (hRay : ∀ t ∈ Ioc G.past 0, 0 < lowerRadius t ∧ (t,lowerRadius t) ∈ A.region ∧
      HasDerivAt lowerRadius
        (A.lightSpeed (t,lowerRadius t) - A.shift (t,lowerRadius t)) t)
    {s : ℝ} (hs : s ∈ Icc G.past 0) {n : Space3} (hn : ‖n‖ = 1) :
    Reaches G.g G.slab (G.past,0) (s,lowerRadius s • n) := by
  rcases hs.1.eq_or_lt with hSame | hBefore
  · subst s
    rw [hAtPast,zero_smul]
    exact Relation.ReflTransGen.refl
  apply Relation.ReflTransGen.single
  let date (u : ℝ) := G.past + (s-G.past) * Real.smoothTransition u
  let radial (t : ℝ) : Four := (t,lowerRadius t • n)
  let f (u : ℝ) := radial (date u)
  have hDate (u : ℝ) : date u ∈ Icc G.past s := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hBefore.le)
        (Real.smoothTransition.nonneg u))
    · change G.past + (s-G.past) * Real.smoothTransition u ≤ s
      nlinarith only [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u)
        (sub_nonneg.mpr hBefore.le)]
  have hDateSmooth : ContDiff ℝ 1 date :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hRadialSmooth (u : ℝ) : ContDiffAt ℝ 1 radial (date u) :=
    contDiffAt_id.prodMk
      ((hSmooth.contDiffAt (hJ.mem_nhds (hDates ((Icc_subset_Icc_right hs.2) (hDate u))))).smul
        contDiffAt_const)
  have hSmoothF : ContDiff ℝ 1 f :=
    contDiff_iff_contDiffAt.mpr fun u => (hRadialSmooth u).comp u hDateSmooth.contDiffAt
  have hSlab (u : ℝ) : (f u).1 ∈ G.slab :=
    G.regular.2.1 ((Icc_subset_Icc_right (hs.2.trans G.regular.2.2.2.1.le)) (hDate u))
  refine ⟨f, by simp [f,radial,date,Real.smoothTransition.zero,hAtPast],
    by simp [f,radial,date,Real.smoothTransition.one], hSmoothF, fun u _ => ⟨hSlab u,?_⟩⟩
  let k := deriv date u
  have hD : HasDerivAt date k u := (hDateSmooth.differentiable one_ne_zero u).hasDerivAt
  have hMono : Monotone date := fun _ _ h =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h)
      (sub_nonneg.mpr hBefore.le))
  have hk : 0 ≤ k := hMono.deriv_nonneg
  rcases (hDate u).1.eq_or_lt with hFirst | hAfter
  · have hZero : Real.smoothTransition u = 0 := by
      have he : (s-G.past) * Real.smoothTransition u = 0 := by dsimp [date] at hFirst; linarith
      exact (mul_eq_zero.mp he).resolve_left (sub_pos.mpr hBefore).ne'
    have hMin : IsLocalMin Real.smoothTransition u := by
      exact Filter.Eventually.of_forall fun v => hZero ▸ Real.smoothTransition.nonneg v
    have hStop : k = 0 := by
      have hDer := ((hasDerivAt_const u G.past).add
        (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt.const_mul
          (s-G.past)))
      have he := hD.unique hDer
      simpa only [hMin.deriv_eq_zero,mul_zero,add_zero] using he
    have hDer := (((hRadialSmooth u).differentiableAt one_ne_zero).hasDerivAt.scomp u hD).deriv
    change 0 ≤ (deriv (radial ∘ date) u).1 ∧
      metricPair (G.g (f u)) (deriv (radial ∘ date) u) (deriv (radial ∘ date) u) ≤ 0
    rw [hDer,hStop,zero_smul]
    have h0 (i : Index) : at4 (0 : Four) i = 0 := by
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [at4]
    simp [metricPair,h0]
  · let p := (date u,lowerRadius (date u))
    obtain ⟨hPos,hA,hR⟩ := hRay (date u) ⟨hAfter,(hDate u).2.trans hs.2⟩
    have hRadD : HasDerivAt radial
        (1,(A.lightSpeed p - A.shift p) • n) (date u) :=
      (hasDerivAt_id (date u)).prodMk (hR.smul_const n)
    have hDer : deriv f u = (k,(k * (A.lightSpeed p - A.shift p)) • n) := by
      change deriv (radial ∘ date) u = _
      rw [(hRadD.scomp u hD).deriv]
      change (k * 1,k • ((A.lightSpeed p - A.shift p) • n)) = _
      rw [mul_one,smul_smul]
    have hMetric := A.metric p.1 (p.2 • n) (by rwa [norm_radial hn hPos])
      (by rwa [norm_radial hn hPos])
    rw [norm_radial hn hPos,unit_radial hn hPos] at hMetric
    change G.g (p.1,p.2 • n) = pilotRadialADM (A.ψ p) (A.lapse p) (A.shift p) n at hMetric
    refine ⟨by rwa [hDer],?_⟩
    rw [hDer,show f u = (p.1,p.2 • n) from rfl,hMetric,radialADM_pair _ _ _ hn,
      show k * (A.lightSpeed p - A.shift p) + A.shift p * k = A.lightSpeed p * k by ring]
    have hψ := A.ψ_pos p hA
    unfold PilotRadialADM.lightSpeed
    field_simp
    ring_nf
    exact le_rfl

end QG.Scalar.Laboratory.NativePilotAdmission
