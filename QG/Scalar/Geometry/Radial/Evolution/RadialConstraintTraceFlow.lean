import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
import QG.Scalar.Geometry.Radial.Evolution.RadialTraceFlow

/-! Smooth positive-radius traces from the original scalar constraints. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The state contains the conformal trace, its radius derivative, and
the conformally weighted angular momentum in the original constraint. -/
def radialConstraintState (q : X → Amp) (a : X → Aux) (ψ : X → ℝ → ℝ)
    (p : X × ℝ) : ℝ × ℝ × ℝ :=
  (ψ p.1 p.2, deriv (ψ p.1) p.2, radialAngularMomentum (q p.1) (a p.1) (ψ p.1) p.2)

open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

/-- On an open family of original radial solves, the exact positive-radius
state has all joint derivatives available in the fixed-radius data. The
domain excludes the centre and conformal zeros. -/
theorem regularSolve_radialConstraintState_contDiffOn {I : Set X} (hI : IsOpen I)
    {q : X → Amp} {a : X → Aux} {ψ : X → ℝ → ℝ} (n : ℕ)
    (hSol : ∀ x ∈ I, regularSolve (q x) (a x) (ψ x) ∧
      ScalarOnly (toEnergy units (q x)) ∧ radialScalar (q x))
    (hφ : ∀ i : Axis, ContDiffOn ℝ ∞
      (fun p : X × ℝ => partialD (position (toEnergy units (q p.1)) sc) i (radialPoint p.2))
      (I ×ˢ Ioi 0))
    (hπ : ContDiffOn ℝ ∞
      (fun p : X × ℝ => velocity (toEnergy units (q p.1)) sc (radialPoint p.2)) (I ×ˢ Ioi 0))
    (hContinuous : ContinuousOn (radialConstraintState q a ψ) (I ×ˢ Ioi 0))
    (hSlice : ∀ r > (0 : ℝ), ContDiffOn ℝ n
      (fun x => radialConstraintState q a ψ (x, r)) I) :
    ContDiffOn ℝ n (radialConstraintState q a ψ) (I ×ˢ Ioi 0) ∧
      ContDiffOn ℝ n (fun p : X × ℝ => angularCurvature (q p.1) (a p.1) p.2)
        (I ×ˢ Ioi 0) := by
  let V := ℝ × ℝ × ℝ
  let K : Set (X × ℝ) := I ×ˢ Ioi 0
  let u := radialConstraintState q a ψ
  let P (p : X × ℝ) := velocity (toEnergy units (q p.1)) sc (radialPoint p.2)
  let G (i : Axis) (p : X × ℝ) :=
    partialD (position (toEnergy units (q p.1)) sc) i (radialPoint p.2)
  let O : Set (X × ℝ × V) := Prod.fst ⁻¹' I ∩
    ((fun b : X × ℝ × V => b.2.1) ⁻¹' Ioi 0 ∩
      (fun b : X × ℝ × V => b.2.2.1) ⁻¹' Ioi 0)
  let f (b : X × ℝ × V) : V :=
    (b.2.2.2.1,
      -2 * b.2.2.2.1 / b.2.1 - Real.pi * (∑ i, G i (b.1, b.2.1) ^ 2) * b.2.2.1 -
        (Real.pi * P (b.1, b.2.1) ^ 2 + 192 * Real.pi ^ 2 * b.2.2.2.2 ^ 2) /
          b.2.2.1 ^ 7,
      -3 * b.2.2.2.2 / b.2.1 - P (b.1, b.2.1) * G 0 (b.1, b.2.1) / 4)
  have hK : IsOpen K := hI.prod isOpen_Ioi
  have hO : IsOpen O := (hI.preimage continuous_fst).inter
    ((isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_Ioi.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hPos (z : X × ℝ) (hz : z ∈ K) : 0 < ψ z.1 z.2 := by
    have hr : 0 < z.2 := hz.2
    have h := ((hSol z.1 hz.1).1.2.2.1 (radialPoint z.2)).1
    simpa only [norm_radialPoint_of_pos hr] using h
  have hf : ContDiffOn ℝ ∞ f O := by
    let base (b : X × ℝ × V) : X × ℝ := (b.1, b.2.1)
    have hbase : ContDiff ℝ ∞ base := contDiff_fst.prodMk contDiff_snd.fst
    have hMap : MapsTo base O K := fun _ hb => ⟨hb.1, hb.2.1⟩
    have hP := hπ.comp hbase.contDiffOn hMap
    have hG (i : Axis) := (hφ i).comp hbase.contDiffOn hMap
    have hSum : ContDiffOn ℝ ∞ (fun b : X × ℝ × V => ∑ i, G i (base b) ^ 2) O :=
      ContDiffOn.sum (fun i _ => (hG i).pow 2)
    have hh : ContDiffOn ℝ ∞ (fun b : X × ℝ × V => b.2.2.1) O :=
      contDiff_snd.snd.fst.contDiffOn
    have hv : ContDiffOn ℝ ∞ (fun b : X × ℝ × V => b.2.2.2.1) O :=
      contDiff_snd.snd.snd.fst.contDiffOn
    have hb : ContDiffOn ℝ ∞ (fun b : X × ℝ × V => b.2.2.2.2) O :=
      contDiff_snd.snd.snd.snd.contDiffOn
    have hr : ContDiffOn ℝ ∞ (fun b : X × ℝ × V => b.2.1) O :=
      contDiff_snd.fst.contDiffOn
    have hr₀ (b : X × ℝ × V) (h : b ∈ O) : b.2.1 ≠ 0 := (show 0 < b.2.1 from h.2.1).ne'
    have hh₀ (b : X × ℝ × V) (h : b ∈ O) : b.2.2.1 ≠ 0 := (show 0 < b.2.2.1 from h.2.2).ne'
    have ha := ((((contDiffOn_const (c := -2)).mul hv).div hr hr₀).sub
      (((contDiffOn_const (c := Real.pi)).mul hSum).mul hh)).sub
      ((((contDiffOn_const (c := Real.pi)).mul (hP.pow 2)).add
        ((contDiffOn_const (c := 192 * Real.pi ^ 2)).mul (hb.pow 2))).div
        (hh.pow 7) (fun b h => pow_ne_zero _ (hh₀ b h)))
    have hc := (((contDiffOn_const (c := -3)).mul hb).div hr hr₀).sub
      ((hP.mul (hG 0)).div_const 4)
    exact hv.prodMk (ha.prodMk hc)
  have hSmooth : ContDiffOn ℝ n u K := by
    intro z hz
    have hr : 0 < z.2 := hz.2
    have hMem : (z.1, z.2, u z) ∈ O := ⟨hz.1, hz.2, hPos z hz⟩
    have hEq : ∀ᶠ p in 𝓝 z, HasDerivAt (fun r => u (p.1, r)) (f (p.1, p.2, u p)) p.2 := by
      filter_upwards [hK.mem_nhds hz] with p hp
      obtain ⟨hs, hS, hRad⟩ := hSol p.1 hp.1
      obtain ⟨h₁,h₂,h₃,_⟩ := regularSolve_positive_radius_ode hs hS hRad hp.2
      exact h₁.prodMk (h₂.prodMk h₃)
    exact (contDiffAt_of_radial_ivp hO hf hMem
      ((hContinuous z hz).continuousAt (hK.mem_nhds hz))
      ((hSlice z.2 hr).contDiffAt (hI.mem_nhds hz.1)) hEq).contDiffWithinAt
  refine ⟨hSmooth, ?_⟩
  apply (((contDiffOn_const (c := units.gamma)).mul hSmooth.snd.snd).div (hSmooth.fst.pow 2)
    (fun z hz => pow_ne_zero _ (hPos z hz).ne')).congr
  intro z hz
  obtain ⟨hs, hS, hRad⟩ := hSol z.1 hz.1
  exact (regularSolve_positive_radius_ode hs hS hRad hz.2).2.2.2

end QG.Scalar.Geometry
