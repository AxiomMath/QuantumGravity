import QG.Scalar.Measurements.Stations.Optics.StationOpticalWide
import QG.Scalar.Measurements.Stations.Optics.StationOpticalProbe

/-! The wide optical slice gives the physical odd probe chart on the whole cone. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

theorem StationOpticalSlice.probe {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    {b : ℝ} {D : Canonical.Null.Diamond e b z} (S : FacePastSphericalFields D)
    (hSlab : D.slab = Ioo (-τ) τ) {d t : ℝ} (hd : 0 < d) (ht : t ≤ 0) (he : d-t < ε)
    {u w : QuotientPoint → ℝ} :
    let r := fun p => singletonPsi e z (F p)^2*(F p).2
    let Q := fun p : QuotientPoint => (A.K (p.1+p.2)-A.K d,r p)
    (∀ p ∈ stationOpticalSquare ε, 0 < p.2 →
      let E := singletonLapse e z (F p)^2 * (fderiv ℝ F p (1,1)).1 * (fderiv ℝ F p (1,-1)).1
      let L := fderiv ℝ r p
      (1+p.2^2*u p)/p.2^2 = E/(r p)^2 ∧
      w p = -(3*(E+L (1,1)*L (1,-1))/(r p)^2)) →
    ∃ P : SeedDiamondRawInputs e z τ d, P.q = A.raw d ∧ StationProbeChart P d t Q u w := by
  intro r Q hPotential
  have hd' : d ∈ Ioo 0 ε := ⟨hd, by linarith⟩
  obtain ⟨P,hq,hRecover⟩ := A.wide hχ hz hReg hd'
  have hIn (p : QuotientPoint) (hDate : t ≤ p.1) (hCut : p.1+p.2 ≤ d) (hRadius : 0 ≤ p.2) :
      p ∈ stationOpticalSquare ε :=
    ⟨⟨by linarith,by linarith⟩,⟨(neg_lt_zero.mpr A.width).trans_le hRadius,by linarith⟩⟩
  have hDate (p : QuotientPoint) (hp : p ∈ stationOpticalSquare ε) :
      (F p).1 ∈ Ioo (-τ) τ := A.date _ (A.image p hp)
  have hψ := (seedRaw_regularFields (e := e) hχ hz hReg).1
  have hr : ContDiffOn ℝ ∞ r (stationOpticalSquare ε) :=
    ((hψ.comp A.smooth (fun p hp => ⟨hDate p hp,mem_univ _⟩)).pow 2).mul A.smooth.snd
  have hAxis (s : ℝ) (hs : (s,0) ∈ stationOpticalSquare ε) : r (s,0) = 0 := by
    have hReflect : (F (s,0)).2 = -(F (s,0)).2 := by
      simpa only [neg_zero] using congrArg Prod.snd (A.reflect (s,0) hs)
    have hZero : (F (s,0)).2 = 0 := by linarith
    simp only [r,hZero,mul_zero]
  refine ⟨P,hq,stationOpticalProbe (l := A.K d) S (isOpen_Ioo.prod isOpen_Ioo) hIn A.smooth
    hr A.speed hAxis hRecover ?_⟩
  intro p hp hPos
  have hSource := A.image p hp
  have hRad := A.radius p hp hPos
  have hAreal : 0 < r p := mul_pos (sq_pos_of_pos (A.pos _ hSource).1) hRad
  obtain ⟨_,_,hOut,hInc⟩ := A.jets p hp
  obtain ⟨hAngular,hMass⟩ := hPotential p hp hPos
  exact ⟨hSlab ▸ hDate p hp,hRad,hAreal,hOut,hInc,hAngular,hMass⟩

end QG.Scalar.Measurements.Stations
