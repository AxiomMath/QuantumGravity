import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackColumn
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackEven
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackFlux
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMonopole
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackOdd

/-! Physical harmonic amplitudes and their local differential equations on
the signed areal chart. One scalar index carries the entire even column. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints
open private seedMasterAnnularPiece_slices_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPiece

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

/-- Coefficients of `sp:III:char-linmetric`. For odd parity only shear and shift occur,
multiplying the symmetrized curl and the curl. -/
structure SeedMasterAmplitude where
  shear : QuotientPoint → ℝ
  scalar : QuotientPoint → ℝ
  shift : QuotientPoint → ℝ
  lapse : QuotientPoint → ℝ
  clock : QuotientPoint → ℝ

namespace SeedMasterAmplitude

def SmoothAt (v : SeedMasterAmplitude) (p : QuotientPoint) : Prop :=
  ContDiffAt ℝ ∞ v.shear p ∧ ContDiffAt ℝ ∞ v.scalar p ∧ ContDiffAt ℝ ∞ v.shift p ∧
    ContDiffAt ℝ ∞ v.lapse p ∧ ContDiffAt ℝ ∞ v.clock p

def Vanishes (v : SeedMasterAmplitude) (p : QuotientPoint) : Prop :=
  v.shear =ᶠ[𝓝 p] 0 ∧ v.scalar =ᶠ[𝓝 p] 0 ∧ v.shift =ᶠ[𝓝 p] 0 ∧
    v.lapse =ᶠ[𝓝 p] 0 ∧ v.clock =ᶠ[𝓝 p] 0

/-- The local cut read before division by the square root of ℏ. -/
def evenColumn (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (positive : Bool) (j : ModeIndex) (p : QuotientPoint) : Duo :=
  if positive = false ∧ j.degree < 2 then ![0,p.2*v.scalar p]
  else if j.degree = 0 then
    let g := monopoleG P p
    let n := seedMasterMonopoleMomentum P v.scalar v.lapse v.clock p
    ![0,p.2*v.scalar p - g*(n/g^2)]
  else
    let a := angular j
    let H := seedMasterReducedH c a v.shear v.scalar
    let n := seedMasterReducedMomentum P a v.shear v.scalar v.shift v.lapse v.clock
    seedMasterTransform P a H n p

/-- The actual shape, radial, and temporal momentum rows, with the
exceptional modes kept at their physical ranks. -/
def EvenAt (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (positive : Bool) (j : ModeIndex) (p : QuotientPoint) : Prop :=
  let a := angular j
  seedMasterReducedWaves P a v.shear v.scalar v.shift v.lapse v.clock p ∧
  if positive = false ∧ j.degree < 2 then
    v.shear = 0 ∧ v.shift = 0 ∧ v.lapse = 0 ∧ v.clock = 0
  else if j.degree = 0 then
    let n := seedMasterMonopoleMomentum P v.scalar v.lapse v.clock
    v.shear = 0 ∧ v.shift = 0 ∧ monopoleG P p ≠ 0 ∧
    radialSliceDeriv v.lapse p =
      c.gamma/2*p.2*radialSliceDeriv P.fields.φ p*radialSliceDeriv v.scalar p ∧
    radialSliceDeriv v.clock p = P.fields.k p*v.lapse p ∧
    seedMasterMonopoleDefect P (fun q => q.2*v.scalar q) n v.lapse p = 0
  else
    let H := seedMasterReducedH c a v.shear v.scalar
    let n := seedMasterReducedMomentum P a v.shear v.scalar v.shift v.lapse v.clock
    let R₀ := seedMasterReducedR v.shift v.lapse
    let M := seedHighPolarM P a p
    let B := seedHighPolarB P a p
    let G₁ := (seedHighPolarD₁ P p * B - seedHighPolarS P a p)ᵀ
    2 ≤ a ∧ IsUnit M.det ∧
    seedMasterReducedConstraints P a v.shear v.scalar v.shift v.lapse v.clock p ∧
    angularSliceDeriv n p = M *ᵥ R₀ p + monopoleD P p • (Bᵀ *ᵥ radialSliceDeriv H p) -
        seedHighPolarC₁ P a p *ᵥ H p - G₁ *ᵥ n p

def OddAt (v : SeedMasterAmplitude) (D : Diamond e b z) (a : ℝ) (p : QuotientPoint) : Prop :=
  v.scalar = 0 ∧ v.lapse = 0 ∧ v.clock = 0 ∧
  seedMasterOddDefect D a v.shear v.shift p = 0 ∧
  radialSliceDeriv (seedMasterOddQ D v.shift) p = (a-2)*p.2^2*radialSliceDeriv v.shear p ∧
  2*p.2*radialSliceDeriv (angularSliceDeriv (fun q => q.2*v.shear q)) p =
    radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv v.shear q) p -
      radialSliceDeriv (fun q => q.2^2*v.shift q) p

def oddScale (c : Constants) (a : ℝ) : ℝ :=
  -(Real.sqrt (a/(a-2)) / Real.sqrt (c.gamma*c.hbar))

/-- The same coefficients realize the normalized annular solutions and
solve the differential rows on whole neighborhoods of each graph point. -/
def Realizes (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) (s : ℝ)
    (Y : ModeIndex → QuotientPoint → ℝ) (j : ModeIndex) : Prop :=
  ∀ r ∈ Ioo 0 P.rim,
    let p₀ : QuotientPoint := (s*(P.rim-r),r)
    (∀ᶠ p in 𝓝 p₀, v.SmoothAt p ∧
      (if j.type = .odd then
        let D := P.realize hχ hz
        v.OddAt D (angular j) p ∧
        oddScale c (angular j)*seedMasterOddQ D v.shift p/p.2 = Y j p
      else v.EvenAt P positive j p ∧
        v.evenColumn P positive j p = seedMasterBackColumn c j Y p)) ∧
    (Y j =ᶠ[𝓝 p₀] 0 → Y (seedMasterMate j) =ᶠ[𝓝 p₀] 0 → v.Vanishes p₀)

/-- Reverse the orbital elimination and both constraint substitutions on
a single open neighborhood, including the physical time derivative of n. -/
theorem polar (A : SeedMasterAnnularChart P hχ hz positive s O)
    (M : SeedMasterAnnularModes P positive s O Y)
    {j : ModeIndex} (hj : j.type = .scalar) (hl : 0 < j.degree)
    (hv : positive = false → 2 ≤ j.degree) :
    ∃ v : SeedMasterAmplitude, v.Realizes P hχ hz positive s Y j := by
  let a := angular j
  let T := seedMasterBackColumn c j Y
  let H := seedMasterTiltedOrbitShape P a s P.rim T
  let n := seedMasterTiltedOrbitMomentum P a s P.rim T
  let R₀ := seedMasterTiltedOrbitRead P a s P.rim T
  let v : SeedMasterAmplitude := ⟨fun q => H q 0/(polarA c a*q.2),fun q => H q 1/q.2,
    fun q => -R₀ q 0,fun q => R₀ q 1,fun q =>
      c.gamma/2*(seedMasterReducedP₀ P q*H q 1-n q 1)-a*q.2^2*(-R₀ q 0)+P.fields.V q*R₀ q 1⟩
  obtain ⟨ha,hDet,h₀,hGraph⟩ := seedMaster_backColumn A M hj hl hv
  have hNotLow : ¬(positive = false ∧ j.degree < 2) :=
    fun h => (hv h.1).not_gt h.2
  refine ⟨v,?_⟩
  intro r hr p₀
  obtain ⟨V,hV,hp₀,hVO,hH,hn,hR,hRows,hEmpty⟩ := hGraph r hr
  have hPatch := hVO.trans A.patch
  obtain ⟨hs,hψ,hU,hℓ,hw,hX,hm,hR₀,hEq,hZero⟩ :=
    seedMasterBackEven P hχ hz ha hV hPatch hH hn hR
      (fun p hp => (hRows p hp).2.1) (fun h p _ => h₀ h p)
  have hFlux := P.seedMaster_backFlux hχ hz ha hV hPatch (fun _ hp => hDet _ (hVO hp))
    H n R₀ (hH.of_le (by simp)) (hn.of_le (by simp)) (fun p hp => (hRows p hp).1)
  refine ⟨?_,?_⟩
  · filter_upwards [hV.mem_nhds hp₀] with p hp
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ V := hV.mem_nhds hp
    have hX' : H =ᶠ[𝓝 p] seedMasterReducedH c a v.shear v.scalar :=
      hNear.mono fun _ hq => hX hq
    have hm' : n =ᶠ[𝓝 p] seedMasterReducedMomentum P a v.shear v.scalar v.shift v.lapse v.clock :=
      hNear.mono fun _ hq => hm hq
    have hR' : R₀ p = seedMasterReducedR v.shift v.lapse p := hR₀ hp
    have hXr := (seedMasterAnnularPiece_slices_congr hX').1
    have hmu := (seedMasterAnnularPiece_slices_congr hm').2
    have hF := hFlux p hp
    dsimp only at hF
    rw [hmu,hR',hXr,hX'.eq_of_nhds,hm'.eq_of_nhds] at hF
    refine ⟨⟨hs.contDiffAt hNear,hψ.contDiffAt hNear,hU.contDiffAt hNear,
      hℓ.contDiffAt hNear,hw.contDiffAt hNear⟩,?_⟩
    rw [ite_eq_right (show j.type ≠ .odd by simp [hj])]
    refine ⟨⟨(hEq p hp).2,?_⟩,?_⟩
    · rw [ite_eq_right hNotLow,ite_eq_right hl.ne']
      exact ⟨ha,hDet p (hVO hp),(hEq p hp).1,hF⟩
    · rw [evenColumn,ite_eq_right hNotLow,ite_eq_right hl.ne']
      have ht := (hRows p hp).2.2
      simp only [seedMasterTransform,seedMasterOrbit,hX hp,hm hp] at ht
      exact ht
  · intro h₁ h₂
    obtain ⟨h₃,h₄,h₅⟩ := hEmpty h₁ h₂
    exact hZero _ h₃ h₄ h₅

end SeedMasterAmplitude

end QG.Scalar.Measurements.Stations
