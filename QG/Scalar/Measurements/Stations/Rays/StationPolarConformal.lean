import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoupledPair
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterFormal
import QG.Scalar.Measurements.Stations.Rays.StationPolarAxis
import QG.Scalar.Measurements.Stations.Rays.StationPolarBounds
import QG.Scalar.Measurements.Stations.Rays.StationPolarReparam
import QG.Scalar.Measurements.Stations.Rays.StationPolarSwitch

/-! The physical polar equation and its skew part in the same conformal chart. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def stationPolarConnection (P : SeedDiamondRawInputs e z τ b)
    (Q : QuotientPoint → QuotientPoint) (a : ℝ) (p : QuotientPoint) : Block2 :=
  stationPolarRho Q p • seedMasterPolarConnection P a (Q p)

def stationPolarPotential (P : SeedDiamondRawInputs e z τ b)
    (Q : QuotientPoint → QuotientPoint) (a : ℝ) (p : QuotientPoint) : Block2 :=
  (-(stationPolarRho Q p * stationPolarKappa Q p)) • seedMasterPolarPotential P a (Q p)

variable {P : SeedDiamondRawInputs e z τ b} {d t : ℝ}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}

/-- Both null rates are determined by the chart. The outgoing rate is
constant in the incoming direction, including at the cap. -/
theorem StationProbeChart.nullRates (h : StationProbeChart P d t Q u v)
    {p : QuotientPoint} (ht : t ≤ p.1) (hd : p.1+p.2 ≤ d) (hr : 0 < p.2) :
    let ρ := stationPolarRho Q
    let κ := stationPolarKappa Q p
    ContDiffAt ℝ 2 Q p ∧ Q p ∈ P.U ×ˢ (P.S ∩ Ioi 0) ∧
      DifferentiableAt ℝ (fun q => P.fields.V q / q.2) (Q p) ∧
      DifferentiableAt ℝ ρ p ∧ fderiv ℝ ρ p (1,-1) = 0 ∧
      (∀ᶠ q in 𝓝 p, fderiv ℝ Q q (1,1) = (-2*ρ q, ρ q * (P.fields.V (Q q)/(Q q).2))) ∧
      fderiv ℝ Q p (1,-1) = (0,-κ) ∧
      (1+p.2^2*u p)/p.2^2 = ρ p * κ * P.fields.k (Q p) / (Q p).2^2 := by
  intro ρ κ
  obtain ⟨hQ,ha,hPos,R,K,hR,hConst,hOut,hIn,hAngular,_⟩ := h.interior p ht hd hr
  have hρ : ρ =ᶠ[𝓝 p] R := by
    filter_upwards [hOut] with q hq
    change -(fderiv ℝ Q q (1,1)).1/2 = R q
    rw [hq]
    ring
  have hκ : κ = K := by
    change -(fderiv ℝ Q p (1,-1)).2 = K
    rw [hIn]
    simp
  have hV := P.fields.smooth.2.1.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)
  refine ⟨hQ,⟨ha.1,ha.2,hPos⟩,?_,hR.congr_of_eventuallyEq hρ,?_,?_,?_,?_⟩
  · exact (hV.div contDiffAt_snd hPos.ne').differentiableAt (by simp)
  · rw [hρ.fderiv_eq,hConst]
  · filter_upwards [hOut,hρ] with q hq hEq
    rw [hEq,hq]
  · rw [hκ,hIn]
  · rw [hρ.eq_of_nhds,hκ,hAngular]

/-- Pulling back the signed radial identity gives the tangential derivative
of the actual conformal connection. -/
theorem StationProbeChart.polarSymmetry (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 2 < a)
    {p : QuotientPoint} (ht : t ≤ p.1) (hd : p.1+p.2 ≤ d) (hr : 0 < p.2) :
    let A := stationPolarConnection P Q a
    let V := stationPolarPotential P Q a
    DifferentiableAt ℝ A p ∧ (A p)ᵀ = -A p ∧
      V p - (V p)ᵀ = (2:ℝ) • fderiv ℝ A p (-1,1) := by
  intro A V
  obtain ⟨hQ,hPatch,_,hρ,hConst,_,hIn,_⟩ := h.nullRates ht hd hr
  obtain ⟨hB,hSkew,hZ⟩ := P.seedMaster_formal hχ hz ha (p := Q p) hPatch
  let ρ := stationPolarRho Q
  let κ := stationPolarKappa Q p
  let B := seedMasterPolarConnection P a
  have hD := hQ.differentiableAt two_ne_zero
  have hComp : DifferentiableAt ℝ (B ∘ Q) p := hB.comp p hD
  refine ⟨hρ.smul hComp,?_,?_⟩
  · change (ρ p • B (Q p))ᵀ = -(ρ p • B (Q p))
    rw [transpose_smul,show (B (Q p))ᵀ = -B (Q p) from hSkew,smul_neg]
  have hDir : ((-1,1) : QuotientPoint) = -(1,-1) := by ext <;> norm_num
  have hMul : -((0,-κ) : QuotientPoint) = κ • ((0,1) : QuotientPoint) := by
    ext <;> simp
  have hTang : fderiv ℝ A p (-1,1) = (ρ p * κ) • fderiv ℝ B (Q p) (0,1) := by
    have hProd := congrArg (fun L : QuotientPoint →L[ℝ] Block2 => L (-1,1))
      (hρ.hasFDerivAt.smul hComp.hasFDerivAt).fderiv
    have hZero : fderiv ℝ (stationPolarRho Q) p (-1,1) = 0 := by
      rw [hDir,map_neg,hConst,neg_zero]
    have hRate : fderiv ℝ Q p (-1,1) = κ • ((0,1) : QuotientPoint) := by
      rw [hDir,map_neg,hIn]
      exact hMul
    refine hProd.trans ?_
    change ρ p • fderiv ℝ (B ∘ Q) p (-1,1) +
      fderiv ℝ (stationPolarRho Q) p (-1,1) • B (Q p) = _
    have hB' : DifferentiableAt ℝ B (Q p) := hB
    have chain : fderiv ℝ (B ∘ Q) p (-1,1) = fderiv ℝ B (Q p) (fderiv ℝ Q p (-1,1)) :=
      DFunLike.congr_fun (fderiv_comp p hB' hD) _
    rw [hZero,zero_smul,add_zero,chain,hRate,map_smul,smul_smul]
  rw [hTang]
  unfold V stationPolarPotential
  rw [transpose_smul,← smul_sub,hZ,smul_smul,smul_smul]
  dsimp only [ρ,κ,B]
  congr 1
  ring

private theorem polarOperator_congr {p : QuotientPoint} {Y T : QuotientPoint → Duo}
    (A Z : QuotientPoint → Block2) (h : Y =ᶠ[𝓝 p] T) :
    stationPolarOperator A Z Y p = stationPolarOperator A Z T p := by
  have hD (w : QuotientPoint) :
      (fun q => fderiv ℝ Y q w) =ᶠ[𝓝 p] fun q => fderiv ℝ T q w :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ hq => DFunLike.congr_fun hq w
  unfold stationPolarOperator
  dsimp only
  rw [h.eq_of_nhds,h.fderiv_eq,(hD (1,0)).fderiv_eq,(hD (0,1)).fderiv_eq]

/-- One regular representative has both physical components, the signed affine
read, and the exact canonical source for every twice differentiable time switch. -/
theorem StationProbeChart.polarWave (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics)
        {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
        let j := seedMasterHighPair hl m
        let T := fun q i => V.wave positive H (j i) q
        let a := (l:ℝ)*(l+1)
        let B := stationPolarConnection P Q a
        let Z := stationPolarPotential P Q a
        (∀ i r, r ∈ Ioc 0 D.rim → V.read H (j i) (D.affine r) = T (0,r) i) ∧
        ∃ Y : QuotientPoint → Duo,
          (∀ s ∈ Icc t d, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) ∧
          ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
            Y =ᶠ[𝓝 p] T ∘ Q ∧ ContDiffAt ℝ 2 Y p ∧ stationPolarOperator B Z Y p = 0 ∧
            ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f p.1 →
              stationPolarOperator B Z (fun q => f q.1 • Y q) p =
                (2 * deriv f p.1) • facePolarMomentum (B p) (Y p) (fderiv ℝ Y p (1,0)) +
                  deriv (deriv f) p.1 • Y p := by
  intro D J R A hR hA V positive H l hl m j T a B Z
  obtain ⟨hRead,hPair⟩ := P.seedMaster_coupledPair hχ hz hR hA V positive H hl m
  obtain ⟨Y,hAxis,hY⟩ := h.polarAxis hχ hz hR hA V positive H hl m
  refine ⟨hRead,Y,hAxis,?_⟩
  intro p ht hd hr
  obtain ⟨hQ,hPatch,hSpeed,hρ,hConst,hOut,hIn,_⟩ := h.nullRates ht hd hr
  obtain ⟨hT,hEq⟩ := hPair (Q p) hPatch
  have he : Y =ᶠ[𝓝 p] T ∘ Q := hY p ht hd hr
  have hC : ContDiffAt ℝ 2 Y p := (hT.comp p hQ).congr_of_eventuallyEq he
  have hWave : stationPolarOperator B Z Y p = 0 := by
    rw [polarOperator_congr B Z he]
    exact stationPolarReparam (T := T) (d := monopoleD P) hQ hT hSpeed hρ hConst hOut hIn hEq
  refine ⟨he,hC,hWave,?_⟩
  intro f hf
  rw [stationPolarSwitch B Z hC hf,hWave,smul_zero,zero_add]

end QG.Scalar.Measurements.Stations
