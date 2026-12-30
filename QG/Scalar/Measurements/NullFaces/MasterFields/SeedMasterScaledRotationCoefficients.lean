import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisScalar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDet

/-! Smooth signed coefficients of the polar system in inverse angular parameter. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private SeedDiamondRawInputs.seedMaster_firstFactor
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisScalar
open private seedMaster_V_bounds from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDet

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The smooth normalization whose value at q = 1/a is a/A. -/
def seedMasterScaledB (_E : SeedDiamondRawInputs e z τ b)
    (a : ℝ × QuotientPoint) : ℝ :=
  Real.sqrt (c.gamma / (1 - 2*a.1))

def seedMasterScaledTheta (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ × QuotientPoint) : ℝ :=
  seedMasterScaledB E a * a.2.2 * radialSliceDeriv E.fields.φ a.2 / 2

def seedMasterScaledZFactor (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ × QuotientPoint) : ℝ :=
  seedMasterScaledB E a * a.2.2 * angularSliceDeriv E.fields.φ a.2

def seedMasterScaledZ (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ × QuotientPoint) : ℝ :=
  a.1 * seedMasterScaledZFactor E a

def seedMasterScaledW (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : ℝ :=
  E.fields.k a.2 + a.1 * (3*(E.fields.k a.2 - D a.2) +
    c.gamma * D a.2 * a.2.2^2 * (radialSliceDeriv E.fields.φ a.2)^2 / 4) / (1 - 2*a.1)

def seedMasterScaledPivot (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : ℝ :=
  seedMasterScaledW E D a - seedMasterScaledTheta E a * seedMasterScaledZ E a

def seedMasterScaledDet (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : ℝ :=
  (seedMasterScaledPivot E D a)^2 + (seedMasterScaledZ E a)^2

/-- The signed smooth speed agrees with V/r and retains the order
bounds of the positive-radius fields at every vertex. -/
theorem SeedDiamondRawInputs.seedMaster_scaledSpeed (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ D : QuotientPoint → ℝ, ContDiffOn ℝ ∞ D (E.U ×ˢ E.S) ∧
      (∀ p ∈ E.U ×ˢ E.S, E.fields.V p = p.2 * D p) ∧
      (∀ u ∈ E.U, D (u,0) = 1) ∧
      ∀ p ∈ E.U ×ˢ E.S, 0 ≤ p.2 → 0 < D p ∧ D p ≤ E.fields.k p := by
  obtain ⟨D,hD,hVeq⟩ := SeedDiamondRawInputs.seedMaster_firstFactor E (F := E.fields.V)
    (contDiffOn_infty.mp E.fields.smooth.2.1) (fun u hu => (E.fields.vertex u hu).2.2.2.2)
  have hVert (u : ℝ) (hu : u ∈ E.U) : D (u,0) = 1 := by
    have hZero : (0 : ℝ) ∈ E.S := E.arc ⟨le_rfl,E.rim_pos.le⟩
    have hp : (u,0) ∈ E.U ×ˢ E.S := ⟨hu,hZero⟩
    have hNear := (E.open_u.prod E.open_s).mem_nhds hp
    have hLine : ContDiff ℝ ∞ (fun r : ℝ => (u,r)) := contDiff_const.prodMk contDiff_id
    have hV := (E.fields.smooth.2.1.contDiffAt hNear).comp 0 hLine.contDiffAt
    have hk := (E.fields.smooth.1.contDiffAt hNear).comp 0 hLine.contDiffAt
    have hDGerm : (fun r => E.fields.V (u,r)) =ᶠ[𝓝 (0 : ℝ)] fun r => r * D (u,r) :=
      (E.open_s.eventually_mem hZero).mono fun r hr => hVeq (u,r) ⟨hu,hr⟩
    have hD' : DifferentiableAt ℝ (fun r => D (u,r)) 0 :=
      (hD _ hp 1).differentiableAt_one.comp 0
        (differentiableAt_const u |>.prodMk differentiableAt_id)
    have hDeriv : deriv (fun r => E.fields.V (u,r)) 0 = D (u,0) := by
      rw [hDGerm.deriv_eq,((hasDerivAt_id' (0 : ℝ)).fun_mul hD'.hasDerivAt).deriv]
      simp
    have hEinstein : deriv (fun r => E.fields.V (u,r)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun r => E.fields.k (u,r) := by
      filter_upwards [Ioo_mem_nhdsGT E.rim_pos] with r hr
      exact (E.fields.radialEinstein (u,r) ⟨hu,E.arc ⟨hr.1.le,hr.2.le⟩⟩ hr.1).deriv
    have hVLim := (hV.derivWithin (m := 1) (by simp)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hkLim := hk.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [← hDeriv]
    exact (tendsto_nhds_unique hVLim (hkLim.congr' hEinstein.symm)).trans
      (E.fields.vertex u hu).2.2.2.1
  refine ⟨D,contDiffOn_infty.mpr (fun m p hp => (hD p hp m).contDiffWithinAt),hVeq,hVert,?_⟩
  rintro ⟨u,r⟩ hp hr
  rcases hr.eq_or_lt with h | h
  · change 0 = r at h
    subst r
    rw [hVert u hp.1,(E.fields.vertex u hp.1).2.2.2.1]
    exact ⟨zero_lt_one,le_rfl⟩
  · obtain ⟨hPos,hLe⟩ := seedMaster_V_bounds E hχ hz hp h
    rw [hVeq _ hp] at hPos hLe
    exact ⟨(mul_pos_iff_of_pos_left h).mp hPos,le_of_mul_le_mul_left hLe h⟩

/-- Smoothness of the literal normalized entries on the open set q < 1/2. -/
theorem SeedDiamondRawInputs.seedMaster_scaledCoefficients_contDiffOn
    (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (hD : ContDiffOn ℝ ∞ D (E.U ×ˢ E.S)) :
    let P := Iio (1/2 : ℝ) ×ˢ (E.U ×ˢ E.S)
    ContDiffOn ℝ ∞ (seedMasterScaledB E) P ∧
      ContDiffOn ℝ ∞ (seedMasterScaledTheta E) P ∧
      ContDiffOn ℝ ∞ (seedMasterScaledZFactor E) P ∧
      ContDiffOn ℝ ∞ (seedMasterScaledZ E) P ∧
      ContDiffOn ℝ ∞ (seedMasterScaledW E D) P ∧
      ContDiffOn ℝ ∞ (seedMasterScaledPivot E D) P ∧
      ContDiffOn ℝ ∞ (seedMasterScaledDet E D) P := by
  intro P
  have hProj : MapsTo Prod.snd P (E.U ×ˢ E.S) := fun _ ha => ha.2
  have hDen : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => 1 - 2*a.1) P :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)
  have hDenPos (a : ℝ × QuotientPoint) (ha : a ∈ P) : 0 < 1 - 2*a.1 := by
    have hq : a.1 < 1/2 := ha.1
    linarith
  have hb : ContDiffOn ℝ ∞ (seedMasterScaledB E) P := by
    apply (contDiffOn_const.div hDen (fun a ha => (hDenPos a ha).ne')).sqrt
    exact fun a ha => div_ne_zero (QG.Geometry.gamma_pos c).ne' (hDenPos a ha).ne'
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2
  have hu := hφu.comp contDiffOn_snd hProj
  have hr := hφr.comp contDiffOn_snd hProj
  have hRadius : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => a.2.2) P := contDiffOn_snd.snd
  have hk := E.fields.smooth.1.comp contDiffOn_snd hProj
  have hD' := hD.comp contDiffOn_snd hProj
  have hθ : ContDiffOn ℝ ∞ (seedMasterScaledTheta E) P := ((hb.mul hRadius).mul hr).div_const 2
  have hζ : ContDiffOn ℝ ∞ (seedMasterScaledZFactor E) P := (hb.mul hRadius).mul hu
  have hZ : ContDiffOn ℝ ∞ (seedMasterScaledZ E) P := contDiffOn_fst.mul hζ
  have hW : ContDiffOn ℝ ∞ (seedMasterScaledW E D) P :=
    hk.add ((contDiffOn_fst.mul ((contDiffOn_const.mul (hk.sub hD')).add
      ((((contDiffOn_const.mul hD').mul (hRadius.pow 2)).mul (hr.pow 2)).div_const 4))).div
      hDen (fun a ha => (hDenPos a ha).ne'))
  have hd : ContDiffOn ℝ ∞ (seedMasterScaledPivot E D) P := hW.sub (hθ.mul hZ)
  exact ⟨hb,hθ,hζ,hZ,hW,hd,(hd.pow 2).add (hZ.pow 2)⟩

/-- Positivity includes both q = 0 and the vertex of every signed leaf. -/
theorem SeedDiamondRawInputs.seedMaster_scaledDet_pos (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {a : ℝ × QuotientPoint} (hp : a.2 ∈ E.U ×ˢ E.S)
    (hq₀ : 0 ≤ a.1) (hq : a.1 < 1/2)
    (hD₀ : 0 ≤ D a.2) (hDk : D a.2 ≤ E.fields.k a.2) :
    0 < seedMasterScaledDet E D a := by
  have hDen : 0 < 1 - 2*a.1 := by linarith
  have hk := E.fields.k_pos a.2 hp
  have hW : 0 < seedMasterScaledW E D a := by
    apply add_pos_of_pos_of_nonneg hk
    apply div_nonneg _ hDen.le
    exact mul_nonneg hq₀ (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hDk))
      (by positivity [QG.Geometry.gamma_pos c]))
  by_cases hZ : seedMasterScaledZ E a = 0
  · simpa [seedMasterScaledDet,seedMasterScaledPivot,hZ] using pow_pos hW 2
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hZ)

end QG.Scalar.Laboratory
