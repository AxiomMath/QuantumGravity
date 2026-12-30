import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiShift

/-! Open physical ray images and their two strict tilted sides. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The physical spacetime points with unit angular direction over a quotient region. -/
def seedMasterRayImage (P : SeedDiamondRawInputs e z τ b) (O : Set QuotientPoint) : Set Four :=
  {y | ∃ p ∈ O, ∃ n : Space3, ‖n‖ = 1 ∧ y = radialMap P.q p n}

def seedMasterFutureSide (P : SeedDiamondRawInputs e z τ b) (s : ℝ)
    (O : Set QuotientPoint) : Set QuotientPoint :=
  O ∩ {p | p.1 < s * (P.rim - p.2)}

def seedMasterPastSide (P : SeedDiamondRawInputs e z τ b) (s : ℝ)
    (O : Set QuotientPoint) : Set QuotientPoint :=
  O ∩ {p | s * (P.rim - p.2) < p.1}

theorem seedMasterFutureSide_open (P : SeedDiamondRawInputs e z τ b) (s : ℝ)
    {O : Set QuotientPoint} (hO : IsOpen O) : IsOpen (seedMasterFutureSide P s O) :=
  hO.inter (isOpen_lt continuous_fst (continuous_const.mul (continuous_const.sub continuous_snd)))

theorem seedMasterPastSide_open (P : SeedDiamondRawInputs e z τ b) (s : ℝ)
    {O : Set QuotientPoint} (hO : IsOpen O) : IsOpen (seedMasterPastSide P s O) :=
  hO.inter (isOpen_lt (continuous_const.mul (continuous_const.sub continuous_snd)) continuous_fst)

private theorem seedMaster_patch_chart (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) :
    a ∈ P.U ×ˢ P.S ∧ 0 < a.2 := by
  have ha' : a ∈ P.U ×ˢ (P.S ∩ Ioi 0) := ha
  exact ⟨⟨ha'.1, ha'.2.1⟩, ha'.2.2⟩

/-- An open positive-radius quotient region has an open physical ray image. -/
theorem seedMasterRayImage_open (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {O : Set QuotientPoint}
    (hO : IsOpen O) (hpatch : O ⊆ (P.realize hχ hz).patch) :
    IsOpen (seedMasterRayImage P O) := by
  have hImage : IsOpen (P.q '' O) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨hSub, hr⟩ := seedMaster_patch_chart P hχ hz (hpatch ha)
    have hq := P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hSub)
    let E : QuotientPoint ≃L[ℝ] QuotientPoint :=
      (LinearEquiv.ofBijective (fderiv ℝ P.q a).toLinearMap
        (P.bondiChart_bijective_derivative hSub hr)).toContinuousLinearEquiv
    have hD : HasFDerivAt P.q (E : QuotientPoint →L[ℝ] QuotientPoint) a :=
      (hq.differentiableAt (by simp)).hasFDerivAt
    let H := hq.toOpenPartialHomeomorph P.q hD (by simp)
    have hTar : P.q a ∈ H.target := hq.image_mem_toOpenPartialHomeomorph_target hD (by simp)
    have hInv : H.symm (P.q a) = a := hq.localInverse_apply_image hD (by simp)
    have hH : ContDiffAt ℝ ∞ H.symm (P.q a) := hq.to_localInverse hD (by simp)
    filter_upwards [hH.continuousAt.preimage_mem_nhds (hO.mem_nhds (hInv.symm ▸ ha)),
      H.open_target.mem_nhds hTar] with p hp hpH
    exact ⟨H.symm p,hp,H.right_inv hpH⟩
  have hPos (a : QuotientPoint) (ha : a ∈ O) : 0 < (P.q a).2 := by
    obtain ⟨hSub, hr⟩ := seedMaster_patch_chart P hχ hz (hpatch ha)
    exact (P.fields.orientation a hSub hr).1
  have hEq : seedMasterRayImage P O =
      (fun p : Four => (p.1,‖p.2‖)) ⁻¹' (P.q '' O) := by
    ext p
    constructor
    · rintro ⟨a,ha,n,hn,rfl⟩
      exact ⟨a,ha,by simp [radialMap,norm_smul,abs_of_pos (hPos a ha),hn]⟩
    · rintro ⟨a,ha,hq⟩
      change P.q a = (p.1,‖p.2‖) at hq
      have hRadius : (P.q a).2 = ‖p.2‖ := congrArg Prod.snd hq
      have hr : 0 < ‖p.2‖ := hRadius ▸ hPos a ha
      refine ⟨a,ha,‖p.2‖⁻¹ • p.2,?_,?_⟩
      · simp [norm_smul,hr.ne']
      · simp [radialMap,hq,smul_smul,hr.ne']
  rw [hEq]
  exact hImage.preimage (continuous_fst.prodMk continuous_snd.norm)

/-- Strict opposite sides of the graph remain disjoint after the ray map. -/
theorem seedMasterRayImage_strictSides_disjoint (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (s : ℝ) {O : Set QuotientPoint}
    (hpatch : O ⊆ (P.realize hχ hz).patch) :
    Disjoint (seedMasterRayImage P (seedMasterFutureSide P s O))
      (seedMasterRayImage P (seedMasterPastSide P s O)) := by
  refine Set.disjoint_left.mpr ?_
  rintro y ⟨p,hp,n,hn,hyn⟩ ⟨q,hq,m,hm,hym⟩
  obtain ⟨hpChart,hpr⟩ := seedMaster_patch_chart P hχ hz (hpatch hp.1)
  obtain ⟨hqChart,hqr⟩ := seedMaster_patch_chart P hχ hz (hpatch hq.1)
  have hnRead : P.bondiReadPoint y = (p,n) := hyn ▸ P.bondiReadPoint_eq hpChart hpr hn
  have hmRead : P.bondiReadPoint y = (q,m) := hym ▸ P.bondiReadPoint_eq hqChart hqr hm
  have he := congrArg Prod.fst (hnRead.symm.trans hmRead)
  change p = q at he
  subst q
  have hLt : p.1 < s * (P.rim - p.2) := hp.2
  have hGt : s * (P.rim - p.2) < p.1 := hq.2
  exact lt_asymm hLt hGt

end QG.Scalar.Measurements.Stations
