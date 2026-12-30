import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalBodyPacking
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalPrecutTail
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp

/-! Assemble the complementary old reads and the physical pack on one
opening. The old read is the adjoint of the original section insertion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Witness QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFeed

open QG.Canonical.BH.IdleLaw (Bodies Opening Exit Feed RecoilSpace residentCut)
open QG.Scalar.Records (swapLegs)
open private energy_eq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge
open private freeEnergy_over_mass from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {b : Radius} {p : Body.Calibration b} {P : Opening B s}

private abbrev Cut (P : Opening B s) :=
  Precut.Data x B.H s P.radial (QG.Canonical.BH.IdleLaw.stopped B s) (B.designs.design s.2.1).list

private theorem fibre_resident (D : Cut P) (v : x.H.E) : residentCut P (D.fibre v) := by
  intro n
  let u := D.oldBand v
  let y := Precut.numberCut x s u
  let E : Set ℝ := {e | |e / c.mass - QG.Canonical.BH.IdleLaw.stopped B s| ≤ r s.1 ^ (1 / 4 : ℝ)}
  let N : Set ℝ := Icc 0 (r s.1 ^ (17 / 8 : ℝ))
  have hE : MeasurableSet E := measurableSet_le
    (((continuous_id.div_const c.mass).sub continuous_const).abs.measurable) measurable_const
  have hN : MeasurableSet N := measurableSet_Icc
  filter_upwards [x.F.count N hN n u,
    x.F.particles (Prod.fst ⁻¹' E) (measurable_fst hE) n y] with k hn he
  intro hw
  have hw' : x.F.wave n (x.F.energy.P E y) k ≠ 0 := hw
  rw [x.F.totalEnergy E hE, he] at hw'
  have hk : freeTotal c.hbar k ∈ Prod.fst ⁻¹' E := by
    by_contra hk
    exact hw' (ite_eq_right hk)
  rw [ite_eq_left hk] at hw'
  change x.F.wave n (x.F.number.P N u) k ≠ 0 at hw'
  rw [hn] at hw'
  have hnk : (n : ℝ) ∈ N := by
    by_contra hh
    exact hw' (ite_eq_right hh)
  refine ⟨hnk.2, ?_⟩
  change |(freeTotal c.hbar k).1 / c.mass - _| ≤ _ at hk
  rwa [freeEnergy_over_mass] at hk

/-- The original precut enforces the resident number and true-energy
windows at almost every point of the recoil measure. -/
theorem precut_resident (D : Cut P) (U : RecoilSpace x.H) :
    ∀ᵐ q ∂volume, residentCut P (D.apply U q) := by
  filter_upwards [D.apply_ae U] with q hq
  rw [hq]
  exact fibre_resident D _

variable (S : QG.Canonical.BH.OldSource.Sections x P.frame) (D : Split x.H x.H x.H)

private def insertion (j : Fin P.orient) : Op x.H :=
  pairWith (swapLegs D) (S.pre (ket j))

private theorem insertion_inner (i j : Fin P.orient) (v w : x.H.E) :
    ⟪insertion S D i v, insertion S D j w⟫_ℂ =
      (if i = j then 1 else 0) * ⟪v, w⟫_ℂ := by
  change ⟪D.pair (S.pre (ket i)) v, D.pair (S.pre (ket j)) w⟫_ℂ = _
  rw [D.inner, S.pre.inner_map_map]
  rw [QG.Scalar.Records.ket_inner]
  by_cases h : i = j <;> simp [h]

private theorem slice_energy_le (u : x.H.E) :
    ∑ j, ‖(insertion S D j).adjoint u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let a (j : Fin P.orient) := (insertion S D j).adjoint u
  let v (j : Fin P.orient) := insertion S D j (a j)
  let y := ∑ j, v j
  let e := ∑ j, ‖a j‖ ^ 2
  have hy : ‖y‖ ^ 2 = e := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [y, sum_inner, inner_sum, v, insertion_inner, ite_mul, one_mul, zero_mul]
    simp [e, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have huy : (⟪y, u⟫_ℂ).re = e := by
    simp only [y, sum_inner, Complex.re_sum, v, ← ContinuousLinearMap.adjoint_inner_right]
    simp [e, a, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  change e ≤ _
  have hn := norm_sub_sq (𝕜 := ℂ) u y
  rw [← inner_re_symm, hy] at hn
  change ‖u - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪y, u⟫_ℂ).re + e at hn
  rw [huy] at hn
  linarith [sq_nonneg ‖u - y‖]

/-- Read the fixed old section on the original recoil field. -/
def oldRead (U : x.H.E →L[ℂ] RecoilSpace x.H) (j : Fin P.orient) :
    x.H.E →L[ℂ] RecoilSpace x.H :=
  ((insertion S D j).adjoint.compLpL 2 (volume : Measure Four)).comp U

theorem oldRead_complementary (U : x.H.E →L[ℂ] RecoilSpace x.H) (j : Fin P.orient)
    (v w : x.H.E) :
    ∀ᵐ q ∂(volume : Measure Four), ⟪w, oldRead S D U j v q⟫_ℂ =
      ⟪D.pair (S.pre (ket j)) w, U v q⟫_ℂ := by
  filter_upwards [(insertion S D j).adjoint.coeFn_compLp' (U v)] with q hq
  change ⟪w, ((insertion S D j).adjoint.compLp (U v)) q⟫_ℂ = _
  rw [hq, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- The whole old field pays the sum of the squared complementary
reads, with constant one on the original recoil measure. -/
theorem oldRead_sum_le (U : x.H.E →L[ℂ] RecoilSpace x.H) (v : x.H.E) :
    ∑ j, ‖oldRead S D U j v‖ ^ 2 ≤ ‖U v‖ ^ 2 := by
  simp_rw [energy_eq]
  rw [← integral_finsetSum Finset.univ (fun j _ =>
    (Lp.memLp (oldRead S D U j v)).integrable_norm_pow (by decide))]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ =>
    (Lp.memLp (oldRead S D U j v)).integrable_norm_pow (by decide))
    ((Lp.memLp (U v)).integrable_norm_pow (by decide))
  have h : ∀ᵐ q ∂(volume : Measure Four), ∀ j : Fin P.orient,
      oldRead S D U j v q = (insertion S D j).adjoint (U v q) :=
    ae_all_iff.mpr fun j => (insertion S D j).adjoint.coeFn_compLp' (U v)
  filter_upwards [h] with q hq
  simp_rw [hq]
  exact slice_energy_le S D (U v q)

/-- Install the original body packing and the canonical recoil
transform on the same opening, old field and physical exit. -/
def feed (W : Bodies p P)
    (A : PartnerEntry.Admission P.axes S)
    (Partner : PartnerBody.Data x p P.d P.partnerFrame W.τ W.C W.axis W.large)
    (E : Exit P) (C : Cut P) (U : x.H.E →L[ℂ] RecoilSpace x.H) (hU : ‖U‖ ≤ 1) :
    Feed p P where
  bodies := W
  sections := S
  admission := A
  partner := Partner
  recoil := RecoilTransform.canonical x.H
  E := E
  precut := C
  whole := U
  divide := D
  old := oldRead S D U
  complementary := oldRead_complementary S D U
  frozen j v := precut_resident C _
  switch v := (oldRead_sum_le S D U v).trans (pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [one_mul] using U.le_of_opNorm_le hU v) 2)
  stored := PhysicalBodyPacking.stored W Partner
  pack := PhysicalBodyPacking.pack W
  permitted := PhysicalBodyPacking.permitted W
  before z v := PhysicalPostCut.beforeCut_spec x s W.C z.amount v
  vacant a m j v hm := PhysicalPostCut.beforeCut_vacant x s W.C hm v
  cuts := PhysicalBodyPacking.pack_cuts W
  high := PhysicalBodyPacking.stored_high W Partner
  level := PhysicalBodyPacking.pack_level W

end QG.Scalar.Microscopic.PhysicalFeed
