import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorLogicalResidence
import Mathlib.Analysis.Normed.Module.Normalize

/-! On the fixed placed logical basis, the coherent angular rows
carry their actual squared coefficients in the Haar residence test. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ENNReal ComplexConjugate Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroEffect StationaryFirstZeroTrace StationaryFirstZeroSelection
open private U Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private jointInitial jointInitial_norm_sq mem_initial_joint ordinary_loss_form
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D} {initial : ℕ}
  (root : UpperLevel (d := d) initial)

/-- The augmented entrance with its original angular labels and
vacuum in the timed field. -/
def placedInitial (z : D.Index → Fin (dimension d root.val) → ℂ) :
    (Body (x := x) (d := d) (D := D)).E :=
  jointInitial (x := x) root z

private abbrev Microscopic := EuclideanSpace ℂ (Fin (dimension d root.val))

private def standardDirection : Microscopic root :=
  EuclideanSpace.single ⟨0, dimension_pos d root.val⟩ 1

private theorem standardDirection_norm : ‖standardDirection root‖ = 1 := by
  simp [standardDirection, EuclideanSpace.single, PiLp.norm_single]

private def unitDirection (z : Microscopic root) : Microscopic root :=
  if z = 0 then standardDirection root else NormedSpace.normalize z

private theorem unitDirection_norm (z : Microscopic root) : ‖unitDirection root z‖ = 1 := by
  by_cases hz : z = 0
  · simpa only [unitDirection, ite_eq_left hz] using standardDirection_norm root
  · rw [unitDirection, ite_eq_right hz]
    exact NormedSpace.norm_normalize_eq_one_iff.mpr hz

private theorem norm_smul_unitDirection (z : Microscopic root) :
    ‖z‖ • unitDirection root z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitDirection, ite_eq_right hz, NormedSpace.norm_smul_normalize]

variable {ι : Type}

/-- Test each nonzero physical row as a unit vector. A zero row has
zero weight in the resulting trace allowance. The extra direction
lets the same menu also apply to an empty logical basis. -/
def placedResidenceDirections
    (coeff : ι → D.Index → Fin (dimension d root.val) → ℂ) :
    Option (ι × D.Index) → Microscopic root
  | none => standardDirection root
  | some p => unitDirection root (WithLp.toLp 2 (coeff p.1 p.2))

theorem placedResidenceDirections_norm
    (coeff : ι → D.Index → Fin (dimension d root.val) → ℂ)
    (j : Option (ι × D.Index)) : ‖placedResidenceDirections root coeff j‖ = 1 := by
  cases j with
  | none => exact standardDirection_norm root
  | some p => exact unitDirection_norm root _

private theorem quadratic_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (v : Fin n → ℂ) :
    (dotProduct (star ((a : ℂ) • v)) (M *ᵥ ((a : ℂ) • v))).re =
      a ^ 2 * (dotProduct (star v) (M *ᵥ v)).re := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, pow_two]

variable [Fintype ι]

variable (G G' : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))
  (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

private abbrev MenuDim (j : J) := dimension d j.val

omit [Fintype ι] in
/-- Every vector in the original entrance span has coherent coefficients
at its original body coordinates and angular labels. -/
theorem exists_placedInitial {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ PartnerComparison.initial (data G' A K E hmargin decay) root.val) :
    ∃ coeff, placedInitial (x := x) root coeff = v :=
  mem_initial_joint G' A K E hmargin decay root v hv

/-- The passing coherent row test pays the placed logical trace
with just one unit of weight per logical basis vector. -/
theorem placedTrace_le_of_logicalMenuError
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {L : Hilbert} (e : OrthonormalBasis ι ℂ L.E) (place : Iso L (Body (x := x) (d := d) (D := D)))
    (coeff : ι → D.Index → Fin (dimension d root.val) → ℂ)
    (hcoeff : ∀ i, placedInitial (x := x) root (coeff i) = place (e i))
    (z : MixerTuple (MenuDim (d := d) J)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t : ℝ} (hpass : logicalMenuError x H A root (F := F) G E J hJ
      (placedResidenceDirections root coeff) z ≤ t) :
    (∑ i, ∑ n ∈ Finset.range (root.val + 1),
      ‖firstUpperZero G' A K E hmargin decay (place (e i)) n‖ ^ 2) ≤
      (Fintype.card ι : ℝ) * t := by
  let M := effect x H G' A F E root.val (root.val + 1)
  simp only [placedInitial] at hcoeff
  calc
    _ ≤ ∑ i : ι, t := by
      apply Finset.sum_le_sum
      intro i _
      simp_rw [← hcoeff i, jointInitial_firstUpperZero_norm_sq G' A K E hmargin decay root hsep hroot]
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ a : D.Index, (∑ j, ‖coeff i a j‖ ^ 2) * t := by
          apply Finset.sum_le_sum
          intro a _
          let v : Microscopic root := WithLp.toLp 2 (coeff i a)
          let w := unitDirection root v
          have he : (‖v‖ : ℂ) • WithLp.ofLp w = coeff i a :=
            congrArg WithLp.ofLp (norm_smul_unitDirection root v)
          have hnorm : ‖v‖ ^ 2 = ∑ j, ‖coeff i a j‖ ^ 2 :=
            EuclideanSpace.norm_sq_eq v
          have hw := logicalEffect_le_of_menuError x H A root G E J hJ hsep
            (placedResidenceDirections root coeff) z G' hmix hpass (some (i,a))
          change (dotProduct (star (WithLp.ofLp w)) (M *ᵥ WithLp.ofLp w)).re ≤ t at hw
          rw [← ordinary_loss_form G' A E root, ← hnorm]
          change (dotProduct (star (coeff i a)) (M *ᵥ coeff i a)).re ≤ ‖v‖ ^ 2 * t
          rw [← he, quadratic_smul]
          exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
        _ = t := by
          rw [← Finset.sum_mul, ← jointInitial_norm_sq (x := x) root hroot, hcoeff i, place.norm_map,
            e.orthonormal.norm_eq_one i]
          simp
    _ = _ := by simp

/-- The same passing menu bounds the whole placed logical unit ball
after the terminal delay, with the original finite reflection rate. -/
theorem residual_of_logicalMenuError
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {L : Hilbert} (e : OrthonormalBasis ι ℂ L.E) (place : Iso L (Body (x := x) (d := d) (D := D)))
    (coeff : ι → D.Index → Fin (dimension d root.val) → ℂ)
    (hcoeff : ∀ i, placedInitial (x := x) root (coeff i) = place (e i))
    (z : MixerTuple (MenuDim (d := d) J)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t ρ ε : ℝ} (hpass : logicalMenuError x H A root (F := F) G E J hJ
      (placedResidenceDirections root coeff) z ≤ t)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ l (hl : boundary d l) j, terminalRetention G' F hl j ≤ ρ)
    (hbudget : (Fintype.card ι : ℝ) * t ≤ ε^2 / ((root.val + 1 : ℕ) : ℝ))
    (hspan : ∀ u, place u ∈ PartnerComparison.initial (data G' A K E hmargin decay) root.val)
    (k : ℕ) (u : L.E) (hu : ‖u‖ ≤ 1) :
    let V := U G' A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D)) (V^[root.val+1+k] (place u))‖ ≤ ε + ρ^k := by
  apply residual_of_logical_trace G' A K E hmargin decay e place hρ hε hret root.val k hspan _ u hu
  exact (placedTrace_le_of_logicalMenuError root G G' A K E hmargin decay J hJ
    hsep hroot e place coeff hcoeff z hmix hpass).trans hbudget

end QG.Scalar.Microscopic.StationaryExterior
