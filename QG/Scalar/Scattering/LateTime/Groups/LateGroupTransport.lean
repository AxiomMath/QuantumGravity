import QG.Scalar.Scattering.LateTime.Groups.LateGroupDensity
import QG.Scalar.Scattering.LateTime.Groups.LateGroupScalar
import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalRest

/-! Polynomial secants of spin transport on each side of the radial map. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lateGroupDensity_energy_floor from QG.Scalar.Scattering.LateTime.Groups.LateGroupDensity
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

variable {X : Type} {S : ℝ → Set X} {r : ℕ}

private theorem lateGroupTransport_leg_floors {q : ℝ → X → Shell r}
    (hr : ∀ ε, ∀ z ∈ S ε, LateLabRegion ε 1 (q ε z)) (i : Fin r) :
    LateFloor S (fun ε z => ‖restShape (q ε z) i‖) ∧
    LateFloor S (fun ε z => (rest (total (q ε z)) (nullVec (q ε z i))).1) ∧
    LateFloor S (fun ε z => (boostTo (total (q ε z)) (nullVec (restShape (q ε z) i))).1) := by
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ S ε,
      ε^3 ≤ ‖restShape (q ε z) i‖ ∧
      ε^3 ≤ (rest (total (q ε z)) (nullVec (q ε z i))).1 ∧
      ε^3 ≤ (boostTo (total (q ε z)) (nullVec (restShape (q ε z) i))).1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with ε he z hz
    let Q := q ε z
    let P := total Q
    let M := invariantMass P
    have hLab := hr ε z hz
    have hP : P ∈ futureCone := hLab.future he.1
    have hM : 0 < M := invariantMass_pos_of_future P hP
    have hM₁ : M ≤ 1 := (mass_le_lab_energy P hP).trans hLab.energy
    have hSmall : ε^3 ≤ ε^2/2 := by
      rw [pow_succ, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)
    have hPhys : ε^3 ≤ ‖latePhysicalRest Q i‖ :=
      hSmall.trans (late_physical_floor he.1 hLab i)
    have hPhysShape : ‖latePhysicalRest Q i‖ = M * ‖restShape Q i‖ := by
      rw [latePhysicalRest, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM.le]
    have hNull := congrArg Prod.fst (nullVec_restShape Q hP i)
    change ‖restShape Q i‖ = M⁻¹ * (rest P (nullVec (Q i))).1 at hNull
    have hRest : ‖latePhysicalRest Q i‖ = (rest P (nullVec (Q i))).1 := by
      rw [hPhysShape, hNull, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    have hBoost := congrArg Prod.fst (nullVec_shellAt (restShape Q) hM.le P hP i)
    rw [shellAt_restShape Q hP, boostTo_smul] at hBoost
    change ‖Q i‖ = M * (boostTo P (nullVec (restShape Q i))).1 at hBoost
    have hBoost₀ : 0 ≤ (boostTo P (nullVec (restShape Q i))).1 := by
      apply (mul_le_mul_iff_right₀ hM).mp
      rw [mul_zero, ← hBoost]
      exact norm_nonneg _
    have hBoostFloor : ε ≤ (boostTo P (nullVec (restShape Q i))).1 :=
      (hLab.leg i).trans (hBoost.trans_le (mul_le_of_le_one_left hBoost₀ hM₁))
    have hε₁ := he.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)
    exact ⟨hPhys.trans (hPhysShape.trans_le (mul_le_of_le_one_left (norm_nonneg _) hM₁)),
      hPhys.trans_eq hRest,
      (pow_le_of_le_one he.1.le hε₁ (by decide : 3 ≠ 0)).trans hBoostFloor⟩
  exact ⟨⟨3, h.mono fun _ hε z hz => (hε z hz).1⟩,
    ⟨3, h.mono fun _ hε z hz => (hε z hz).2.1⟩,
    ⟨3, h.mono fun _ hε z hz => (hε z hz).2.2⟩⟩

variable [NormedAddCommGroup X]

private theorem lateGroupTransport_screen {P : ℝ → X → Four} {p : ℝ → X → Space3}
    (hP : LateLocal S P) (he : LateFloor S (fun ε z => (P ε z).1))
    (hm : LateFloor S (fun ε z => invariantMass (P ε z))) (hp : LateLocal S p)
    (hl : LateFloor S (fun ε z => ‖p ε z‖))
    (hb : LateFloor S (fun ε z => (boostTo (P ε z) (nullVec (p ε z))).1)) (a : Axis) :
    LateLocal S (fun ε z => screenTransport (boostTo (P ε z)) (p ε z) a) := by
  have hproj := (LateLocal.const (ScalarModel.axis a)).sub
    (((hp.coord a).div (hp.norm.pow 2) (hl.pow 2)).smul hp)
  exact hP.screen he hm hp.null hb hproj

private def lateGroupTransport_entry (B : Four → Four) (p : Space3) :
    Component → Component → ℝ
  | .inr _, .inr _ => 1
  | .inl (a,b), .inl (d,e) => screenTransport B p a d * screenTransport B p b e
  | _, _ => 0

private theorem lateGroupTransport_entry_cast (B : Four → Four) (p : Space3) (i j : Component) :
    ((lateGroupTransport_entry B p i j : ℝ) : ℂ) = componentTransport B p i j := by
  rcases i with ⟨a,b⟩ | i <;> rcases j with ⟨d,e⟩ | j <;>
    simp only [lateGroupTransport_entry, componentTransport, Complex.ofReal_one, Complex.ofReal_zero]

private theorem lateGroupTransport_product {B : ℝ → X → Four → Four} {p : ℝ → X → Shell r}
    (i j : Spins r)
    (hs : ∀ l a, LateLocal S (fun ε z => screenTransport (B ε z) (p ε z l) a)) :
    LateLocal S (fun ε z => ∏ l, componentTransport (B ε z) (p ε z l) (i l) (j l)) := by
  have hentry (l : Fin r) (a b : Component) :
      LateLocal S (fun ε z => lateGroupTransport_entry (B ε z) (p ε z l) a b) := by
    rcases a with ⟨a₁,a₂⟩ | a <;> rcases b with ⟨b₁,b₂⟩ | b
    · exact ((hs l a₁).coord b₁).mul ((hs l a₂).coord b₂)
    · exact LateLocal.const 0
    · exact LateLocal.const 0
    · exact LateLocal.const 1
  have hprod := LateLocal.prod Finset.univ (fun l => hentry l (i l) (j l))
  have hc := hprod.contraction Complex.ofReal (fun a b => by
    rw [← Complex.ofReal_sub, Complex.norm_real])
  simpa only [Complex.ofReal_prod, lateGroupTransport_entry_cast] using hc

theorem LateLocal.group_transport (c : Constants) (out : Bool) {m : ℕ} (i j : Spins (2+m))
    {f : ℝ → X → Shell (2+m)} (hf : LateLocal S f)
    (hr : ∀ ε, ∀ z ∈ S ε, LateLabRegion ε 1 (c.hbar • f ε z)) :
    LateLocal S (fun ε z => lateGroupTransport c out i j (f ε z)) := by
  let q := fun ε z => c.hbar • f ε z
  let P := fun ε z => total (q ε z)
  have hq : LateLocal S q := (LateLocal.const c.hbar).smul hf
  have hP : LateLocal S P := hq.total_momenta
  have he : LateFloor S (fun ε z => (P ε z).1) := lateGroupDensity_energy_floor c hr
  have hm : LateFloor S (fun ε z => invariantMass (P ε z)) :=
    LateFloor.parameter.mono fun ε z hz => (hr ε z hz).mass
  cases out
  · change LateLocal S (fun ε z => ∏ l, componentTransport (rest (P ε z)) (q ε z l) (i l) (j l))
    apply lateGroupTransport_product
    intro l a
    have hl : LateFloor S (fun ε z => ‖q ε z l‖) :=
      LateFloor.parameter.mono fun ε z hz => (hr ε z hz).leg l
    exact lateGroupTransport_screen (hP.fst.pair hP.snd.neg) he (LateLocal.reverse_floor hm)
      (hq.leg l) hl (lateGroupTransport_leg_floors hr l).2.1 a
  · change LateLocal S (fun ε z =>
      ∏ l, componentTransport (boostTo (P ε z)) (restShape (q ε z) l) (i l) (j l))
    apply lateGroupTransport_product
    intro l a
    have hRest := hP.rest_frame he hm (hq.leg l).null
    have hShape : LateLocal S (fun ε z => restShape (q ε z) l) :=
      ((hP.mass hm).inv hm).smul hRest.snd
    obtain ⟨hl, _, hb⟩ := lateGroupTransport_leg_floors hr l
    exact lateGroupTransport_screen hP he hm hShape hl hb a

end QG.Scalar.Scattering
