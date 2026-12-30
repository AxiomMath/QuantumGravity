import QG.Scalar.BlackHoles.Records.Outgoing.OrdinaryBodyComparison

/-! The literal short body-pulse estimate at radius scale, including its
original phase and the seam with the old receipt. -/

noncomputable section

open Set
open QG.Scalar.Barriers (norm_cis)

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven QG.Canonical.BodyLaunch

open private bodyRotation_map from QG.Scalar.BlackHoles.Records.Outgoing.BodyPulseCancellation

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The actual free input to the body rotation at physical date `t`. -/
def bodyPulseIncoming (Q : Plan M A i h d ε C δ) (v : Letters.E) (t : ℝ) : Q.base.kit.H.E :=
  Q.base.kit.free (c.length * (t - loadTime R))
    (Q.base.install (QG.Canonical.BH.Driven.arrival A i R h v))

/-- The common scalar phase of the two ideal columns at physical date `t`. -/
def bodyPulseCarrier (V : Run Q r) (ρ t : ℝ) : ℂ :=
  V.commands.row.apparatusPhase t * cis (ρ * massLevel d R Q.start)

/-- The paired entering chart used to measure the actual free-leg mismatch. -/
def bodyPulseIdealIncoming (V : Run Q r) (ρ : ℝ) (v : Letters.E) (t : ℝ) : Q.base.kit.H.E :=
  bodyPulseCarrier V ρ t • Q.base.install (V.commands.row.entering (t + ρ) ρ (Q.load.ψ v))

/-- The original outgoing chart with its apparatus and offset phase. -/
def bodyPulseOutgoing (V : Run Q r) (ρ : ℝ) (v : Letters.E) (t : ℝ) : Q.base.kit.H.E :=
  bodyPulseCarrier V ρ t • Q.base.install (V.commands.row.leaving (t + ρ) ρ (Q.load.ψ v))

/-- The compensated body rotation at physical date with the original offset. -/
def bodyPulseComparison (V : Run Q r) (ρ : ℝ) (v : Letters.E) (t : ℝ) : Q.base.kit.H.E :=
  bodyRotation (physicalArc V.commands.move (t + ρ)) (bodyPulseIncoming Q v t)
    (bodyPulseOutgoing V ρ v t)

private theorem bodyRotation_bare {E : Base x d R} {u y Hu Hy : E.kit.H.E} (θ : ℝ)
    (hu : HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) u) ((-Complex.I) • Hu) 0)
    (hy : HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) y) ((-Complex.I) • Hy) 0) :
    HasDerivAt (fun s : ℝ => E.kit.free (c.length * s) (bodyRotation θ u y))
      ((-Complex.I) • bodyRotation θ Hu Hy) 0 := by
  have hd := ((hu.const_smul (Real.cos θ)).add (hy.const_smul (Real.sin θ))).const_smul (cis (-θ))
  have hd' : HasDerivAt (fun s : ℝ => bodyRotation θ
      (E.kit.free (c.length * s) u) (E.kit.free (c.length * s) y))
      (bodyRotation θ ((-Complex.I) • Hu) ((-Complex.I) • Hy)) 0 := hd
  convert hd' using 1
  · funext s
    exact bodyRotation_map (unitaryOp (E.kit.free (c.length * s))) θ u y
  · simp only [bodyRotation, ← Complex.coe_smul, smul_smul, smul_add]
    module

private theorem physicalArc_hasDerivAt {H : Hilbert} (g : Pulse H) (q : ℝ) :
    HasDerivAt (physicalArc g) (Real.pi / 2 * g.shape q) q := by
  change HasDerivAt (fun s => Real.pi / 2 * flightPulseProgress g s) _ q
  exact (flightPulseProgress_hasDerivAt g q).const_mul _

private theorem bodyPulseEndpoints (V : Run Q r) (ρ : ℝ) (v : Letters.E) :
    bodyPulseComparison V ρ v (V.commands.move.first - ρ) =
      bodyPulseIncoming Q v (V.commands.move.first - ρ) ∧
    bodyPulseComparison V ρ v (V.commands.move.last - ρ) =
      (-Complex.I) • bodyPulseOutgoing V ρ v (V.commands.move.last - ρ) := by
  obtain ⟨ha, hb⟩ := installedBodyArc_endpoints V ρ v
  exact ⟨ha, by simpa only [bodyPulseComparison, bodyPulseOutgoing, bodyPulseCarrier, bodyPulseIncoming,
    bodyRotation, sub_add_cancel, smul_smul] using hb⟩

set_option maxHeartbeats 1800000 in
/-- Integrating the original unit-mass pulse pays the graph and other
installed control defects for a time `R^(-7/8)`. The full switched term
pays the total rotation angle `π/2`, including the physical compression
error and the true incoming free-leg mismatch. -/
theorem installedBodyPulse_ordinary_bound (V : Run Q r) (ρ : ℝ)
    (hρ : ρ ∈ Icc (-width R) (width R)) (v : Letters.E) (vin : Q.base.kit.H.E)
    (Gu Gy L D X : ℝ) {Hu Hy eu ey : ℝ → Q.base.kit.H.E}
    (hbranches : ∀ t ∈ Icc (V.commands.move.first - ρ) (V.commands.move.last - ρ),
      HasDerivWithinAt (bodyPulseIncoming Q v) ((-Complex.I) • Hu t + eu t)
        (Icc (V.commands.move.first - ρ) (V.commands.move.last - ρ)) t ∧
      HasDerivWithinAt (bodyPulseOutgoing V ρ v) ((-Complex.I) • Hy t + ey t)
        (Icc (V.commands.move.first - ρ) (V.commands.move.last - ρ)) t ∧
      HasDerivAt (fun s : ℝ => Q.base.kit.free (c.length * s) (bodyPulseIncoming Q v t))
        ((-Complex.I) • Hu t) 0 ∧
      HasDerivAt (fun s : ℝ => Q.base.kit.free (c.length * s) (bodyPulseOutgoing V ρ v t))
        ((-Complex.I) • Hy t) 0)
    (hbudget : ∀ t ∈ Icc (V.commands.move.first - ρ) (V.commands.move.last - ρ),
      ‖eu t‖ ≤ Gu ∧ ‖ey t‖ ≤ Gy ∧
      ‖(V.engine.schedule (t + ρ) - V.commands.move.op (t + ρ))
        (bodyPulseComparison V ρ v t)‖ ≤ L ∧
      ‖liftField Q.base (V.commands.row.compact.generator (t + ρ))‖ ≤ D ∧
      ‖bodyPulseIncoming Q v t - bodyPulseIdealIncoming V ρ v t‖ ≤ X) :
    ‖prepinOrdinary V.engine V.commands.move.first V.commands.move.last vin -
        (-Complex.I) • bodyPulseOutgoing V ρ v (V.commands.move.last - ρ)‖ ≤
      ‖vin - bodyPulseIncoming Q v (V.commands.move.first - ρ)‖ +
        R ^ (-7 / 8 : ℝ) * (Gu + Gy + L) +
        Real.pi / 2 * (δ * ‖Q.load.ψ v‖ + (D + 2) * X) := by
  let g := V.commands.move
  let S := Icc (g.first - ρ) (g.last - ρ)
  let ψ := fun q => bodyPulseComparison V ρ v (q - ρ)
  let H := fun q => bodyRotation (physicalArc g q) (Hu (q - ρ)) (Hy (q - ρ))
  let K := δ * ‖Q.load.ψ v‖ + (D + 2) * X
  let G := Gu + Gy + L
  let budget := fun q => (q - g.first) * G + physicalArc g q * K
  let price := fun q => G + (Real.pi / 2 * g.shape q) * K
  have hprice (q : ℝ) : HasDerivAt budget (price q) q := by
    have hd := (((hasDerivAt_id' q).sub_const g.first).mul_const G).add
      ((physicalArc_hasDerivAt g q).mul_const K)
    have hfun : ((fun s : ℝ => (s - g.first) * G) + fun s => physicalArc g s * K) = budget := rfl
    rw [hfun, one_mul] at hd
    exact hd
  have hdates : MapsTo (fun q : ℝ => q - ρ) (Icc g.first g.last) S :=
    fun _ hq => ⟨sub_le_sub_right hq.1 _, sub_le_sub_right hq.2 _⟩
  have hbare (q : ℝ) (hq : q ∈ Icc g.first g.last) :
      HasDerivAt (fun s : ℝ => Q.base.kit.free (c.length * s) (ψ q)) ((-Complex.I) • H q) 0 := by
    obtain ⟨_, _, hu, hy⟩ := hbranches (q - ρ) (hdates hq)
    simpa only [ψ, H, bodyPulseComparison, sub_add_cancel] using
      bodyRotation_bare (physicalArc g q) hu hy
  have hres (q : ℝ) (hq : q ∈ Icc g.first g.last) : ∃ e,
      HasDerivWithinAt ψ ((-Complex.I) • (H q + V.engine.schedule q (ψ q)) + e)
        (Icc g.first g.last) q ∧ ‖e‖ ≤ price q := by
    let t := q - ρ
    have ht : t + ρ = q := sub_add_cancel _ _
    obtain ⟨hu, hy, _, _⟩ := hbranches t (hdates hq)
    obtain ⟨hGu, hGy, hL, hD, hX⟩ := hbudget t (hdates hq)
    have hqt : t + ρ ∈ Icc g.first g.last := ht.symm ▸ hq
    obtain ⟨e, he, hn⟩ := installedBodyRotation_ordinary_residual V ρ hρ v hqt hu hy
    let e' := e + Complex.I • ((V.engine.schedule q - g.op q) (ψ q))
    refine ⟨e', ?_, ?_⟩
    · change HasDerivWithinAt (bodyPulseComparison V ρ v)
        ((-Complex.I) • (bodyRotation (physicalArc g (t + ρ)) (Hu t) (Hy t) +
          g.op (t + ρ) (ψ q)) + e) S t at he
      rw [ht] at he
      change HasDerivWithinAt (bodyPulseComparison V ρ v)
        ((-Complex.I) • (H q + g.op q (ψ q)) + e) S t at he
      have hs : HasDerivWithinAt (fun a : ℝ => a - ρ) 1 (Icc g.first g.last) q :=
        ((hasDerivAt_id' q).sub_const ρ).hasDerivWithinAt
      have hd := he.scomp q hs hdates
      simp only [Function.comp_def, one_smul] at hd
      convert hd using 1
      simp only [e', sub_apply, smul_add, smul_sub, neg_smul]
      abel
    · change ‖e‖ ≤ ‖eu t‖ + ‖ey t‖ + (Real.pi / 2 * g.shape (t + ρ)) *
        (δ * ‖Q.load.ψ v‖ + (‖liftField Q.base (V.commands.row.compact.generator (t + ρ))‖ + 2) *
          ‖bodyPulseIncoming Q v t - bodyPulseIdealIncoming V ρ v t‖) at hn
      rw [ht] at hL hD hn
      change ‖(V.engine.schedule q - g.op q) (ψ q)‖ ≤ L at hL
      have hm : ‖liftField Q.base (V.commands.row.compact.generator q)‖ + 2 ≤ D + 2 :=
        add_le_add_left hD 2
      have hDpos : 0 ≤ D + 2 := (by positivity : 0 ≤
        ‖liftField Q.base (V.commands.row.compact.generator q)‖ + 2).trans hm
      have hprod := mul_le_mul hm hX (norm_nonneg _) hDpos
      have hangle : 0 ≤ Real.pi / 2 * g.shape q := mul_nonneg (by positivity) (g.envelope.2.1 q)
      have he₁ : ‖e‖ ≤ Gu + Gy + (Real.pi / 2 * g.shape q) * K :=
        hn.trans (add_le_add (add_le_add hGu hGy)
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hprod) hangle))
      calc
        ‖e'‖ ≤ ‖e‖ + ‖(V.engine.schedule q - g.op q) (ψ q)‖ := by
          dsimp only [e']
          simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le e (Complex.I • ((V.engine.schedule q - g.op q) (ψ q)))
        _ ≤ (Gu + Gy + (Real.pi / 2 * g.shape q) * K) + L := add_le_add he₁ hL
        _ = price q := by dsimp only [price, G]; ring
  have hcmp := prepinOrdinary_residual_primitive V.engine g.inside.le vin hprice hbare hres
  obtain ⟨hfirst, hlast⟩ := bodyPulseEndpoints V ρ v
  have hθa : physicalArc g g.first = 0 := by simp [physicalArc]
  have hθb : physicalArc g g.last = Real.pi / 2 := by
    change Real.pi / 2 * flightPulseProgress g g.last = _
    rw [flightPulseProgress_last, mul_one]
  have hd : g.last - g.first = R ^ (-7 / 8 : ℝ) := by rw [V.commands.row.last, V.commands.row.first]; ring
  have hb : budget g.last - budget g.first = R ^ (-7 / 8 : ℝ) * G + Real.pi / 2 * K := by
    dsimp only [budget]
    rw [hd, hθa, hθb, sub_self, zero_mul, zero_mul, add_zero, sub_zero]
  rw [hb] at hcmp
  change ψ g.first = _ at hfirst
  change ψ g.last = _ at hlast
  rw [hfirst, hlast] at hcmp
  exact hcmp.trans_eq (by dsimp only [G, K]; ring)

end QG.Scalar.Records
