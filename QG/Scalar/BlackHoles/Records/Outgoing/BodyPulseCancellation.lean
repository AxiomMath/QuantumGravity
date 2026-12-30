import QG.Scalar.BlackHoles.Records.Outgoing.PrepinGuidePulses

/-! The compensated derivative of the short body rotation and the defect
from using the original installed compact control on the true free leg. -/

noncomputable section

open Set
open QG.Scalar.Barriers (hasDerivAt_cis norm_cis)

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BodyLaunch

variable {K : Hilbert}

/-- The short body comparison with the common phase of the nonvacuum term. -/
def bodyRotation (θ : ℝ) (u y : K.E) : K.E :=
  cis (-θ) • (Real.cos θ • u + Real.sin θ • y)

private theorem bodyRotation_map {G : Hilbert} (L : K.E →L[ℂ] G.E)
    (θ : ℝ) (u y : K.E) : L (bodyRotation θ u y) = bodyRotation θ (L u) (L y) := by
  simp only [bodyRotation, ← Complex.coe_smul, map_smul, map_add]

private theorem bodyRotation_sub (θ : ℝ) (u y v z : K.E) :
    bodyRotation θ u y - bodyRotation θ v z = bodyRotation θ (u - v) (y - z) := by
  simp only [bodyRotation, smul_add, smul_sub]
  abel

theorem bodyRotation_norm_le (θ : ℝ) (u y : K.E) : ‖bodyRotation θ u y‖ ≤ ‖u‖ + ‖y‖ := by
  rw [bodyRotation, norm_smul, norm_cis, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩))

/-- The exact action of the ideal generator on the switched comparison. -/
def bodyRotationExchange (θ : ℝ) (u y : K.E) : K.E :=
  bodyRotation θ (u + Complex.I • y) (y - Complex.I • u)

theorem bodyRotation_hasDerivWithinAt {θ : ℝ → ℝ} {q θ' : ℝ} {S : Set ℝ}
    {u y : ℝ → K.E} {du dy : K.E} (hθ : HasDerivAt θ θ' q)
    (hu : HasDerivWithinAt u du S q) (hy : HasDerivWithinAt y dy S q) :
    HasDerivWithinAt (fun s => bodyRotation (θ s) (u s) (y s))
      (bodyRotation (θ q) du dy +
        (-Complex.I) • (θ' • bodyRotationExchange (θ q) (u q) (y q))) S q := by
  have hz : HasDerivAt (fun s => cis (-θ s))
      ((θ' : ℂ) * ((-Complex.I) * cis (-θ q))) q := by
    have h := (hasDerivAt_cis (-1) (θ q)).scomp q hθ
    convert h using 1
    · ext s
      simp
    · simp [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  have hc := (hθ.cos.hasDerivWithinAt (s := S)).smul hu
  have hs := (hθ.sin.hasDerivWithinAt (s := S)).smul hy
  have hd := (hz.hasDerivWithinAt (s := S)).smul (hc.add hs)
  change HasDerivWithinAt (fun s => bodyRotation (θ s) (u s) (y s))
    (cis (-θ q) • (Real.cos (θ q) • du + (-Real.sin (θ q) * θ') • u q +
        (Real.sin (θ q) • dy + (Real.cos (θ q) * θ') • y q)) +
      ((θ' : ℂ) * (-Complex.I * cis (-θ q))) •
        (Real.cos (θ q) • u q + Real.sin (θ q) • y q)) S q at hd
  convert hd using 1
  have hE : bodyRotationExchange (θ q) (u q) (y q) =
      bodyRotation (θ q) (u q) (y q) +
        Complex.I • bodyRotation (θ q) (y q) (-u q) := by
    simp only [bodyRotation, bodyRotationExchange, ← Complex.coe_smul, smul_add, smul_sub, smul_neg,
      smul_smul]
    module
  rw [hE, smul_add, smul_add, smul_comm θ' Complex.I, ← mul_smul, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul]
  simp only [bodyRotation, ← Complex.coe_smul, smul_add, smul_neg, smul_smul,
    Complex.ofReal_mul, Complex.ofReal_neg]
  module

/-- Replace a two-column ideal action by the actual operator while charging
the full applied compression defect and the mismatch on the incoming leg. -/
theorem bodyRotation_operator_defect (B : Op K) (θ : ℝ) (u x y : K.E) :
    ‖B (bodyRotation θ u y) - bodyRotationExchange θ u y‖ ≤
      ‖B x - (x + Complex.I • y)‖ + ‖B y - (y - Complex.I • x)‖ +
      (‖B‖ + 2) * ‖u - x‖ := by
  change ‖B (bodyRotation θ u y) - bodyRotation θ (u + Complex.I • y)
    (y - Complex.I • u)‖ ≤ _
  rw [bodyRotation_map, bodyRotation_sub]
  refine (bodyRotation_norm_le _ _ _).trans ?_
  have hu : B u - (u + Complex.I • y) =
      (B x - (x + Complex.I • y)) + (B (u - x) - (u - x)) := by
    rw [map_sub]
    abel
  have hy : B y - (y - Complex.I • u) =
      (B y - (y - Complex.I • x)) + Complex.I • (u - x) := by
    rw [smul_sub]
    abel
  rw [hu, hy]
  have hB := (norm_sub_le (B (u - x)) (u - x)).trans
    (add_le_add_left (B.le_opNorm (u - x)) _)
  have hI : ‖Complex.I • (u - x)‖ = ‖u - x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ (‖B x - (x + Complex.I • y)‖ + (‖B‖ * ‖u - x‖ + ‖u - x‖)) +
        (‖B y - (y - Complex.I • x)‖ + ‖u - x‖) :=
      add_le_add ((norm_add_le _ _).trans (add_le_add_right hB _))
        ((norm_add_le _ _).trans_eq (congrArg (_ + ·) hI))
    _ = _ := by ring

private theorem liftField_install {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ}
    (E : Base x d R) (B : Op x.H) (v : x.H.E) :
    liftField E B (E.install v) = E.install (B v) := by
  rw [E.supply v, E.supply (B v)]
  change E.placed (E.kit.split.left.pull B (E.placed.symm (E.placed
    (E.kit.split.pair v (E.extras.pair E.vacuum E.frame.initial))))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, E.kit.split.first]

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : QG.Canonical.BH.Driven.Plan M A i h d ε C δ} {r : Q.Settings}

/-- The actual mounted short-drive generator on the body comparison at a
fixed clock date. The common scalar is shared by the two ideal legs. -/
theorem installedBodyRotation_operator_defect (V : QG.Canonical.BH.Driven.Run Q r)
    {q ρ : ℝ} (hq : q ∈ Icc V.commands.move.first V.commands.move.last)
    (hρ : ρ ∈ Icc (-width R) (width R)) (v : Q.load.H.E) (α : ℂ) (u : Q.base.kit.H.E) :
    let D := liftField Q.base (V.commands.row.compact.generator q)
    let x := α • Q.base.install (V.commands.row.entering q ρ v)
    let y := α • Q.base.install (V.commands.row.leaving q ρ v)
    ‖D (bodyRotation (physicalArc V.commands.move q) u y) -
      bodyRotationExchange (physicalArc V.commands.move q) u y‖ ≤
      ‖α‖ * (δ * ‖v‖) + (‖D‖ + 2) * ‖u - x‖ := by
  let row := V.commands.row
  let D := liftField Q.base (row.compact.generator q)
  let a := row.entering q ρ v
  let b := row.leaving q ρ v
  let x := α • Q.base.install a
  let y := α • Q.base.install b
  let ideal := exchangeGenerator row.nonvac (row.exchange q)
  obtain ⟨ha, hb⟩ := installedBodyExchange_action V hq hρ v
  change ideal a = a + Complex.I • b at ha
  change ideal b = b - Complex.I • a at hb
  have hax : D x - (x + Complex.I • y) =
      α • Q.base.install (row.compact.generator q a - ideal a) := by
    simp only [D, x, y, map_smul, liftField_install, map_sub, ha, map_add, smul_sub, smul_add]
    module
  have hby : D y - (y - Complex.I • x) =
      α • Q.base.install (row.compact.generator q b - ideal b) := by
    simp only [D, x, y, map_smul, liftField_install, map_sub, hb, smul_sub]
    module
  have hdef := bodyRotation_operator_defect D (physicalArc V.commands.move q) u x y
  change _ ≤ ‖α‖ * (δ * ‖v‖) + (‖D‖ + 2) * ‖u - x‖
  refine hdef.trans (add_le_add_left ?_ _)
  rw [hax, hby, norm_smul, norm_smul, Q.base.install.norm_map, Q.base.install.norm_map, ← mul_add]
  exact mul_le_mul_of_nonneg_left (row.compress q hq ρ hρ v) (norm_nonneg _)

set_option maxHeartbeats 1500000 in
/-- In ordinary laboratory coordinates the actual short pulse acts on the
original comparison. The two branch equations may carry arbitrary
laboratory graph outputs and their own Schrödinger defects. -/
theorem installedBodyRotation_ordinary_residual (V : QG.Canonical.BH.Driven.Run Q r)
    (ρ : ℝ) (hρ : ρ ∈ Icc (-width R) (width R)) (v : Letters.E) {t : ℝ}
    (ht : t + ρ ∈ Icc V.commands.move.first V.commands.move.last) {S : Set ℝ}
    {Hu Hy eu ey : Q.base.kit.H.E}
    (hu : HasDerivWithinAt (fun s => Q.base.kit.free (c.length * (s - loadTime R))
      (Q.base.install (QG.Canonical.BH.Driven.arrival A i R h v))) ((-Complex.I) • Hu + eu) S t)
    (hy : HasDerivWithinAt (fun s =>
      (V.commands.row.apparatusPhase s * cis (ρ * massLevel d R Q.start)) •
        Q.base.install (V.commands.row.leaving (s + ρ) ρ (Q.load.ψ v)))
      ((-Complex.I) • Hy + ey) S t) :
    let q := t + ρ
    let g := V.commands.move
    let α := fun s => V.commands.row.apparatusPhase s * cis (ρ * massLevel d R Q.start)
    let u := fun s => Q.base.kit.free (c.length * (s - loadTime R))
      (Q.base.install (QG.Canonical.BH.Driven.arrival A i R h v))
    let y := fun s => α s • Q.base.install (V.commands.row.leaving (s + ρ) ρ (Q.load.ψ v))
    let x := α t • Q.base.install (V.commands.row.entering q ρ (Q.load.ψ v))
    let D := liftField Q.base (V.commands.row.compact.generator q)
    let θ := fun s => physicalArc g (s + ρ)
    let ψ := fun s => bodyRotation (θ s) (u s) (y s)
    ∃ e, HasDerivWithinAt ψ ((-Complex.I) •
      (bodyRotation (θ t) Hu Hy + g.op q (ψ t)) + e) S t ∧
      ‖e‖ ≤ ‖eu‖ + ‖ey‖ + (Real.pi / 2 * g.shape q) *
        (δ * ‖Q.load.ψ v‖ + (‖D‖ + 2) * ‖u t - x‖) := by
  dsimp only
  let g := V.commands.move
  let q := t + ρ
  let α := fun s => V.commands.row.apparatusPhase s * cis (ρ * massLevel d R Q.start)
  let u := fun s => Q.base.kit.free (c.length * (s - loadTime R))
    (Q.base.install (QG.Canonical.BH.Driven.arrival A i R h v))
  let y := fun s => α s • Q.base.install (V.commands.row.leaving (s + ρ) ρ (Q.load.ψ v))
  let x := α t • Q.base.install (V.commands.row.entering q ρ (Q.load.ψ v))
  let D := liftField Q.base (V.commands.row.compact.generator q)
  let θ := fun s => physicalArc g (s + ρ)
  let ψ := fun s => bodyRotation (θ s) (u s) (y s)
  let k := Real.pi / 2 * g.shape q
  let err := bodyRotationExchange (θ t) (u t) (y t) - D (ψ t)
  let e := bodyRotation (θ t) eu ey + (-Complex.I) • (k • err)
  have harg : HasDerivAt (fun s : ℝ => s + ρ) 1 t := (hasDerivAt_id' t).add_const ρ
  have hθ : HasDerivAt θ k t := by
    have hp : HasDerivAt (fun s => flightPulseProgress g (s + ρ)) (g.shape q) t := by
      simpa only [Function.comp_def, one_smul] using
        (flightPulseProgress_hasDerivAt g q).scomp t harg
    change HasDerivAt (fun s => Real.pi / 2 * flightPulseProgress g (s + ρ)) k t
    exact hp.const_mul _
  have hgen : g.op q (ψ t) = k • D (ψ t) := by
    rw [V.commands.row.drives q]
    rfl
  have hα : ‖α t‖ = 1 := by
    change ‖V.commands.row.apparatusPhase t * cis (ρ * massLevel d R Q.start)‖ = 1
    rw [norm_mul, V.commands.row.unitPhase, norm_cis, one_mul]
  have herr : ‖err‖ ≤ δ * ‖Q.load.ψ v‖ + (‖D‖ + 2) * ‖u t - x‖ := by
    have hd := installedBodyRotation_operator_defect V ht hρ (Q.load.ψ v) (α t) (u t)
    change ‖D (ψ t) - bodyRotationExchange (θ t) (u t) (y t)‖ ≤
      ‖α t‖ * (δ * ‖Q.load.ψ v‖) + (‖D‖ + 2) * ‖u t - x‖ at hd
    rw [hα, one_mul, norm_sub_rev] at hd
    exact hd
  have hk : 0 ≤ k := mul_nonneg (by positivity) (g.envelope.2.1 q)
  refine ⟨e, ?_, ?_⟩
  · have hd := bodyRotation_hasDerivWithinAt hθ hu hy
    change HasDerivWithinAt ψ ((-Complex.I) •
      (bodyRotation (θ t) Hu Hy + g.op q (ψ t)) + e) S t
    convert hd using 1
    rw [hgen]
    simp only [e, err, bodyRotation, ← Complex.coe_smul, smul_add, smul_sub, smul_smul]
    module
  · change ‖e‖ ≤ ‖eu‖ + ‖ey‖ + k * (δ * ‖Q.load.ψ v‖ + (‖D‖ + 2) * ‖u t - x‖)
    refine (norm_add_le _ _).trans (add_le_add (bodyRotation_norm_le _ _ _) ?_)
    rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, Real.norm_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left herr hk

end QG.Scalar.Records
