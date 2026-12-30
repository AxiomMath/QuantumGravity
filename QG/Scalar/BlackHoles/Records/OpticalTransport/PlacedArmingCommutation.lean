import QG.Scalar.BlackHoles.Records.OpticalTransport.ArmingProjection
import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountEvolution

/-! The exact arm test reduces the stock and the actual bare engine. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}

private theorem armedPortProjector_stock_sandwich (P : PortBank T)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    armedPortProjector P * E.charges.bounded f * armedPortProjector P =
      E.charges.bounded f * armedPortProjector P := by
  let A := armedPortProjector P
  let B := E.charges.bounded f
  let D := A * B - B
  have hspace : armedPortSpace P ≤ D.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ D.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨b, n, v, rfl⟩
    have h := armedPortProjector_stock_bounded_commutes_on_sector P true b n v hf
    rw [mul_apply_eq_comp, mul_apply_eq_comp, armedPortProjector_sector] at h
    change D (P.sector true b n v) = 0
    exact sub_eq_zero.mpr h
  apply ContinuousLinearMap.ext
  intro u
  exact sub_eq_zero.mp (hspace ((armedPortSpace P).starProjection_apply_mem u))

/-- Every bounded Borel stock multiplier commutes with the arm test on
the full internal Hilbert space. The armed space reduces the multiplier
since the same invariant-space proof applies to its adjoint. -/
theorem armedPortProjector_commute_stock_bounded (P : PortBank T)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (armedPortProjector P) (E.charges.bounded f) := by
  let A := armedPortProjector P
  let B := E.charges.bounded f
  have hA : star A = A := isSelfAdjoint_starProjection _
  have hB : A * B * A = B * A := armedPortProjector_stock_sandwich P hf
  have hAdj : A * B.adjoint * A = B.adjoint * A := by
    rw [show B.adjoint = E.charges.bounded (star f) from boundedAdj _ hf]
    exact armedPortProjector_stock_sandwich P (bbStar hf)
  have h := congrArg star hAdj
  change A * B = B * A
  rw [← ContinuousLinearMap.star_eq_adjoint] at h
  simp only [star_mul, star_star, hA] at h
  exact h.symm.trans (by simpa only [mul_assoc] using hB)

/-- The full placed lift of any internal stock operator. -/
def placedInternalStock (E : Base x d R) (B : Op E.internal) : Op E.kit.H :=
  (transportSplit E.kit.split E.placed.symm).right.pull (E.extras.left.pull B)

/-- A product of arbitrary field and rotor tests with a stock spectral
test commutes with the canonical arm on the full placed kit. -/
theorem canonicalArmingOperator_commute_placed_product (P : PortBank T)
    (X : Op x.H) (Z : Op E.frame.body) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    let J := transportSplit E.kit.split E.placed.symm
    Commute (canonicalArmingOperator P)
      (J.left.pull X *
        J.right.pull (E.extras.left.pull (E.charges.bounded f) * E.extras.right.pull Z)) := by
  intro J
  let A := armedPortProjector P
  let B := E.charges.bounded f
  have hstock := armedPortProjector_commute_stock_bounded P hf
  have he : Commute (E.extras.left.pull A) (E.extras.left.pull B * E.extras.right.pull Z) := by
    apply onTotal (pairTotal E.extras)
    rintro ⟨v,w⟩
    simp only [mul_apply_eq_comp, E.extras.first, E.extras.second]
    exact congrArg (fun u => E.extras.pair u (Z w)) (DFunLike.congr_fun hstock.eq v)
  change Commute (J.right.pull (E.extras.left.pull A))
    (J.left.pull X * J.right.pull (E.extras.left.pull B * E.extras.right.pull Z))
  apply onTotal (pairTotal J)
  rintro ⟨v,w⟩
  simp only [mul_apply_eq_comp, J.first, J.second]
  exact congrArg (J.pair (X v)) (DFunLike.congr_fun he.eq w)

theorem canonicalArmingOperator_commute_placed_stock (P : PortBank T)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (canonicalArmingOperator P) (placedInternalStock E (E.charges.bounded f)) := by
  let J := transportSplit E.kit.split E.placed.symm
  have h := canonicalArmingOperator_commute_placed_product P (1 : Op x.H) (1 : Op E.frame.body) hf
  change Commute (canonicalArmingOperator P) (J.left.pull 1 *
    J.right.pull (E.extras.left.pull (E.charges.bounded f) * E.extras.right.pull 1)) at h
  rw [J.left.total, E.extras.right.total, one_mul, mul_one] at h
  exact h

theorem canonicalArmingOperator_commute_placed_stock_projection (P : PortBank T)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Commute (canonicalArmingOperator P) (placedInternalStock E (E.charges.P S)) := by
  rw [← boundedInd E.charges hS]
  exact canonicalArmingOperator_commute_placed_stock P (indBB hS)

/-- In the actual pose frame, placing the arm test gives the same
operator as the unplaced stock lift. -/
theorem canonicalArmingOperator_eq_stock (P : PortBank T) (D : Canonical.AppliedControls.Frame E) :
    canonicalArmingOperator P = E.kit.split.right.pull (E.extras.left.pull (armedPortProjector P)) := by
  let J := transportSplit E.kit.split E.placed.symm
  let A := armedPortProjector P
  let B := E.kit.split.right.pull (E.extras.left.pull A)
  have hc := placed_commutes_internal_stock D (isSelfAdjoint_starProjection (armedPortSpace P))
  change J.right.pull (E.extras.left.pull A) = B
  apply onTotal (pairTotal J)
  rintro ⟨v,w⟩
  rw [J.second]
  change E.placed (E.kit.split.pair v (E.extras.left.pull A w)) =
    B (E.placed (E.kit.split.pair v w))
  have h := DFunLike.congr_fun hc.eq (E.kit.split.pair v w)
  change B (E.placed (E.kit.split.pair v w)) = E.placed (B (E.kit.split.pair v w)) at h
  rw [show B (E.kit.split.pair v w) = E.kit.split.pair v (E.extras.left.pull A w) from
    E.kit.split.second _ _ _] at h
  exact h.symm

/-- The true kit free action includes the physical field wait and rotor
price. Its commutation uses the stock reduction and the actual pose map. -/
theorem canonicalArmingOperator_commute_kit_free (P : PortBank T)
    (D : Canonical.AppliedControls.Frame E) (q : ℝ) :
    Commute (canonicalArmingOperator P) (unitaryOp (E.kit.free (c.length * q))) := by
  let A := armedPortProjector P
  have hstock := armedPortProjector_commute_stock_bounded P (forwardBB 1 q)
  have he : Commute (E.extras.left.pull A)
      (E.kit.A.bounded (forward c.hbar (c.length * q))) := by
    apply onTotal (pairTotal E.extras)
    rintro ⟨v,w⟩
    simp only [mul_apply_eq_comp, E.all, E.extras.first]
    exact congrArg (fun u => E.extras.pair u (E.frame.price.bounded (forward 1 q) w))
      (DFunLike.congr_fun hstock.eq v)
  rw [canonicalArmingOperator_eq_stock P D]
  apply onTotal (pairTotal E.kit.split)
  rintro ⟨v,w⟩
  simp only [mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, E.kit.action, E.kit.split.second]
  exact congrArg (E.kit.split.pair (x.wait (c.length * q) v))
    (DFunLike.congr_fun he.eq w)

/-- The arm test lifted through the finite dial split commutes with the
actual bare spectrum's time evolution. -/
theorem canonicalArmingOperator_commute_engine_base (P : PortBank T)
    (D : Canonical.AppliedControls.Frame E) (Y : Engine E) (q : ℝ) :
    Commute (Y.parts.left.pull (canonicalArmingOperator P)) (Y.base.bounded (forward 1 q)) := by
  have hc := canonicalArmingOperator_commute_kit_free P D q
  apply onTotal (pairTotal Y.parts)
  rintro ⟨v,w⟩
  simp only [mul_apply_eq_comp, Y.sum, Y.parts.first]
  exact congrArg (fun u => Y.parts.pair u w) (DFunLike.congr_fun hc.eq v)

private theorem spectral_commute_of_forward {H : Hilbert} (S : Spectrum H) {A : Op H}
    (hA : A * A = A) (hforward : ∀ q, Commute A (S.bounded (forward 1 q)))
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) : Commute A (S.bounded f) := by
  have heig (u : H.E) (k : ℂ) (hu : A u = k • u) :
      A (S.bounded f u) = k • S.bounded f u := by
    let J := ((fromSpectral S).repr u).iso.toContinuousLinearMap
    let := S.finite u
    have hJ : A.comp J = k • J := by
      apply onTotal ((characterTests wave waveBB waveZero waveAdd waveNeg waveDetermines).total
        (S.law u))
      intro q
      change A ((fromSpectral S).eval (wave q) u) = k • (fromSpectral S).eval (wave q) u
      rw [← boundedEval S (waveBB q), waveForward one_pos]
      have hq := DFunLike.congr_fun (hforward (-q * 1)).eq u
      change A (S.bounded (forward 1 (-q * 1)) u) =
        S.bounded (forward 1 (-q * 1)) (A u) at hq
      rw [hq, hu, map_smul]
    rw [boundedEval S hf]
    exact DFunLike.congr_fun hJ (sqRep (S.law u) f)
  apply ContinuousLinearMap.ext
  intro u
  have hu : A (A u) = A u := DFunLike.congr_fun hA u
  have hfix := heig (A u) 1 (by rw [hu, one_smul])
  have hzero := heig (u - A u) 0 (by rw [map_sub, hu, sub_self, zero_smul])
  simp only [one_smul] at hfix
  simp only [map_sub, zero_smul] at hzero
  exact (sub_eq_zero.mp hzero).trans hfix

/-- The exact arm reduces the actual bare engine spectrum on the full
dial and kit carrier. -/
theorem canonicalArmingOperator_commute_engine_base_bounded (P : PortBank T)
    (D : Canonical.AppliedControls.Frame E) (Y : Engine E) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (Y.parts.left.pull (canonicalArmingOperator P)) (Y.base.bounded f) := by
  have hproj := (canonicalArmingProjection P).1
  have hA : IsStarProjection (canonicalArmingOperator P) := ⟨hproj.2, hproj.1⟩
  exact spectral_commute_of_forward Y.base
    (split_left_projection Y.parts hA).isIdempotentElem.eq
    (canonicalArmingOperator_commute_engine_base P D Y) hf

theorem canonicalArmingOperator_commute_engine_base_projection (P : PortBank T)
    (D : Canonical.AppliedControls.Frame E) (Y : Engine E) {S : Set ℝ} (hS : MeasurableSet S) :
    Commute (Y.parts.left.pull (canonicalArmingOperator P)) (Y.base.P S) := by
  rw [← boundedInd Y.base hS]
  exact canonicalArmingOperator_commute_engine_base_bounded P D Y (indBB hS)

/-- With the bare commutation supplied by the canonical arm, the paid
schedule is the remaining hypothesis in the exact evolution test. -/
theorem canonicalArmingOperator_commute_evolution (P : PortBank T)
    (D : Canonical.AppliedControls.Frame E) (Y : Engine E)
    (hpaid : ∀ q, Commute (canonicalArmingOperator P) (Y.schedule q)) (q : ℝ) :
    Commute (Y.parts.left.pull (canonicalArmingOperator P)) (unitaryOp (Y.evolution q)) :=
  engine_evolution_commutes_of_schedule Y (canonicalArmingProjection P).1.1
    (canonicalArmingOperator_commute_engine_base P D Y) hpaid q

section InstalledCorrection

variable {w : ScalarModel.Field x} {j : ℝ} {g : Factors x} {B : Canonical.BH.System w g j F}
variable {i : Bool} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment g p}
variable {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ C : ℝ}
variable {a : Load A i h d s₀ ε δ} {z : Draw t} {Y : Engine E}
variable {G : Housing M d R s₀ C δ} {L : Route t}

/-- The installed optical correction commutes with the actual arm test
by the exact sandwich in the instructions. -/
theorem instructions_armed_commute_optical (I : Instructions a z Y G L) (q : ℝ) :
    Commute I.armed (I.opticalPart q) := by
  let A := I.armed
  let O := I.opticalPart q
  have hA : A * A = A := I.armedProjection.1.2
  have hO : O = A * O * A := (I.opticalControl q).2.1
  have hl : A * O = O := calc
    A * O = A * (A * O * A) := congrArg (A * ·) hO
    _ = A * O * A := by rw [← mul_assoc, ← mul_assoc, hA]
    _ = O := hO.symm
  have hr : O * A = O := calc
    O * A = (A * O * A) * A := congrArg (· * A) hO
    _ = A * O * A := by rw [mul_assoc (A * O), hA]
    _ = O := hO.symm
  exact hl.trans hr.symm

/-- Only the loan contributes to the correction's arm commutator.
The equality also applies when the commutator is bounded quantitatively. -/
theorem instructions_armed_correction_commutator (I : Instructions a z Y G L) (q : ℝ) :
    I.armed * I.correction q - I.correction q * I.armed =
      I.armed * I.loanPart q - I.loanPart q * I.armed := by
  rw [I.correctionParts, mul_add, add_mul, (instructions_armed_commute_optical I q).eq]
  abel

/-- The actual paid schedule commutes with the arm exactly when the
paid remainder after removing the optical term commutes. -/
theorem instructions_armed_commute_schedule_iff_remainder
    (I : Instructions a z Y G L) (q : ℝ) :
    Commute I.armed (Y.schedule q) ↔ Commute I.armed (Y.schedule q - I.opticalPart q) := by
  have ho := instructions_armed_commute_optical I q
  exact ⟨fun hp => hp.sub_right ho, fun hp => by
    simpa only [sub_add_cancel] using hp.add_right ho⟩

end InstalledCorrection

section InstalledGuide

variable {w : ScalarModel.Field x} {j : ℝ} {g : Factors x} {B : Canonical.BH.System w g j F}
variable {i : Bool} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment g p}
variable {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ C : ℝ}
variable {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private abbrev ArmSectorIndex (V : Run Q r) :=
  Bool × Bool × PortOccupations Q.timing × V.commands.portBank.spectators.E

private theorem armSectors_total (V : Run Q r) :
    Total (fun a : ArmSectorIndex V =>
      V.commands.portBank.sector a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  apply (totalSpan _).mpr
  have hs : Set.range (fun a : ArmSectorIndex V =>
      V.commands.portBank.sector a.1 a.2.1 a.2.2.1 a.2.2.2) =
      ⋃ a, ⋃ b, ⋃ n, Set.range (V.commands.portBank.sector a b n) := by
    ext v
    simp only [ArmSectorIndex, Set.mem_range, Set.mem_iUnion, Prod.exists]
  rw [hs]
  exact V.pulses.joint.registers.total

/-- The installed guide registers make the port columns total. Hence the
arm in the actual instructions is the canonical projection on the kit. -/
theorem installedArmed_eq_canonical (V : Run Q r) :
    V.commands.armed = canonicalArmingOperator V.commands.portBank := by
  let J := transportSplit Q.base.kit.split Q.base.placed.symm
  let A := canonicalArmingOperator V.commands.portBank
  apply onTotal (pairTotal J)
  rintro ⟨v,w⟩
  let K := pairWith (swapLegs J) v
  have hK : V.commands.armed.comp K = A.comp K := by
    apply onTotal (pairTotal Q.base.extras)
    rintro ⟨u,y⟩
    let L := K.comp (pairWith Q.base.extras y)
    have hL : V.commands.armed.comp L = A.comp L := by
      apply onTotal (armSectors_total V)
      rintro ⟨a,b,n,z⟩
      exact (V.commands.armedProjection.2 a b n v z y).trans
        ((canonicalArmingProjection V.commands.portBank).2 a b n v z y).symm
    exact DFunLike.congr_fun hL u
  exact DFunLike.congr_fun hK w

private theorem armedPortProjector_commute_registeredGuide (V : Run Q r) (u : Q.timing.Port) :
    Commute (armedPortProjector V.commands.portBank) (V.line.system.left.pull (guideCeiling V u)) := by
  let J := V.pulses.joint.registers
  let A := armedPortProjector V.commands.portBank
  let G := V.line.system.left.pull (guideCeiling V u)
  have hslots : Total (fun s : Fin (Q.start+1) × J.slots.rem.E => J.slots.V s.1 s.2) := by
    apply (totalSpan _).mpr
    have hs : Set.range (fun s : Fin (Q.start+1) × J.slots.rem.E => J.slots.V s.1 s.2) =
        ⋃ m, Set.range (J.slots.V m) := by
      ext v
      simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]
    rw [hs]
    exact J.slots.total
  apply onTotal (armSectors_total V)
  rintro ⟨a,b,n,v⟩
  let L := (V.commands.portBank.sector a b n).toContinuousLinearMap
  have hL : (A * G).comp L = (G * A).comp L := by
    apply onTotal hslots
    rintro ⟨m,z⟩
    let W := (J.slots.V m).toContinuousLinearMap
    have hW : ((A * G).comp L).comp W = ((G * A).comp L).comp W := by
      apply onTotal (pairTotal J.split)
      rintro ⟨w,y⟩
      let input := V.commands.portBank.sector a b n (J.slots.V m (J.split.pair w y))
      let output := V.commands.portBank.sector a b n
        (J.slots.V m (J.split.pair (guideCeiling V u w) y))
      have hg : G input = output := by
        simp only [input, output, G, J.same, V.line.system.first]
      change A (G input) = G (A input)
      rw [hg, show A output = if a then output else 0 from
          armedPortProjector_sector V.commands.portBank a b n _,
        show A input = if a then input else 0 from
          armedPortProjector_sector V.commands.portBank a b n _]
      cases a
      · exact (map_zero G).symm
      · exact hg.symm
    exact DFunLike.congr_fun hW z
  exact DFunLike.congr_fun hL v

/-- The actual arm and the installed whole-guide count test commute.
The guide test acts on the guide coordinate in every arm sector. -/
theorem installedArmed_commute_guideCeiling (V : Run Q r) (u : Q.timing.Port) :
    Commute V.commands.armed (kitGuideCeiling V u) := by
  rw [installedArmed_eq_canonical V, canonicalArmingOperator_eq_stock _ Q.bank.pose]
  let A := armedPortProjector V.commands.portBank
  let G := V.line.system.left.pull (guideCeiling V u)
  have hE : Commute (Q.base.extras.left.pull A) (Q.base.extras.left.pull G) := by
    apply onTotal (pairTotal Q.base.extras)
    rintro ⟨v,w⟩
    simp only [mul_apply_eq_comp, Q.base.extras.first]
    exact congrArg (fun z => Q.base.extras.pair z w)
      (DFunLike.congr_fun (armedPortProjector_commute_registeredGuide V u).eq v)
  change Commute (Q.base.kit.split.right.pull (Q.base.extras.left.pull A))
    (Q.base.kit.split.right.pull (Q.base.extras.left.pull G))
  apply onTotal (pairTotal Q.base.kit.split)
  rintro ⟨v,w⟩
  simp only [mul_apply_eq_comp, Q.base.kit.split.second]
  exact congrArg (Q.base.kit.split.pair v) (DFunLike.congr_fun hE.eq w)

/-- For the actual installed arm the bare motion and optical control
are supplied. An exact evolution commutant requires commutation with the
remaining paid schedule at each time. -/
theorem installedArmed_commute_evolution_of_paid_remainder (V : Run Q r)
    (hpaid : ∀ q, Commute V.commands.armed (V.engine.schedule q - V.commands.opticalPart q))
    (q : ℝ) :
    Commute (V.engine.parts.left.pull V.commands.armed) (unitaryOp (V.engine.evolution q)) := by
  have ha := installedArmed_eq_canonical V
  rw [ha]
  apply canonicalArmingOperator_commute_evolution _ Q.bank.pose V.engine _ q
  intro s
  rw [← ha]
  exact (instructions_armed_commute_schedule_iff_remainder V.commands s).mpr (hpaid s)

end InstalledGuide

end QG.Scalar.Records
