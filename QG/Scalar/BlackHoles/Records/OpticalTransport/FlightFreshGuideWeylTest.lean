import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideInputs
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideCoherentPair
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightGuideHolomorphic

/-! The original guide Weyl on a finite native packet row with no active legs. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open QG.Canonical.OldExchange

private theorem guidePacketPair_add_right {I : Set ℕ} {f a b : Packet}
    (hf : MemLp f 2 (modes I)) (ha : MemLp a 2 (modes I)) (hb : MemLp b 2 (modes I)) :
    pair I f (a + b) = pair I f a + pair I f b := by
  unfold pair
  simp only [Pi.add_apply, mul_add]
  exact integral_add (hf.star.integrable_mul ha) (hf.star.integrable_mul hb)

private theorem guidePacketPair_smul_right (I : Set ℕ) (z : ℂ) (f a : Packet) :
    pair I f (z • a) = z * pair I f a := by
  unfold pair
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, integral_const_mul]

private theorem guidePacketPair_conj (I : Set ℕ) (f a : Packet) :
    conj (pair I f a) = pair I a f := by
  unfold pair
  rw [← integral_conj]
  simp only [map_mul, starRingEnd_self_apply, mul_comm]

theorem guidePacketPair_smul_left (I : Set ℕ) (z : ℂ) (f a : Packet) :
    pair I (z • f) a = conj z * pair I f a := by
  rw [← guidePacketPair_conj, guidePacketPair_smul_right, map_mul, guidePacketPair_conj]

theorem guidePacketPair_add_left {I : Set ℕ} {f a b : Packet}
    (hf : MemLp f 2 (modes I)) (ha : MemLp a 2 (modes I)) (hb : MemLp b 2 (modes I)) :
    pair I (a + b) f = pair I a f + pair I b f := by
  rw [← guidePacketPair_conj, guidePacketPair_add_right hf ha hb, map_add,
    guidePacketPair_conj, guidePacketPair_conj]

theorem insertLine_smul (j : ℕ) (z : ℂ) (f : Wave) :
    insertLine j (z • f) = z • insertLine j f := by
  funext p
  by_cases hp : p.1 = j <;> simp [insertLine, hp]

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

/-- The original normalized Weyl orbit of an orthogonal seed on
a coherent probe, given invariance of the probe under the orthogonal shift. -/
theorem freshGuide_Weyl_coherent_of_shift (A : Guides U oldModes oldCount)
    {w : FlightGuideWord t} (B : FlightFreshGuideWave A w)
    (u : t.Port) (f : Wave) (hf : MemLp f 2 volume)
    (hunit : pair (range A.freshLine) (insertLine (A.freshLine u) f)
      (insertLine (A.freshLine u) f) = 1)
    (hshift : ∀ (g : Packet) (h : Packet), MemLp g 2 (modes (range A.freshLine)) →
      MemLp h 2 (modes (range A.freshLine)) →
      (∃ z : ℂ, g = z • insertLine (A.freshLine u) f) →
      ⟪A.freshFock.exponential (g + h),B.fresh⟫_ℂ = ⟪A.freshFock.exponential h,B.fresh⟫_ℂ)
    (old probe : A.old.E) (h : Packet) (hh : MemLp h 2 (modes (range A.freshLine))) (z : ℂ) :
    let test := A.split.pair probe (A.freshFock.exponential h)
    ⟪test, Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • f) (B.physical old)⟫_ℂ =
      Complex.exp (z * freshGuidePortPair A h u f) * ⟪test,B.physical old⟫_ℂ := by
  let I := range A.freshLine
  let F := insertLine (A.freshLine u) f
  let test := A.split.pair probe (A.freshFock.exponential h)
  let seed := B.physical old
  have hf' : MemLp F 2 (modes I) := insertLine_memLp (mem_range_self _) hf
  have hw : U.modes u ((-z) • f) test =
      A.split.pair probe (A.freshFock.displace ((-z) • F) (A.freshFock.exponential h)) := by
    change unitaryOp (U.modes u ((-z) • f)) (A.split.pair probe (A.freshFock.exponential h)) = _
    rw [A.freshAction u _ (hf.const_smul (-z)), A.split.second, insertLine_smul]
    rfl
  have him : pair I ((-z) • F) ((-z) • F) = (‖z‖ ^ 2 : ℝ) := by
    rw [guidePacketPair_smul_right, guidePacketPair_smul_left, hunit, mul_one, map_neg,
      neg_mul_neg, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hpair := hshift ((-z) • F) h (hf'.const_smul (-z)) hh ⟨-z, rfl⟩
  have hW := A.freshFock.ordinary ((-z) • F) h (hf'.const_smul (-z)) hh
  rw [him, guidePacketPair_smul_left, map_neg] at hW
  have hfactor :
      (Real.exp (‖z‖ ^ 2 / 2) : ℂ) *
        conj (Complex.exp (-(‖z‖ ^ 2 : ℝ) / 2 - -conj z * pair I F h)) =
        Complex.exp (z * pair I h F) := by
    rw [Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [map_sub, map_neg, map_div₀, map_mul, map_pow, map_ofNat, starRingEnd_self_apply,
      guidePacketPair_conj, Complex.conj_ofReal]
    ring
  change ⟪test, Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • f) seed⟫_ℂ =
    Complex.exp (z * pair I h F) * ⟪test,seed⟫_ℂ
  rw [← Complex.coe_smul, inner_smul_right]
  have hadj := (unitaryOp (U.modes u (z • f))).adjoint_inner_left seed test
  rw [guideModes_adjoint_neg u _ (hf.const_smul z), ← neg_smul] at hadj
  change ⟪U.modes u ((-z) • f) test,seed⟫_ℂ = ⟪test,U.modes u (z • f) seed⟫_ℂ at hadj
  rw [← hadj, hw, hW]
  change (Real.exp (‖z‖ ^ 2 / 2) : ℂ) *
      ⟪A.split.pair probe (Complex.exp _ • A.freshFock.exponential ((-z) • F + h)),
        A.split.pair old B.fresh⟫_ℂ =
    Complex.exp (z * pair I h F) * ⟪A.split.pair probe (A.freshFock.exponential h),
      A.split.pair old B.fresh⟫_ℂ
  rw [A.split.inner, A.split.inner, inner_smul_left, hpair, ← hfactor]
  ring

/-- On coherent probes the normalized physical Weyl orbit of an
orthogonal seed acquires exactly the active exponential coefficient. -/
theorem flightFreshGuideProduct_Weyl_coherent (A : Guides U oldModes oldCount)
    (active tail : t.Port → Wave) (w : FlightGuideWord t)
    (hm : ∀ i, Measurable (freshGuidePacket A active tail w i))
    (hL2 : ∀ i, MemLp (freshGuidePacket A active tail w i) 2 (modes (range A.freshLine)))
    (u : t.Port) (f : Wave) (hf : MemLp f 2 volume)
    (hunit : pair (range A.freshLine) (insertLine (A.freshLine u) f)
      (insertLine (A.freshLine u) f) = 1)
    (hortho : ∀ i, pair (range A.freshLine) (insertLine (A.freshLine u) f)
      (freshGuidePacket A active tail w i) = 0)
    (old probe : A.old.E) (h : Packet) (hh : MemLp h 2 (modes (range A.freshLine))) (z : ℂ) :
    let B := flightFreshGuideProductWave A active tail w hm hL2
    let test := A.split.pair probe (A.freshFock.exponential h)
    ⟪test, Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • f) (B.physical old)⟫_ℂ =
      Complex.exp (z * freshGuidePortPair A h u f) * ⟪test,B.physical old⟫_ℂ := by
  refine freshGuide_Weyl_coherent_of_shift A _ u f hf hunit ?_ old probe h hh z
  rintro g h hg hh ⟨a, rfl⟩
  rw [flightFreshGuideProduct_coherentPair A active tail w hm hL2 _ (hg.add hh),
    flightFreshGuideProduct_coherentPair A active tail w hm hL2 _ hh]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [guidePacketPair_add_left (hL2 i) hg hh, guidePacketPair_smul_left,
    hortho i, mul_zero, zero_add]


end QG.Scalar.Records
