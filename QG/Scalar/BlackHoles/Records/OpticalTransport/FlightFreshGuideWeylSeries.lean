import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideWeylTest
import QG.Scalar.Scattering.Collision.Occupation.DysonWeights

/-! The genuine native Weyl series of the arbitrary-tail occupied rows. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open QG.Canonical.OldExchange QG.Canonical.RelayBank
open QG.Scalar.Scattering (summable_pow_div_sqrt_factorial)

private def freshGuidePairWithOld {H K M : Hilbert} (S : Split H K M) (a : H.E) : K.E →L[ℂ] M.E :=
  let L : K.E →ₗ[ℂ] M.E := {
    toFun := S.pair a
    map_add' := by
      intro b c
      apply eqByTotal (pairTotal S)
      rintro ⟨v,w⟩
      simp only [inner_add_right, S.inner, mul_add]
    map_smul' := by
      intro z b
      apply eqByTotal (pairTotal S)
      rintro ⟨v,w⟩
      simp only [RingHom.id_apply, inner_smul_right, S.inner, mul_left_comm] }
  L.mkContinuous ‖a‖ fun b => le_of_eq (pairNorm S a b)

private theorem guideFock_exponential_total {H : Hilbert} {I : Set ℕ} (Q : GuideFock H I) :
    Total (fun h : {h : Packet // MemLp h 2 (modes I)} => Q.exponential h.val) := by
  apply (totalSpan _).2
  have he : range (fun h : {h : Packet // MemLp h 2 (modes I)} => Q.exponential h.val) =
      Q.exponential '' {h | MemLp h 2 (modes I)} := by
    ext z
    exact ⟨fun ⟨⟨h,hh⟩,hz⟩ => ⟨h,hh,hz⟩, fun ⟨h,hh,hz⟩ => ⟨⟨h,hh⟩,hz⟩⟩
  rw [he]
  exact Q.dense

theorem eq_of_guide_coherent_probes {H K M : Hilbert} {I : Set ℕ}
    (S : Split H K M) (Q : GuideFock K I) {v w : M.E}
    (h : ∀ a f, MemLp f 2 (modes I) →
      ⟪S.pair a (Q.exponential f),v⟫_ℂ = ⟪S.pair a (Q.exponential f),w⟫_ℂ) :
    v = w := by
  apply eqByTotal (pairTotal S)
  rintro ⟨a,b⟩
  let J := freshGuidePairWithOld S a
  have hJ : J.adjoint v = J.adjoint w := by
    apply eqByTotal (guideFock_exponential_total Q)
    rintro ⟨f,hf⟩
    change ⟪Q.exponential f,J.adjoint v⟫_ℂ = ⟪Q.exponential f,J.adjoint w⟫_ℂ
    rw [J.adjoint_inner_right, J.adjoint_inner_right]
    exact h a f hf
  change ⟪J b,v⟫_ℂ = ⟪J b,w⟫_ℂ
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_right, hJ]

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

/-- The normalized physical displacement has the actual native product
rows as its active occupation coefficients. The seed can carry arbitrary
orthogonal tails and arbitrary off-port occupations. -/
theorem flightFreshGuideProduct_Weyl_series (A : Guides U oldModes oldCount)
    (active tail : t.Port → Wave)
    (hm : ∀ w i, Measurable (freshGuidePacket A active tail w i))
    (hL2 : ∀ w i, MemLp (freshGuidePacket A active tail w i) 2 (modes (range A.freshLine)))
    (u : t.Port) (hf : MemLp (active u) 2 volume)
    (hunit : pair (range A.freshLine) (insertLine (A.freshLine u) (active u))
      (insertLine (A.freshLine u) (active u)) = 1)
    (old : A.old.E) (off : FlightOffGuideWord u) (l : ℕ)
    (hortho : ∀ i, pair (range A.freshLine) (insertLine (A.freshLine u) (active u))
      (freshGuidePacket A active tail (off.fill (0,l)) i) = 0)
    (hnorm : ∀ n, ‖(flightFreshGuideProductWave A active tail (off.fill (n,l))
      (hm _) (hL2 _)).physical old‖ ≤ 1) (z : ℂ) :
    let row := fun n => (flightFreshGuideProductWave A active tail (off.fill (n,l))
      (hm _) (hL2 _)).physical old
    HasSum (fun n : ℕ => (z ^ n / Real.sqrt n.factorial) • row n)
      (Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • active u) (row 0)) := by
  let W := fun n => flightFreshGuideProductWave A active tail (off.fill (n,l)) (hm _) (hL2 _)
  let row := fun n => (W n).physical old
  let term := fun n : ℕ => (z ^ n / Real.sqrt n.factorial) • row n
  let target := Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • active u) (row 0)
  change HasSum term target
  have hs : Summable term := by
    refine Summable.of_norm_bounded (summable_pow_div_sqrt_factorial ‖z‖ (norm_nonneg _)) ?_
    intro n
    dsimp only [term]
    have hk : ‖(Real.sqrt n.factorial : ℂ)‖ = Real.sqrt n.factorial := by
      simp [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [norm_smul, norm_div, norm_pow, hk]
    exact mul_le_of_le_one_right (by positivity) (hnorm n)
  suffices he : (∑' n, term n) = target by exact he ▸ hs.hasSum
  apply eq_of_guide_coherent_probes A.split A.freshFock
  intro probe h hh
  let test := A.split.pair probe (A.freshFock.exponential h)
  let a := freshGuidePortPair A h u (active u)
  have hpair (k : ℕ) : ⟪test,row k⟫_ℂ =
      ⟪probe,old⟫_ℂ * freshGuideCoherentCoeff A h active tail (off.fill (k,l)) := by
    dsimp only [test, row, W, FlightFreshGuideWave.physical]
    rw [A.split.inner, flightFreshGuideProduct_coherentPair_eq_coeff A active tail _ (hm _) (hL2 _) h hh]
  have hrow (n : ℕ) : ⟪test,row n⟫_ℂ =
      (a ^ n / Real.sqrt n.factorial) * ⟪test,row 0⟫_ℂ := by
    rw [hpair n, hpair 0, freshGuideCoherentCoeff_fill]
    dsimp only [a]
    ring
  have htest : ⟪test,target⟫_ℂ = Complex.exp (z * a) * ⟪test,row 0⟫_ℂ :=
    flightFreshGuideProduct_Weyl_coherent A active tail (off.fill (0,l)) (hm _) (hL2 _)
      u (active u) hf hunit hortho old probe h hh z
  have hs' : HasSum (fun n : ℕ => (z * a) ^ n / n.factorial * ⟪test,row 0⟫_ℂ) ⟪test,target⟫_ℂ := by
    rw [htest, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z * a)).mul_right _
  have hterm (n : ℕ) : (innerSL ℂ test) (term n) =
      (z * a) ^ n / n.factorial * ⟪test,row 0⟫_ℂ := by
    have hsqrt : (Real.sqrt n.factorial : ℂ) * (Real.sqrt n.factorial : ℂ) = n.factorial := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
    change ⟪test,(z ^ n / Real.sqrt n.factorial) • row n⟫_ℂ = _
    rw [inner_smul_right, hrow n, ← mul_assoc, div_mul_div_comm, hsqrt, ← mul_pow]
  exact ((innerSL ℂ test).hasSum hs.hasSum).unique (hs'.congr_fun hterm)


end QG.Scalar.Records
