import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideProduct
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideWeylSeries

/-! Coherent probes of the full original receiver packet list. -/

noncomputable section
open Set MeasureTheory
open scoped Classical InnerProductSpace
open QG.Scalar.Scattering (summable_pow_div_sqrt_factorial)

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.OldExchange hiding Mode
open QG.Canonical.GuideOffset (Mode)
open QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

variable (A : Guides U oldModes oldCount) (dates : t.Port → ℝ) (n : FlightReceiverGuideWord t)
variable (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)

def flightReceiverGuideCoeff (h : Packet) : ℂ :=
  ∏ j : t.Port × Mode R,
    freshGuidePortPair A h j.1 (D₀.G j.1 j.2 (dates j.1)) ^ n j.1 j.2 /
      Real.sqrt (n j.1 j.2).factorial

/-- Exact coherent coefficient of an arbitrary retained occupation
in the installed receiver list, with every mode factorial retained. -/
theorem flightReceiverGuideRow_coherent (h : Packet) (hh : MemLp h 2 (modes (range A.freshLine))) :
    ⟪A.freshFock.exponential h,(flightReceiverGuideRow A dates n hR hgap).fresh⟫_ℂ =
      flightReceiverGuideCoeff A dates n h := by
  rw [freshGuide_coherentPair_of_product (flightReceiverGuideRow A dates n hR hgap)
    (flightReceiverGuidePacket A dates n) (receiverGuidePacket_memLp A dates n)
    (show 0 < receiverGuideMultiplicity n by unfold receiverGuideMultiplicity; positivity) rfl h hh]
  unfold flightReceiverGuideCoeff receiverGuideMultiplicity
  rw [Real.sqrt_prod _ (fun _ _ => by positivity), Complex.ofReal_prod, Finset.prod_div_distrib]
  congr 1
  let f := fun s : n.Slots => freshGuidePortPair A h s.1.1 (D₀.G s.1.1 s.1.2 (dates s.1.1))
  change (∏ i, f (n.slotEquiv i)) = _
  rw [Equiv.prod_comp n.slotEquiv f, Fintype.prod_sigma]
  simp only [f, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Replace only the active modal occupation of the selected port. -/
def FlightReceiverGuideWord.putActive (u : t.Port) (a : ℕ) : FlightReceiverGuideWord t :=
  fun v m => if (v,m) = (u,0) then a else n v m

@[simp] theorem FlightReceiverGuideWord.putActive_eq (u : t.Port) :
    n.putActive u (n u 0) = n := by
  funext v m
  by_cases he : (v,m) = (u,0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp [putActive]
  · exact ite_eq_right he

theorem flightReceiverGuideCoeff_putActive (h : Packet) (u : t.Port) (k : ℕ) :
    flightReceiverGuideCoeff A dates (n.putActive u k) h =
      (freshGuidePortPair A h u (D₀.G u 0 (dates u)) ^ k / Real.sqrt k.factorial) *
        flightReceiverGuideCoeff A dates (n.putActive u 0) h := by
  let a := fun j : t.Port × Mode R => freshGuidePortPair A h j.1 (D₀.G j.1 j.2 (dates j.1))
  let f := fun (k : ℕ) (j : t.Port × Mode R) =>
    a j ^ (n.putActive u k j.1 j.2) / Real.sqrt (n.putActive u k j.1 j.2).factorial
  change (∏ j, f k j) = (a (u,0) ^ k / Real.sqrt k.factorial) * ∏ j, f 0 j
  rw [← Finset.mul_prod_erase _ (f k) (Finset.mem_univ (u,0)),
    ← Finset.mul_prod_erase _ (f 0) (Finset.mem_univ (u,0))]
  simp only [f, FlightReceiverGuideWord.putActive, ite_true, pow_zero, Nat.factorial_zero,
    Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.ne_of_mem_erase hj), ite_eq_right (Finset.ne_of_mem_erase hj)]

/-- With the active occupation zero, no retained slot has any overlap
with the active packet, irrespective of its specific nonzero mode. -/
theorem receiverGuideBlankPacket_orthogonal (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (u : t.Port)
    (i : Fin (n.putActive u 0).counts.totalDegree) :
    pair (range A.freshLine) (insertLine (A.freshLine u) (D₀.G u 0 (dates u)))
      (flightReceiverGuidePacket A dates (n.putActive u 0) i) = 0 := by
  let s := (n.putActive u 0).slotEquiv i
  let j := s.1
  have he : j ≠ (u,0) := by
    intro h
    have hpos : s.2.val < n.putActive u 0 j.1 j.2 := s.2.isLt
    simp [h, FlightReceiverGuideWord.putActive] at hpos
  change pair (range A.freshLine) (insertLine (A.freshLine u) (D₀.G u 0 (dates u)))
    (insertLine (A.freshLine j.1) (D₀.G j.1 j.2 (dates j.1))) = 0
  by_cases hj : j.1 = u
  · rw [hj, insertLine_pair_of_positiveBand (mem_range_self (f := A.freshLine) u)
      ((flightReceiverGuideMode D₀ hR hgap u (dates u)).1 0)
      ((flightReceiverGuideMode D₀ hR hgap u (dates u)).1 j.2),
      (D₀.basis u (dates u)).2.1, ite_eq_right (fun h => he (Prod.ext hj h.symm))]
  · exact insertLine_pair_ne _ (fun h => hj (A.freshLine.injective h).symm) _ _

/-- The native coherent expansion holds with arbitrary actual retained
mode multiplicities, including several distinct modes at one port. -/
theorem flightReceiverGuide_Weyl_series (u : t.Port) (old : A.old.E)
    (hnorm : ∀ k, ‖(flightReceiverGuideRow A dates (n.putActive u k) hR hgap).physical old‖ ≤ 1)
    (z : ℂ) :
    let B := fun k => flightReceiverGuideRow A dates (n.putActive u k) hR hgap
    let f := D₀.G u 0 (dates u)
    HasSum (fun k : ℕ => (z ^ k / Real.sqrt k.factorial) • (B k).physical old)
      (Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • f) ((B 0).physical old)) := by
  let B := fun k => flightReceiverGuideRow A dates (n.putActive u k) hR hgap
  let row := fun k => (B k).physical old
  let f := D₀.G u 0 (dates u)
  let I := range A.freshLine
  let F := insertLine (A.freshLine u) f
  let term := fun k : ℕ => (z ^ k / Real.sqrt k.factorial) • row k
  let target := Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • f) (row 0)
  change HasSum term target
  have hf : MemLp f 2 volume := (A.freshBand u (dates u) 0).1
  have hunit : pair I F F = 1 := by
    rw [insertLine_pair_of_positiveBand (mem_range_self (f := A.freshLine) u)
      ((flightReceiverGuideMode D₀ hR hgap u (dates u)).1 0)
      ((flightReceiverGuideMode D₀ hR hgap u (dates u)).1 0)]
    exact ((D₀.basis u (dates u)).2.1 0 0).trans (ite_eq_left rfl)
  have hs : Summable term := by
    refine Summable.of_norm_bounded (summable_pow_div_sqrt_factorial ‖z‖ (norm_nonneg _)) ?_
    intro k
    dsimp only [term]
    have hk : ‖(Real.sqrt k.factorial : ℂ)‖ = Real.sqrt k.factorial := by
      simp [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [norm_smul, norm_div, norm_pow, hk]
    exact mul_le_of_le_one_right (by positivity) (hnorm k)
  suffices he : (∑' k, term k) = target by exact he ▸ hs.hasSum
  apply eq_of_guide_coherent_probes A.split A.freshFock
  intro probe h hh
  let test := A.split.pair probe (A.freshFock.exponential h)
  let a := freshGuidePortPair A h u f
  have hpair (k : ℕ) : ⟪test,row k⟫_ℂ =
      ⟪probe,old⟫_ℂ * flightReceiverGuideCoeff A dates (n.putActive u k) h := by
    dsimp only [test, row, B, FlightFreshGuideWave.physical]
    rw [A.split.inner, flightReceiverGuideRow_coherent A dates _ hR hgap h hh]
  have hrow (k : ℕ) : ⟪test,row k⟫_ℂ =
      (a ^ k / Real.sqrt k.factorial) * ⟪test,row 0⟫_ℂ := by
    rw [hpair k, hpair 0, flightReceiverGuideCoeff_putActive]
    dsimp only [a, f]
    ring
  have htest : ⟪test,target⟫_ℂ = Complex.exp (z * a) * ⟪test,row 0⟫_ℂ := by
    refine freshGuide_Weyl_coherent_of_shift A (B 0) u f hf hunit ?_ old probe h hh z
    rintro g j hg hj ⟨v, rfl⟩
    have hop := receiverGuideBlankPacket_orthogonal A dates n hR hgap u
    let s := n.putActive u 0
    have he :
        (flightReceiverGuideRow A dates s hR hgap).wave =
          (Real.sqrt (s.counts.totalDegree.factorial * receiverGuideMultiplicity s) : ℂ)⁻¹ •
            freshGuideProduct (flightReceiverGuidePacket A dates s) := rfl
    have hm : 0 < receiverGuideMultiplicity s := by unfold receiverGuideMultiplicity; positivity
    have hL2 := receiverGuidePacket_memLp A dates s
    change ⟪A.freshFock.exponential (v • F + j),(B 0).fresh⟫_ℂ =
      ⟪A.freshFock.exponential j,(B 0).fresh⟫_ℂ
    rw [freshGuide_coherentPair_of_product (B 0) _ hL2 hm he _ (hg.add hj),
      freshGuide_coherentPair_of_product (B 0) _ hL2 hm he _ hj]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [guidePacketPair_add_left (hL2 i) hg hj, guidePacketPair_smul_left,
      hop i, mul_zero, zero_add]
  have hs' : HasSum (fun k : ℕ => (z * a) ^ k / k.factorial * ⟪test,row 0⟫_ℂ)
      ⟪test,target⟫_ℂ := by
    rw [htest, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z * a)).mul_right _
  have hterm (k : ℕ) : (innerSL ℂ test) (term k) =
      (z * a) ^ k / k.factorial * ⟪test,row 0⟫_ℂ := by
    have hsqrt : (Real.sqrt k.factorial : ℂ) * (Real.sqrt k.factorial : ℂ) = k.factorial := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
    change ⟪test,(z ^ k / Real.sqrt k.factorial) • row k⟫_ℂ = _
    rw [inner_smul_right, hrow k, ← mul_assoc, div_mul_div_comm, hsqrt, ← mul_pow]
  exact ((innerSL ℂ test).hasSum hs.hasSum).unique (hs'.congr_fun hterm)


end QG.Scalar.Records
