import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideProduct

/-! Free retiming of the original simultaneous fresh guide row. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.OldExchange

private theorem freshForward_prod {n : ℕ} (p : QG.Canonical.OldExchange.Sector n) (s : ℝ) :
    (∏ i, forward 1 s |(p i).2|) = forward 1 s (energy p) := by
  unfold forward
  rw [← Complex.exp_sum]
  congr 1
  simp only [energy, div_one, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Retiming each packet through the same free group transports the full
symmetrized list by the total free energy, with all slot phases retained. -/
theorem freshGuideProduct_retime {n : ℕ} {a b : Fin n → Packet} (s : ℝ) (phase : Fin n → ℂ)
    (h : ∀ i p, b i p = phase i * (forward 1 s |p.2| * a i p))
    (p : QG.Canonical.OldExchange.Sector n) :
    freshGuideProduct b p =
      (∏ i, phase i) * (forward 1 s (energy p) * freshGuideProduct a p) := by
  unfold freshGuideProduct
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [h, Finset.prod_mul_distrib, Equiv.prod_comp, freshForward_prod]

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

theorem detuned_retime_fresh (L : Route t) (u : t.Port) (q s k : ℝ) (n : ℕ) (hk : 0 ≤ k) :
    detuned L u (q + s) n k =
      cis (s * price t u) * (forward 1 s |k| * detuned L u q n k) := by
  simp only [detuned, cis, forward, div_one, abs_of_nonneg hk]
  have h : (Complex.I : ℂ) * ((-k * L.slit.G (L.m (L.recv u)) (4 * Lw d R) -
      (k - price t u) * (q + s - L.recv u) : ℝ) : ℂ) =
      Complex.I * (s * price t u : ℝ) + -Complex.I * (s * k : ℝ) +
      Complex.I * ((-k * L.slit.G (L.m (L.recv u)) (4 * Lw d R) -
        (k - price t u) * (q - L.recv u) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_add]
  ring

/-- With the same old factor, a common free retiming of the input packet
list induces exactly the native fresh retiming on the reconstructed row. -/
theorem flightFreshGuideProductWave_retime (A : Guides U oldModes oldCount)
    (a₀ b₀ a₁ b₁ : t.Port → Wave) (w : FlightGuideWord t)
    (hm₀ : ∀ i, Measurable (freshGuidePacket A a₀ b₀ w i))
    (hL₀ : ∀ i, MemLp (freshGuidePacket A a₀ b₀ w i) 2 (modes (range A.freshLine)))
    (hm₁ : ∀ i, Measurable (freshGuidePacket A a₁ b₁ w i))
    (hL₁ : ∀ i, MemLp (freshGuidePacket A a₁ b₁ w i) 2 (modes (range A.freshLine)))
    (old : A.old.E) (s : ℝ) (phase : Fin w.totalDegree → ℂ)
    (h : ∀ i p, freshGuidePacket A a₁ b₁ w i p =
      phase i * (forward 1 s |p.2| * freshGuidePacket A a₀ b₀ w i p)) :
    let B₀ := flightFreshGuideProductWave A a₀ b₀ w hm₀ hL₀
    let B₁ := flightFreshGuideProductWave A a₁ b₁ w hm₁ hL₁
    B₁.physical old = A.split.pair old
      ((∏ i, phase i) • A.freshFock.price.bounded (forward 1 s) B₀.fresh) := by
  dsimp only [FlightFreshGuideWave.physical]
  congr 1
  apply FlightFreshGuideWave.fresh_retime
  refine ae_of_all _ fun p => ?_
  simp only [flightFreshGuideProductWave, Pi.smul_apply, smul_eq_mul, freshGuideProduct_retime s phase h p]
  ring

end QG.Scalar.Records
