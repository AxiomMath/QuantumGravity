import QG.Scalar.Measurements.Survey.Apparatus.NativeReaderTerminal
import QG.Witness.Frames

/-! Conditional reader stocks and the price at each reached switch prefix. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.NativeReaderAdmission

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
  QG.Witness QG.Recognition
open QG.ScalarModel.Stations (Record)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- Normalize the full post-pilot branch with its own strictly positive
weight. There is no lower bound on that weight. -/
theorem reached_stock {pilot : State x.H} {r : Record}
    (hp : 0 < T.probability pilot r) :
    ∃ stock : State x.H, ReaderAdmission.Reached (T := T) pilot stock r := by
  let A := T.outcome r
  let p := T.probability pilot r
  let a := (Real.sqrt p)⁻¹
  have hs : HasSum (fun n => ‖A (pilot.vec n)‖ ^ 2) p := by
    have hOne : sandwich A (1 : Op x.H) = A.adjoint * A := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    simpa only [p, PilotPlan.probability, one_apply_eq_self, inner_self_eq_norm_sq,
      ← RCLike.re_to_complex, hOne] using Complex.hasSum_re (sandwichSum pilot A (1 : Op x.H))
  have ha : a ^ 2 * p = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have ha_nonneg : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let stock : State x.H := {
    vec n := (a : ℂ) • A (pilot.vec n)
    trace_one := by
      have hh := hs.mul_left (a ^ 2)
      rw [ha] at hh
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha_nonneg,
        mul_pow] using hh }
  refine ⟨stock, hp, fun B => ?_⟩
  change pilot.read (sandwich A B) = p • stock.read B
  rw [← (sandwichSum pilot A B).tsum_eq, Complex.real_smul]
  simp only [stock, Density.read, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    tsum_mul_left, ← mul_assoc]
  have hpaa : (p : ℂ) * (a : ℂ) * (a : ℂ) = 1 := by
    exact_mod_cast (show p * a * a = 1 by rw [mul_assoc, ← pow_two, mul_comm, ha])
  rw [hpaa, one_mul]

/-- Reach the actual pilot input by the complete write, field reduction
and signed wait. This uses the writer's original channel on the message. -/
theorem exists_atPilot (W : Writer w S P A E β L C) (input : State k.Message) :
    ∃ pilot : State x.H, Reduced (atPilot T W) input pilot := by
  obtain ⟨written, hwritten⟩ :=
    channelState (WriterAdmission.jointChannel W (3*L*W.σ)) input
  obtain ⟨field, hfield⟩ := channelState W.lab.split.left written
  let U := x.wait (L*(T.ready-3*W.σ))
  obtain ⟨pilot, hpilot⟩ := channelState (rotation U) field
  refine ⟨pilot, fun B => ?_⟩
  rw [← hpilot, rotationPull, ← hfield, ← hwritten, WriterAdmission.jointPull]
  rfl

variable (D : Reader w S A T)

/-- The normalized conditional stock driven on the full physical
apparatus at the indicated stop. -/
def prefixStock (M : Mask) (r : Record) (stock : State x.H) (t : ℝ) : State D.lab.H :=
  Classical.choose (channelState (terminalChannel D (D.U M r t)) stock)

theorem prefixStock_reduced (M : Mask) (r : Record) (stock : State x.H) (t : ℝ) :
    Reduced (ReaderAdmission.readerPrefix D M r t) stock (prefixStock D M r stock t) := by
  intro B
  have h := Classical.choose_spec (channelState (terminalChannel D (D.U M r t)) stock) B
  rw [terminalChannel_pull] at h
  exact h.symm

/-- The physical mean and bounded drive expectation at every stop,
for the peak field of this exact request. -/
def PrefixEnergy (Q : ReaderAdmission.FreeCharge D) (M : Mask) (r : Record)
    (stock : State x.H) (peak : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (L*T.finish) (L*P.time),
    let σ := prefixStock D M r stock t
    σ.mean Q.total ≠ ⊤ ∧
      stateMean σ Q.total + |(σ.read (receiveDrive D M r t)).re| ≤ peak

/-- Bounds on the physical field and apparatus at the same stop give
the peak for the total free charge including the actual drive. -/
theorem prefixEnergy_of_totalPrice (Q : ReaderAdmission.FreeCharge D) (M : Mask) (r : Record)
    (stock : State x.H) {B K : ℝ}
    (energy : ∀ t ∈ Set.Icc (L*T.finish) (L*P.time),
      TotalPrice D.lab (prefixStock D M r stock t) B)
    (control : ∀ t ∈ Set.Icc (L*T.finish) (L*P.time), ‖receiveDrive D M r t‖ ≤ K) :
    PrefixEnergy D Q M r stock (B + K) := by
  intro t ht
  let σ := prefixStock D M r stock t
  obtain ⟨ρ, τ, hρ, hτ, htotal, hB⟩ := energy t ht
  have hm : σ.mean Q.total ≤ ENNReal.ofReal B := (Q.mean σ ρ τ hρ hτ).trans_le htotal
  have hd : |(σ.read (receiveDrive D M r t)).re| ≤ K :=
    (Complex.abs_re_le_norm _).trans ((readBound _ _).trans (control t ht))
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm, add_le_add ?_ hd⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hB)

/-- The original blank bill at each stop has the actual pilot weight
times the normalized branch bill. The wait still acts on the writer stock. -/
theorem blank_work_at_prefix (W : Writer w S P A E β L C) (M : Mask) (r : Record)
    {blank stock : State x.H} (hblank : Reduced (waitMap x (L*T.ready)) W.field blank)
    (reached : ReaderAdmission.Reached (T := T) blank stock r) (t : ℝ) :
    billedWork (receiveDrive D M r)
      (fun s => waitMap x (L*T.ready) ∘ oneKraus (T.outcome r) ∘ ReaderAdmission.readerPrefix D M r s)
      W.field (L*T.finish) (L*P.time) t =
        ENNReal.ofReal (T.probability blank r) * ReaderAdmission.work D M r stock t := by
  rw [billedWork_reduced _ _ _ _ _ hblank]
  exact reached.partialWork D M t

private theorem work_finite (M : Mask) (r : Record) (stock : State x.H)
    (trace : PowerTrace (receiveDrive D M r) (ReaderAdmission.readerPrefix D M r)
      (L*T.finish) (L*P.time)) :
    ReaderAdmission.work D M r stock (L*P.time) ≠ ⊤ := by
  unfold ReaderAdmission.work billedWork inputWork operatorInputWork
  rw [min_self]
  exact (max_lt (trace.reached stock).lintegral_lt_top
    (trace.operatorReached stock).lintegral_lt_top).ne

/-- Price the exact request using the physical prefix trace and the
whole-laboratory energy on the same normalized reached stock. -/
theorem quote_of_prefix_energy (Q : ReaderAdmission.FreeCharge D) (M : Mask) (r : Record)
    {pilot stock : State x.H} {peak : ℝ}
    (reached : ReaderAdmission.Reached (T := T) pilot stock r)
    (trace : PowerTrace (receiveDrive D M r) (ReaderAdmission.readerPrefix D M r)
      (L*T.finish) (L*P.time))
    (energy : PrefixEnergy D Q M r stock peak) :
    ReaderAdmission.Quote D Q M r pilot stock peak := by
  refine ⟨reached, trace, work_finite D M r stock trace, fun t ht => ?_⟩
  let σ := prefixStock D M r stock t
  obtain ⟨ρ, hρ⟩ := channelState D.lab.split.left σ
  obtain ⟨τ, hτ⟩ := channelState D.lab.split.right σ
  exact ⟨σ, ρ, τ, prefixStock_reduced D M r stock t, fun B => (hρ B).symm,
    fun B => (hτ B).symm, energy t ht⟩

end QG.Scalar.Laboratory.NativeReaderAdmission
