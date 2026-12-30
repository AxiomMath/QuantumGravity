import QG.Scalar.Laboratory.Controls.LabPacketEnergy
import QG.Scalar.Laboratory.Dials.DialVacuumExcitation
import QG.Scalar.Laboratory.Controls.LabCutoffLowWait

/-! A common sharp free-energy cut for the original finite dial stock. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical.Timing ContinuousLinearMap
open ScalarModel.Lab (excite finitePacket Frequency Forty)
open private dropSlot_quasiMeasurePreserving from QG.Scalar.Laboratory.Dials.DialVacuumExcitation

variable {c : Constants} {x : Realized c} {r : ℕ}

private theorem labEnergyCutoff_mono {a b : ℝ} (hab : a ≤ b) {v : x.H.E}
    (hv : x.F.energy.P (Iic a) v = v) : x.F.energy.P (Iic b) v = v := by
  apply (labEnergyCutoff_iff_wave x b v).mpr
  intro n
  filter_upwards [(labEnergyCutoff_iff_wave x a v).mp hv n] with k hk h
  exact hk (hab.trans_lt h)

/-- The physical one-particle insertion increases a sharp cap by at most
`c.hbar * R` when its mode vanishes above momentum radius `R`. -/
theorem labExcite_energyCutoff {f : Amp} {D R : ℝ}
    (hf : ∀ k, R < ‖k‖ → f k = 0) {v u : x.H.E}
    (hv : x.F.energy.P (Iic D) v = v) (hu : excite x f v u) :
    x.F.energy.P (Iic (D + c.hbar * R)) u = u := by
  apply (labEnergyCutoff_iff_wave x _ u).mpr
  intro n
  cases n with
  | zero =>
    filter_upwards [hu.1] with k hk _
    exact hk
  | succ n =>
    have hDrop : ∀ᵐ k : Shell (n+1) ∂volume, ∀ i : Fin (n+1),
        D < (freeTotal c.hbar (k ∘ i.succAbove)).1 →
          x.F.wave n v (k ∘ i.succAbove) = 0 := by
      apply ae_all_iff.mpr
      intro i
      exact (dropSlot_quasiMeasurePreserving n i).ae ((labEnergyCutoff_iff_wave x D v).mp hv n)
    filter_upwards [hu.2 n, hDrop] with k hk hDrop h
    funext a
    rw [hk a]
    suffices hSum : (∑ i : Fin (n+1), f (k i) (a i) *
        x.F.wave n v (k ∘ i.succAbove) (a ∘ i.succAbove)) = 0 by rw [hSum, mul_zero, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : R < ‖k i‖
    · simp only [hf _ hi, Pi.zero_apply, zero_mul]
    · have hadd : (freeTotal c.hbar k).1 =
          c.hbar * ‖k i‖ + (freeTotal c.hbar (k ∘ i.succAbove)).1 := by
        simp only [freeTotal_time, Function.comp_apply]
        exact Fin.sum_univ_succAbove _ i
      have hslot : c.hbar * ‖k i‖ ≤ c.hbar * R :=
        mul_le_mul_of_nonneg_left (le_of_not_gt hi) c.quantum.le
      have hrest : D < (freeTotal c.hbar (k ∘ i.succAbove)).1 := by linarith
      simp only [hDrop i hrest, Pi.zero_apply, mul_zero]

/-- The original real conjugation preserves each sharp free-energy band,
since reversing all spatial momenta preserves the original total energy. -/
theorem labEnergyCutoff_mate {D : ℝ} {v : x.H.E}
    (hv : x.F.energy.P (Iic D) v = v) :
    x.F.energy.P (Iic D) (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate v := by
  apply (labEnergyCutoff_iff_wave x D _).mpr
  intro n
  let hneg := (volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg volume)).quasiMeasurePreserving
  filter_upwards [QG.Scalar.Binding.vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
    hneg.ae ((labEnergyCutoff_iff_wave x D v).mp hv n)] with k hk hneg hD
  rw [hk]
  have hsame : (freeTotal c.hbar (-k)).1 = (freeTotal c.hbar k).1 := by
    simp only [freeTotal_time, Pi.neg_apply, norm_neg]
  have hz : x.F.wave n v (-k) = 0 := hneg (hsame.symm ▸ hD)
  funext i
  simp only [mateSector, hz, Pi.zero_apply, map_zero]

/-- A basis of the actual finite range of the bank projection gives a
single closed energy cut for every vector in the projected stock. -/
theorem labDialBank_stockEnergyCutoff (B : DialBank x r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v := by
  let S := LinearMap.range B.Q.toLinearMap
  let : Module.Finite ℂ S := B.finite.2.2.1
  let b := Module.finBasis ℂ S
  have hPacket (i : Fin (Module.finrank ℂ S)) : finitePacket x (b i : x.H.E) := by
    obtain ⟨u, hu⟩ := (b i).property
    change B.Q u = (b i : x.H.E) at hu
    rw [← hu]
    exact B.finite.2.2.2 u
  choose R hR hFix using fun i => labFinitePacket_energyCutoff x (hPacket i)
  let D := ∑ i, R i
  have hD (i : Fin (Module.finrank ℂ S)) : R i ≤ D :=
    Finset.single_le_sum (fun i _ => hR i) (Finset.mem_univ i)
  refine ⟨D, Finset.sum_nonneg (fun i _ => hR i), fun v => ?_⟩
  let z : S := ⟨B.Q v, ⟨v, rfl⟩⟩
  have hz : (∑ i, b.repr z i • (b i : x.H.E)) = B.Q v := by
    change (∑ i, b.repr z i • S.subtype (b i)) = S.subtype z
    simpa only [map_sum, map_smul] using congrArg S.subtype (b.sum_repr z)
  rw [← hz, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, labEnergyCutoff_mono (hD i) (hFix i)]

/-- One radius bounds all original smooth dial modes in the selected bank.
The cap for every ordinary and reflected row is the stock cap plus
`c.hbar` times that radius. Both constants are chosen for the fixed bank. -/
theorem labDialBank_columnEnergyCutoff (B : DialBank x r) :
    ∃ D R : ℝ, 0 ≤ D ∧ 0 ≤ R ∧
      (∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v) ∧
      (∀ s k z, R < ‖z‖ → B.f s k z = 0) ∧
      ∀ s k v,
        x.F.energy.P (Iic (D + c.hbar * R)) (B.V s k v) = B.V s k v ∧
        x.F.energy.P (Iic (D + c.hbar * R)) (x.θ.boundary.symmetry.mate (B.V s k v)) =
          x.θ.boundary.symmetry.mate (B.V s k v) := by
  let : Finite Preset := Fields.preset_finite
  let : Fintype Preset := Fintype.ofFinite _
  have hmode (i : Preset × Frequency r) :
      ∃ R : ℝ, 0 ≤ R ∧ ∀ z, R < ‖z‖ → B.f i.1 i.2 z = 0 := by
    obtain ⟨_, _, lo, hi, hlo, hhi, hz⟩ := (B.smooth i.1 i.2).1
    exact ⟨hi, hlo.le.trans hhi.le, fun z h => hz z (fun hz => h.not_ge hz.2)⟩
  choose R hR hmode using hmode
  let U := ∑ i, R i
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => hR i)
  have hmode' (s : Preset) (k : Frequency r) (z : Space3) (hz : U < ‖z‖) : B.f s k z = 0 :=
    hmode (s, k) z ((Finset.single_le_sum (fun i _ => hR i) (Finset.mem_univ (s,k))).trans_lt hz)
  obtain ⟨D, hD, hQ⟩ := labDialBank_stockEnergyCutoff B
  refine ⟨D, U, hD, hU, hQ, hmode', fun s k v => ?_⟩
  have h := labExcite_energyCutoff (hmode' s k) (hQ v) (B.one s k v)
  exact ⟨h, labEnergyCutoff_mate h⟩

/-- The self-adjoint addressed dial has range in the cutoff whenever all
of its ordinary and reflected rows are fixed by the same projection. -/
theorem labConjugateRows_energyCutoff_range (B : DialBank x r) {d : Op x.H}
    (hd : conjugateRows B d) {D : ℝ}
    (hcol : ∀ s k v, x.F.energy.P (Iic D) (B.V s k v) = B.V s k v ∧
      x.F.energy.P (Iic D) (x.θ.boundary.symmetry.mate (B.V s k v)) =
        x.θ.boundary.symmetry.mate (B.V s k v)) :
    range d ⊆ range (x.F.energy.P (Iic D)) := by
  let P := x.F.energy.P (Iic D)
  let T := x.θ.boundary.symmetry
  have hP : P.adjoint = P := (x.F.energy.symm _ measurableSet_Iic).adjoint_eq
  have hOrth (v u : x.H.E) (hu : P u = u) : ⟪v - P v, u⟫_ℂ = 0 := by
    rw [inner_sub_left, ← adjoint_inner_right P v u, hP, hu, sub_self]
  have hann (v : x.H.E) : d (v - P v) = 0 := by
    apply hd.2.2.2
    intro s k
    constructor <;> apply ext_inner_right ℂ <;> intro u
    · rw [adjoint_inner_left, inner_zero_left]
      exact hOrth v _ (hcol s k u).1
    · rw [adjoint_inner_left, inner_zero_left]
      change ⟪T.mate (v - P v), B.V s k u⟫_ℂ = 0
      calc
        _ = ⟪T.mate (v - P v), T.mate (T.mate (B.V s k u))⟫_ℂ :=
          congrArg (fun z => ⟪T.mate (v - P v), z⟫_ℂ) (T.involutive (B.V s k u)).symm
        _ = _ := by rw [T.anti, hOrth v _ (hcol s k u).2, map_zero]
  have hdP (v : x.H.E) : d v = d (P v) := by
    simpa only [map_sub, sub_eq_zero] using hann v
  rintro _ ⟨v, rfl⟩
  refine ⟨d v, ?_⟩
  apply ext_inner_right ℂ
  intro u
  change ⟪P (d v), u⟫_ℂ = ⟪d v, u⟫_ℂ
  calc
    _ = ⟪d v, P u⟫_ℂ := by rw [← adjoint_inner_right P (d v) u, hP]
    _ = ⟪v, d (P u)⟫_ℂ := by
      simpa only [hd.1.adjoint_eq] using adjoint_inner_left d (P u) v
    _ = ⟪v, d u⟫_ℂ := by rw [← hdP u]
    _ = _ := by simpa only [hd.1.adjoint_eq] using (adjoint_inner_left d u v).symm

/-- The selected stock band supplies the range premise for the sharp
original wait comparison, uniformly in every position and signed date. -/
theorem labStockBand_energyCutoff {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j : ℕ} {ε : ℝ} (U : StockBand A j ε) :
    ∃ D : ℝ, 0 ≤ D ∧ range U.d ⊆ range (x.F.energy.P (Iic D)) ∧
      ∀ (X : Forty) (a : ℝ) (v : x.H.E), x.F.energy.P (Iic D) v = v →
        x.F.energy.P (Iic D) (lowWait U X a v) = lowWait U X a v := by
  obtain ⟨D, R, hD, hR, _, _, hCol⟩ := labDialBank_columnEnergyCutoff U.modes
  have hRange := labConjugateRows_energyCutoff_range U.modes U.symmetry hCol
  exact ⟨D + c.hbar * R, add_nonneg hD (mul_nonneg c.quantum.le hR), hRange,
    fun X a _ hv => LabTriangle.PositionPacket.lowWait_energyCutoff_fixed_of_range x U hRange X a hv⟩

end QG.Scalar.Laboratory
