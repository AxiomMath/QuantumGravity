import QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorAssembly
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! Strict high-frequency support and finite retained-level embeddings for marker packets. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical BigOperators InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.Driven
open ScalarModel.BH.Driven (bandwidth Level D)
open QG.Scalar.Binding CalibratedRowSeeds CalibratedRowPackets
open QG.Canonical.BindingRanges (scale rowSpan)
open private localCoefficient packet packetTerm ordered packet_memLp packet_perm section_eq_packet
  packet_not_ae_zero from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private housingSectors housingFrequencyBand_measurable from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

/-- The cutoff can be taken at the lower edge of the compact unshifted marker bump. -/
theorem housingMarker_above {a r : ℝ} (ha : 0 < a)
    (hr : r ≤ a ^ (-1 / 2 : ℝ) - (20 * a ^ (3 / 4 : ℝ))⁻¹) {h : ℝ}
    (hm : Body.marker a false h ≠ 0) : r < h := by
  let A := 20 * a ^ (3 / 4 : ℝ)
  have hA : 0 < A := mul_pos (by norm_num) (Real.rpow_pos_of_pos ha _)
  have hb : |A * (h - a ^ (-1 / 2 : ℝ))| < 1 := by
    by_contra hn
    apply hm
    simp only [Body.marker, Bool.false_eq_true, ↓reduceIte, sub_zero, baseBump]
    exact ite_eq_right hn
  have ht := (abs_lt.mp hb).1
  have hh : - A⁻¹ < h - a ^ (-1 / 2 : ℝ) := by
    rw [← one_div, ← neg_div, div_lt_iff₀ hA, mul_comm]
    exact ht
  exact hr.trans_lt (by linarith only [hh])

set_option maxHeartbeats 1000000 in
private theorem packet_above {a r : ℝ} {n : ℕ} {k : Shell n} {ε : ℝ}
    (hm : ∀ h, Body.marker a false h ≠ 0 → r < h)
    (hr : ∀ z : Space3 × Shell n, z ∈ Metric.ball (0, k) ε → ∀ i, r < frequency c (z.2 i))
    {w : Shell (n + 3)} (hw : ∃ j, frequency c (w j) ≤ r) :
    packet c a false k ε w = 0 := by
  obtain ⟨j, hj⟩ := hw
  unfold packet
  suffices hzero : ∀ τ : Equiv.Perm (Fin (n + 3)), packetTerm c a false k ε (w ∘ τ) = 0 by
    simp only [hzero, Finset.sum_const_zero, Complex.ofReal_zero]
  intro τ
  unfold packetTerm
  by_cases h : ordered c (w ∘ τ) ∈ Metric.ball (0, k) ε
  · rw [ite_eq_left h]
    let G := ∏ l : Fin 3, Body.marker a false (frequency c ((w ∘ τ) (Fin.natAdd n l)))
    have hzero : ∀ i : Fin (n + 3), τ i = j → G = 0 := by
      intro i
      refine Fin.addCases (motive := fun z => τ z = j → G = 0) ?_ ?_ i
      · intro l hl
        have hr' := hr (ordered c (w ∘ τ)) h l
        change r < frequency c (w (τ (Fin.castAdd 3 l))) at hr'
        rw [hl] at hr'
        exact (hj.not_gt hr').elim
      · intro l hl
        dsimp only [G]
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        by_contra hn
        exact hj.not_gt (by simpa only [Function.comp_apply, hl] using hm _ hn)
    exact hzero (τ.symm j) (τ.apply_symm_apply j)
  · exact ite_eq_right h

/-- The literal residual-ball packet used for binding has strict high support when the same
cutoff is below both its residual support and its marker bump. -/
theorem exists_housingHighPacket_of_residual_ball (R : ℝ) {n : ℕ} {a : ℝ}
    {U : Set ℝ} {k : Shell n} {ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hm : 3 * bandwidth R ≤ a ^ (-1 / 2 : ℝ) - (20 * a ^ (3 / 4 : ℝ))⁻¹)
    (hr : ∀ z : Space3 × Shell n, z ∈ Metric.ball (0, k) ε → ∀ i,
      3 * bandwidth R < frequency c (z.2 i))
    (hrow : ∀ t ∈ Metric.ball (0, k) ε,
      Body.row p c a false true t.1 t.2 (vacancyScalarSpin n) ∧ Body.price p c a true t.2 ∈ U) :
    ∃ (v : (housingHighFock x R).E), v ≠ 0 ∧
      (∀ j, j ≠ n + 3 → x.F.wave j (v : x.H.E) =ᵐ[volume] 0) ∧
      x.F.wave (n + 3) (v : x.H.E) =ᵐ[volume]
        Body.sectionWave p x a false true U (localCoefficient k ε) := by
  let f := packet c a false k ε
  have hLp := packet_memLp c ha false k hε
  have hv := vacancyScalarSector_valid hLp (packet_perm c a false k ε)
  obtain ⟨v, hvWave, hvOther⟩ := vacancyFock_singleSector x.F hv
  have heq := section_eq_packet (x := x) p c hrow
  have hhigh : v ∈ QG.Scalar.Fields.sharpOffBand (housingSectors x)
      (housingFrequencyBand (c := c) R) := by
    apply QG.Scalar.Fields.sharpOffBand_mem_of_wave _ (housingFrequencyBand_measurable R)
    intro j
    by_cases hj : j = n + 3
    · subst j
      filter_upwards [hvWave] with w hw σ hn i hi
      apply hn
      change x.F.wave (n + 3) v w σ = 0
      rw [hw]
      have hz : packet c a false k ε w = 0 := packet_above (fun h => housingMarker_above ha hm) hr ⟨i, hi⟩
      simp [vacancyScalarSector, hz]
    · filter_upwards [hvOther j hj] with w hw σ hn i _
      exact (hn (congrFun hw σ)).elim
  refine ⟨⟨v, hhigh⟩, ?_, hvOther, hvWave.trans (Filter.EventuallyEq.of_eq heq.symm)⟩
  intro hv0
  have he := (vacancyFock_pairing x.F hvWave hvWave hvOther).trans (vacancyScalarSector_L2 hLp hLp)
  have hvz : v = 0 := congrArg Subtype.val hv0
  rw [hvz, inner_zero_left] at he
  have hz : hLp.toLp f = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp he.symm
  have hz' := hLp.coeFn_toLp
  rw [hz] at hz'
  exact packet_not_ae_zero c ha false k hε (hz'.symm.trans (Lp.coeFn_zero ℂ 2 volume))

variable {d : ScalarModel.BH.Driven.Mesh} {R : ℝ} {s₀ : ℕ}

/-- An orthonormal family of high columns gives one common finite body carrier
with all retained level dimensions and their literal `ket` injections. -/
def housingLevelBodyIso (v : LevelIndex d R s₀ → (housingHighFock x R).E) (hv : Orthonormal ℂ v) :
    Iso (Register (LevelIndex d R s₀)) (housingHighFock x R) :=
  let b := EuclideanSpace.basisFun (LevelIndex d R s₀) ℂ
  let f := b.toBasis.constr ℂ v
  f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    have hf : f ∘ b.toBasis = v := funext (b.toBasis.constr_basis ℂ v)
    rwa [hf])

theorem housingLevelBodyIso_ket (v : LevelIndex d R s₀ → (housingHighFock x R).E)
    (hv : Orthonormal ℂ v) (r : LevelIndex d R s₀) : housingLevelBodyIso v hv (ket r) = v r :=
  (EuclideanSpace.basisFun (LevelIndex d R s₀) ℂ).toBasis.constr_basis ℂ v r

/-- Include the actual retained level in the register of all retained digits. -/
def housingLevelInclusion (s : Fin (s₀ + 1)) :
    Iso (ScalarModel.BH.Driven.Level d R s.val) (Register (LevelIndex d R s₀)) :=
  labelIso ⟨fun j => ⟨s, j⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

theorem housingLevelInclusion_ket (s : Fin (s₀ + 1)) (j : Fin (D d R s.val)) :
    housingLevelInclusion (d := d) (R := R) s (ket j) = ket (⟨s, j⟩ : LevelIndex d R s₀) :=
  labelIso_ket _ _

end QG.Scalar.Records
