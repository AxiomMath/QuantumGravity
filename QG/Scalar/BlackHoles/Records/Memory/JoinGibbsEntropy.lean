import QG.Scalar.BlackHoles.Records.Memory.JoinHeatRank

/-! Gibbs bound on the measured join marginal with prices on all rows. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Scalar.Binding (occupationPrice bosonicPartition)

/-- The entropy of a finite distribution is bounded by the Gibbs energy
and the partition function over its full alphabet. -/
theorem entropyWeight_sum_le_gibbs {I : Type} [Fintype I] (p cost : I → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) (β : ℝ) :
    (∑ j, entropyWeight (p j)) ≤
      β * (∑ j, p j * cost j) + Real.log (∑ j, Real.exp (-(β * cost j))) := by
  let Z := ∑ j, Real.exp (-(β * cost j))
  have hZ : 0 < Z := by
    rcases isEmpty_or_nonempty I with hI | hI
    · let := hI
      simp at hsum
    · let := hI
      exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let q (j : I) := Real.exp (-(β * cost j)) / Z
  have hq (j : I) : 0 < q j := div_pos (Real.exp_pos _) hZ
  have hqsum : ∑ j, q j = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hlog (j : I) : Real.log (q j) = -(β * cost j) - Real.log Z := by
    dsimp only [q]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => show
      p j + entropyWeight (p j) ≤ q j + p j * (β * cost j) + p j * Real.log Z by
    simpa only [hlog, mul_sub, mul_neg, sub_sub_eq_add_sub, sub_neg_eq_add, add_right_comm] using
      add_entropyWeight_le (hp j) (hq j)
  have hsumCost : (∑ j, p j * (β * cost j)) = β * ∑ j, p j * cost j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Finset.sum_add_distrib, hsum, hqsum, hsumCost, ← Finset.sum_mul, one_mul] at h
  change _ ≤ _ + Real.log Z
  linarith only [h]

private theorem joinOccupationBox_partition_le {ι : Type} [Fintype ι] (cap : ι → ℕ)
    {price : ι → ℝ} (hp : ∀ j, 1 ≤ price j) {β : ℝ} (hβ : 1 ≤ β) :
    (∑ k : ∀ j, Fin (cap j + 1),
      Real.exp (-(β * occupationPrice price (fun j => (k j).val)))) ≤ bosonicPartition price β := by
  let z (j : ι) := Real.exp (-(β * price j))
  have hz (j : ι) : z j < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (zero_lt_one.trans_le hβ) (zero_lt_one.trans_le (hp j))))
  calc
    _ = ∑ k : ∀ j, Fin (cap j + 1), ∏ j, z j ^ (k j).val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [occupationPrice, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show z j = Real.exp (-(β * price j)) from rfl, ← Real.exp_nat_mul]
      congr 1
      ring
    _ = ∏ j, ∑ l : Fin (cap j + 1), z j ^ l.val :=
      (Fintype.prod_sum (fun j (l : Fin (cap j + 1)) => z j ^ l.val)).symm
    _ ≤ bosonicPartition price β := by
      unfold bosonicPartition
      refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => ?_) ?_
      · exact pow_nonneg (Real.exp_nonneg _) _
      · intro j _
        rw [Fin.sum_univ_eq_sum_range]
        have hs := hasSum_geometric_of_lt_one (Real.exp_nonneg (-(β * price j))) (hz j)
        exact (hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)).trans_eq
          hs.tsum_eq

/-- Every charged row receives either its heat occupation price or its own
flag price. The unpriced auxiliary index may include the displaced prompt
and finitely many retained phase configurations. -/
def joinGibbsPrice {I ι κ φ : Type} [Fintype ι] {cap : ι → ℕ}
    (place : I ↪ (((∀ j, Fin (cap j + 1)) × κ) ⊕ φ)) (price : ι → ℝ) (flag : φ → ℝ)
    (j : I) : ℝ :=
  Sum.elim (fun k => occupationPrice price (fun a => (k.1 a).val)) flag (place j)

/-- The mounted price table allows repeated heat occupation rows indexed by
prompt and phase data. The flag partition includes every exceptional row. -/
theorem joinGibbs_partition_log_le {I ι κ φ : Type}
    [Fintype I] [Nonempty I] [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype φ]
    {cap : ι → ℕ} (place : I ↪ (((∀ j, Fin (cap j + 1)) × κ) ⊕ φ))
    {price : ι → ℝ} (hp : ∀ j, 1 ≤ price j) (flag : φ → ℝ) {β : ℝ} (hβ : 1 ≤ β) :
    Real.log (∑ j, Real.exp (-(β * joinGibbsPrice place price flag j))) ≤
      2 * Real.exp (1 - β) * (∑ j, Real.exp (-price j)) +
        Real.log (Fintype.card κ) + Real.log (1 + ∑ j, Real.exp (-(β * flag j))) := by
  let w (a : ((∀ j, Fin (cap j + 1)) × κ) ⊕ φ) :=
    Real.exp (-(β * Sum.elim (fun k => occupationPrice price (fun j => (k.1 j).val)) flag a))
  let z := ∑ j, Real.exp (-(β * flag j))
  let Z := bosonicPartition price β
  have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have hκ : 1 ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hzden (j : ι) : 0 < 1 - Real.exp (-(β * price j)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos
      (mul_pos (zero_lt_one.trans_le hβ) (zero_lt_one.trans_le (hp j)))))
  have hZ : 1 ≤ Z := by
    refine Finset.one_le_prod₀ fun j _ => ?_
    rw [le_inv_comm₀ one_pos (hzden j), inv_one]
    linarith only [Real.exp_nonneg (-(β * price j))]
  have hsum : (∑ j, w (place j)) ≤ (Fintype.card κ : ℝ) * Z + z := by
    calc
      _ = ∑ a ∈ Finset.univ.map place, w a := (Finset.sum_map ..).symm
      _ ≤ ∑ a, w a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Real.exp_nonneg _)
      _ = (Fintype.card κ : ℝ) * (∑ k : ∀ j, Fin (cap j + 1),
          Real.exp (-(β * occupationPrice price (fun j => (k j).val)))) + z := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, w, Sum.elim_inl, Sum.elim_inr, z,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (joinOccupationBox_partition_le cap hp hβ)
        (zero_le_one.trans hκ)) le_rfl
  have hplus : (Fintype.card κ : ℝ) * Z + z ≤ ((Fintype.card κ : ℝ) * Z) * (1 + z) := by
    have h := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hκ hZ) hz
    linarith only [h]
  change Real.log (∑ j, w (place j)) ≤ _ + Real.log (1 + z)
  have hpZ : 0 < Z := zero_lt_one.trans_le hZ
  calc
    _ ≤ Real.log (((Fintype.card κ : ℝ) * Z) * (1 + z)) :=
      Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
        (hsum.trans hplus)
    _ = Real.log Z + Real.log (Fintype.card κ) + Real.log (1 + z) := by
      rw [Real.log_mul (mul_pos (zero_lt_one.trans_le hκ) hpZ).ne' (by positivity),
        Real.log_mul (zero_lt_one.trans_le hκ).ne' hpZ.ne', add_comm (Real.log (Fintype.card κ : ℝ))]
    _ ≤ _ := by
      have he : Real.log Z = ∑ j, -Real.log (1 - Real.exp (-(β * price j))) := by
        dsimp only [Z, bosonicPartition]
        rw [Real.log_prod (fun j _ => (inv_pos.mpr (hzden j)).ne')]
        simp only [Real.log_inv]
      rw [he]
      gcongr
      exact join_heat_partition_le price hp hβ

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- A diagonal price on the full charged join carrier, mounted by the
actual cut coordinates. The basis can include the transported prompt and
the separate failure rows. -/
def joinGibbsMountedPrice (V : Run Q r)
    (basis : OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
      (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E)
    (cost : ↥(centralFinalCutLabels V (joinOnlyPart Q)) → ℝ) :
    Op (V.read.d.H (joinOnlyPart Q)) :=
  let I := occupiedIso V.occupiedRead.coords (centralFinalCutLabels V (joinOnlyPart Q))
  oneKraus I.toContinuousLinearMap.adjoint
    (∑ j, (cost j : ℂ) • outer (basis j) (basis j))

/-- Direct Gibbs bound for the literal join marginal. The weighted mean
is the read of the mounted price on the physical tape. Every charged row
enters both the mean and the partition. -/
theorem joinOnly_entropy_le_gibbs (V : Run Q r)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    (basis : OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
      (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E)
    (cost : ↥(centralFinalCutLabels V (joinOnlyPart Q)) → ℝ) (β : ℝ) :
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧
      t ≤ β * (ν.read (V.read.d.read (joinOnlyPart Q) (joinGibbsMountedPrice V basis cost))).re +
        Real.log (∑ j, Real.exp (-(β * cost j))) := by
  let S := joinOnlyPart Q
  let L := centralFinalCutLabels V S
  let I := occupiedIso V.occupiedRead.coords L
  let T : Op (Register ↥L) := ∑ j, (cost j : ℂ) • outer (basis j) (basis j)
  let D := joinGibbsMountedPrice V basis cost
  obtain ⟨σ, hσ⟩ := channelState (V.read.d.split S).left ν
  have hσ' : Reduced (V.read.d.read S) ν σ := fun T => (hσ T).symm
  obtain ⟨τ, hτ⟩ := occupied_compress V.occupiedRead.coords L (centralFinalCutLabels_actual V S hν) hσ'
  have hpull : isometry I D = T := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [D, joinGibbsMountedPrice, I, L, S, isometry, oneKraus,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    rw [adjointIso (H := Register ↥L) (K := V.read.d.H S) I,
      adjointIso (H := Register ↥L) (K := V.read.d.H S) I]
  have hmean : (τ.read T).re = ∑ j, basisProb τ basis j * cost j := by
    change (readFunctional τ (∑ j, (cost j : ℂ) • outer (basis j) (basis j))).re = _
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
    rfl
  refine ⟨entropy τ, ⟨σ, hσ', (EntropyRead_isometry I hτ _).mpr (finiteEntropy τ)⟩, ?_⟩
  have hg := (entropy_le_measurement (finiteEntropy τ) basis).trans
    (entropyWeight_sum_le_gibbs (basisProb τ basis) cost
      (basisProb_nonneg τ basis) (basisProb_sum τ basis) β)
  rwa [← hmean, ← hpull, ← hτ D, hσ' D] at hg

/-- For a fixed heat-trace density bound, choose an inverse temperature
and a positive scaled mean budget before the radius and physical run.
The normalized entropy bound holds whenever the full mounted weighted
mean and the prompt, phase and flag partition charges fit those budgets. -/
theorem joinOnly_gibbs_select_budget {K η : ℝ} (hη : 0 < η) :
    ∃ β ≥ (1 : ℝ), ∃ m > (0 : ℝ),
      ∀ {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
        {r : Q.Settings} (V : Run Q r) {ρ : State Letters} {ν : State Q.tape.H},
        Reduced V.read.record.pull ρ ν →
        ∀ {ι κ φ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype φ]
          {cap : ι → ℕ}
          (place : ↥(centralFinalCutLabels V (joinOnlyPart Q)) ↪
            (((∀ j, Fin (cap j + 1)) × κ) ⊕ φ))
          (basis : OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
            (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E)
          {price : ι → ℝ} (flag : φ → ℝ),
          (∀ j, 1 ≤ price j) →
          (∑ j, Real.exp (-price j)) ≤ K * R ^ 2 →
          Real.log (Fintype.card κ) + Real.log (1 + ∑ j, Real.exp (-(β * flag j))) ≤
            η / 3 * R ^ 2 →
          (ν.read (V.read.d.read (joinOnlyPart Q)
            (joinGibbsMountedPrice V basis (joinGibbsPrice place price flag)))).re ≤ m * R ^ 2 →
          ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧ t / R ^ 2 ≤ η := by
  have hexp : Tendsto (fun β : ℝ => 2 * Real.exp (1 - β) * K) atTop (𝓝 0) := by
    have ht : Tendsto (fun β : ℝ => Real.exp (-β)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hf := (ht.const_mul (2 * Real.exp 1)).mul_const K
    simp only [mul_zero, zero_mul] at hf
    refine hf.congr' (Eventually.of_forall fun β => ?_)
    change 2 * Real.exp 1 * Real.exp (-β) * K = 2 * Real.exp (1 - β) * K
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  obtain ⟨β, hβ, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hexp.eventually_lt_const (show 0 < η / 3 by positivity))).exists
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  let m := η / (3 * β)
  refine ⟨β, hβ, m, by positivity, ?_⟩
  intro R h ε C δ Q r V ρ ν hν ι κ φ _ _ _ _ cap place basis price flag hp htrace hpad hmean
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let S := joinOnlyPart Q
  let L := centralFinalCutLabels V S
  let a := cut S (zeroTapeString Q.tape)
  have ha : a ∈ L := by
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp [a, cutNumber, Canonical.BodyLaunch.cut, zeroTapeString]
  let : Nonempty ↥L := ⟨⟨a, ha⟩⟩
  obtain ⟨t, ht, hbound⟩ := joinOnly_entropy_le_gibbs V hν basis
    (joinGibbsPrice place price flag) β
  have hpart := joinGibbs_partition_log_le place hp flag hβ
  have hheat : (2 * Real.exp (1 - β)) * (∑ j, Real.exp (-price j)) ≤ η / 3 * R ^ 2 := by
    calc
      _ ≤ (2 * Real.exp (1 - β)) * (K * R ^ 2) :=
        mul_le_mul_of_nonneg_left htrace (by positivity)
      _ = _ * R ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg R)
  have henergy : β * (ν.read (V.read.d.read S
      (joinGibbsMountedPrice V basis (joinGibbsPrice place price flag)))).re ≤ η / 3 * R ^ 2 := by
    calc
      _ ≤ β * (m * R ^ 2) := mul_le_mul_of_nonneg_left hmean hβ₀.le
      _ = _ := by dsimp only [m]; field_simp
  refine ⟨t, ht, (div_le_iff₀ (sq_pos_of_pos hR)).mpr ?_⟩
  linarith only [hbound, hpart, hheat, henergy, hpad]

end QG.Scalar.Records
