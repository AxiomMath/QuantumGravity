import QG.Scalar.Measurements.Stations.Pulses.StationOccupationCount
import QG.Scalar.Measurements.Stations.Writing.StationWritingSpace
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverSpace

/-! Count the two physical banks using a Gibbs parameter fixed before
the common design constant. The occupation cut itself grows with C. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open private stationWriterGroups_disjoint stationReaderGroups_disjoint
  from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

set_option autoImplicit false

variable {N : ℕ} {C R : ℝ} {k : Scale N}

/-- Half the cubic budget pays both the occupation and all flag indices.
The parameter a bounds the number of ports divided by N³. -/
private theorem occupation_budget {a : ℝ} (ha : 0 < a) :
    ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∀ (N : ℕ) (p g n : ℕ),
      g ≤ p → (p:ℝ) ≤ a * N^3 → (n:ℝ) ≤ 3*C*p →
      ∃ β > (0:ℝ), (g:ℝ) + (β*n + p*(-Real.log (1-Real.exp (-β)))) / Real.log 2 ≤
        C*(N:ℝ)^3/2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let β := Real.log 2 / (12*a)
  have hβ : 0 < β := by unfold β; positivity
  let z := -Real.log (1-Real.exp (-β))
  have hz : 0 ≤ z := neg_nonneg.mpr (Real.log_nonpos
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (sub_le_self _ (Real.exp_pos _).le))
  refine ⟨max 1 (4*a*(1+z/Real.log 2)), le_max_left _ _, ?_⟩
  intro C hC N p g n hg hp hn
  obtain ⟨hC₁,hC₂⟩ := max_le_iff.mp hC
  have hc : 0 < C := zero_lt_one.trans_le hC₁
  refine ⟨β,hβ,?_⟩
  have hg' : (g:ℝ) ≤ a*N^3 := (Nat.cast_le.mpr hg).trans hp
  calc
    _ ≤ a*N^3 + (β*(3*C*(a*N^3)) + a*N^3*z) / Real.log 2 := by
      exact add_le_add hg' (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_left hp (by positivity))) hβ.le)
        (mul_le_mul_of_nonneg_right hp hz)) hl.le)
    _ = (a*(1+z/Real.log 2) + C/4)*(N:ℝ)^3 := by
      unfold β
      field_simp
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hC₂ (by positivity : 0 ≤ (N:ℝ)^3)]

private theorem writer_cap_sum (k : Scale N) (hC : (k.level:ℝ) ≤ C) :
    ((∑ j, stationWriterCaps k C j : ℕ) : ℝ) ≤ 3*C*Fintype.card k.Ports := by
  have hc : 0 ≤ C := (Nat.cast_nonneg k.level).trans hC
  have hs : (0:ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hm : Fintype.card k.Ports = k.m := by
    simp [Scale.Ports, Scale.Places, Scale.m]
    ring
  have hu : Finset.univ.biUnion (stationWriterGroups k) = Finset.univ := by
    ext i
    simpa using stationWriterGroups_cover k i
  have hcards : (∑ j, (stationWriterGroups k j).card) = Fintype.card k.Ports := by
    rw [← Finset.card_biUnion (fun i _ j _ h => stationWriterGroups_disjoint k h),
      hu, Finset.card_univ]
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ j, (C*k.m/k.s + 2*C*(stationWriterGroups k j).card) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [stationWriterCaps, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
      refine max_le ((Nat.floor_le (by positivity)).trans (le_add_of_nonneg_right
        (by positivity))) ?_
      apply le_add_of_nonneg_of_le (by positivity)
      gcongr
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, hcards, hm]
      field_simp
      ring

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {b : ℝ}
  {χ : Test} {H : Harmonics} {P : Prior e χ b H}

private theorem reader_cap_sum (A : Slots P k) (hc : 0 ≤ C) :
    ((∑ _ : StationRows.Group k A.layout.rows, ⌊C*k.cols⌋₊ : ℕ) : ℝ) ≤
      3*C*Fintype.card A.layout.Ports := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul]
  calc
    _ ≤ (Fintype.card (StationRows.Group k A.layout.rows):ℝ) * (C*k.cols) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
    _ = C*Fintype.card A.layout.Ports := by
      simp [StationRows.Group, StationRows.Layout.Ports]
      ring
    _ ≤ _ := by linarith [show 0 ≤ C*Fintype.card A.layout.Ports by positivity]

theorem stationData_bits (k : Scale N) :
    log2 (Fintype.card k.Data) = (k.qubits:ℝ) := by
  have h : Fintype.card k.Data = 2^k.qubits := by
    simp only [Scale.Data, Shares.String, Bit, Scale.Places, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_prod, Scale.qubits, ← pow_mul, Nat.mul_comm (k.s/2)]
  rw [h, log2, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem stationBank_budget (hR : 0 < R) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ {N : ℕ} {k : Scale N} (A : Slots P k),
      (k.level:ℝ) ≤ C → (A.layout.rows:ℝ) ≤ R*N → (k.cols:ℝ)*k.s ≤ R*(N:ℝ)^2 →
      log2 (stationWriterCard k C) ≤ C*(N:ℝ)^3/2 ∧
      log2 (Nat.card (StationReceiverLabels A C)) ≤ C*(N:ℝ)^3/2 ∧
      log2 (Fintype.card k.Data) ≤ 5*R^2*(N:ℝ)^3 := by
  obtain ⟨C₀,h₀,hcost⟩ := occupation_budget (a := 5*R^2) (by positivity)
  refine ⟨C₀,h₀,?_⟩
  intro C hC N k A hl hr hc
  have hC₀ : 0 ≤ C := zero_le_one.trans (h₀.trans hC)
  have rows := A.layout.larger.le
  have hW : (Fintype.card k.Ports:ℝ) ≤ 5*R^2*N^3 := by
    simp only [Scale.Ports, Scale.Places, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hu := mul_le_mul ((Nat.cast_le.mpr rows).trans hr) hc (by positivity) (by positivity)
    linarith
  have hD : (Fintype.card A.layout.Ports:ℝ) ≤ 5*R^2*N^3 := by
    simp only [StationRows.Layout.Ports, Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith [mul_le_mul hr hc (by positivity) (by positivity)]
  have hw : Fintype.card (Fin k.s) ≤ Fintype.card k.Ports := by
    simpa only [Scale.Ports, Scale.Places, Fintype.card_prod, Fintype.card_fin] using
      (show k.s ≤ k.rows*k.cols*(k.s*5) from
        (Nat.le_mul_of_pos_right _ (by decide : 0 < 5)).trans
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos k.usable.2.2.1 k.usable.2.2.2)))
  have hd : Fintype.card (StationRows.Group k A.layout.rows) ≤ Fintype.card A.layout.Ports := by
    simp only [StationRows.Group, StationRows.Layout.Ports, Fintype.card_prod, Fintype.card_fin]
    calc
      k.s*(5*A.layout.rows) ≤ k.s*(5*A.layout.rows)*k.cols :=
        Nat.le_mul_of_pos_right _ k.usable.2.2.2
      _ = _ := by ring
  obtain ⟨β,hβ,hb⟩ := hcost C hC N _ _ _ hw hW (writer_cap_sum k hl)
  obtain ⟨γ,hγ,hg⟩ := hcost C hC N _ _ _ hd hD (reader_cap_sum A hC₀)
  refine ⟨(stationOccupation_logCard_le _ _ _ (stationWriterGroups_cover k)
    (stationWriterGroups_disjoint k) hβ).trans hb,
    (stationOccupation_logCard_le _ _ _ (fun i => stationReaderGroups_cover (A := A) i)
      (stationReaderGroups_disjoint A) hγ).trans hg, ?_⟩
  rw [stationData_bits]
  apply le_trans _ hW
  apply Nat.cast_le.mpr
  simp only [Scale.qubits, Scale.Ports, Scale.Places, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_right _ (by decide)))

end QG.Scalar.Measurements.Stations
