import QG.Scalar.Scattering.Reserves.ReserveScalarVectors

/-! Countably many orthogonal physical four-leg reserve profiles from
disjoint lab-momentum annuli. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

open private reserveScalarWave reserveScalarData reserveScalarColumn reserveScalarColumn_transport
  from QG.Scalar.Scattering.Reserves.ReserveScalarVectors

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem reserveRestMeasure_pos (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    0 < occupationRestMeasure n univ := by
  apply pos_iff_ne_zero.mpr
  rw [Measure.measure_univ_ne_zero]
  intro h
  have hz : occupationLogMassProduct n = 0 := by
    simp [occupationLogMassProduct, h, Measure.prod_zero, Measure.zero_prod]
  have ha : ∀ᵐ z ∂occupationLogMassProduct n, (fun _ : OccupationLogMassSpace n => False) z := by
    rw [hz]
    simp
  have hh := ae_occupationLogMassCoordinates_cartesian c ϑ n ha
  exact (NeZero.ne (volume : Measure (Shell (2+n)))) (by simpa using hh)

private theorem reserveScalarWave_zero {A : Set Space3} (p : Profile c M ϑ j)
    (k : Shell (2+n)) (hk : (total (c.hbar • k)).2 ∉ A) (i : Spins (2+n)) :
    reserveScalarWave (n := n) p A k i = 0 := by
  simp [reserveScalarWave, cartesian, occupationRadialReturn, radialReconstruct,
    reserveScalarData, occupationLogMassCoordinates, reserveScalarColumn_transport, reserveScalarColumn, hk]

private theorem reserveScalar_orthogonal {x : Realized c} {A B : Set Space3}
    {v w : x.H.E} (p : Profile c M ϑ j) (hAB : Disjoint A B)
    (hv : x.F.wave (2+n) v =ᵐ[volume] reserveScalarWave (n := n) p A)
    (hw : x.F.wave (2+n) w =ᵐ[volume] reserveScalarWave (n := n) p B)
    (hw0 : ∀ l, l ≠ 2+n → x.F.wave l w =ᵐ[volume] 0) :
    ⟪v,w⟫_ℂ = 0 := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  rw [Fields.sector_only_pairing S hw0 v, Boson.sectorInner_congr hv hw, sectorInner,
    ← integral_zero (Shell (2+n)) ℂ]
  apply integral_congr_ae
  exact ae_of_all _ fun k => Finset.sum_eq_zero fun i _ => by
    by_cases hk : (total (c.hbar • k)).2 ∈ A
    · rw [reserveScalarWave_zero p k (fun hb => Set.disjoint_left.mp hAB hk hb) i, mul_zero]
    · rw [reserveScalarWave_zero p k hk i, map_zero, zero_mul]

private def reserveAnnulus (R : ℝ) (l : ℕ) : Set Space3 :=
  (fun P : Space3 => ‖P‖) ⁻¹' Ioo (R / (2 : ℝ)^(l+1)) (R / (2 : ℝ)^l)

private theorem reserveAnnulus_open (R : ℝ) (l : ℕ) : IsOpen (reserveAnnulus R l) :=
  isOpen_Ioo.preimage continuous_norm

private theorem reserveAnnulus_disjoint {R : ℝ} (hR : 0 < R) :
    Pairwise fun l m => Disjoint (reserveAnnulus R l) (reserveAnnulus R m) := by
  have hmono : Antitone (fun l : ℕ => R / (2 : ℝ)^l) := by
    intro l m h
    exact div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have hh {l m : ℕ} (hlm : l < m) : Disjoint (reserveAnnulus R l) (reserveAnnulus R m) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.1.not_ge (h₂.2.le.trans (hmono hlm))
  intro l m hlm
  rcases lt_or_gt_of_ne hlm with hlm | hml
  · exact hh hlm
  · exact (hh hml).symm

private theorem reserveAnnulus_measure {R : ℝ} (hR : 0 < R) (l : ℕ) :
    0 < (volume : Measure Space3) (reserveAnnulus R l) ∧
      (volume : Measure Space3) (reserveAnnulus R l) < ⊤ := by
  have hlo : 0 < R / (2 : ℝ)^(l+1) := by positivity
  have hlt : R / (2 : ℝ)^(l+1) < R / (2 : ℝ)^l := by
    apply div_lt_div_of_pos_left hR (by positivity)
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) (by norm_num)
  obtain ⟨P, hP⟩ := exists_norm_eq (E := Space3)
    (show 0 ≤ (R / (2 : ℝ)^(l+1) + R / (2 : ℝ)^l) / 2 by positivity)
  have hmem : P ∈ reserveAnnulus R l := by
    change _ < ‖P‖ ∧ ‖P‖ < _
    rw [hP]
    constructor <;> linarith
  refine ⟨(reserveAnnulus_open R l).measure_pos volume ⟨P,hmem⟩, ?_⟩
  refine (measure_mono (t := Metric.ball 0 (R / (2 : ℝ)^l)) ?_).trans_lt (measure_ball_lt_top (μ := volume) (x := (0 : Space3)) (r := R / (2 : ℝ)^l))
  intro Q hQ
  simpa only [Metric.mem_ball, dist_zero_right] using hQ.2

private theorem reserveAnnulus_eligible (c : Constants) (M : UpperMesh) (j l : ℕ) :
    reserveAnnulus (c.mass * M.edge (j+1)) l ⊆ {P | eligible c M j P} := by
  let R := c.mass * M.edge (j+1)
  have hmass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have he : 0 < M.edge (j+1) := M.low.trans_le
    (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
  intro P hP
  -- Both edge inequalities in this proof concern physical spatial norms.
  have h₁ : R / (2 : ℝ)^(l+1) < ‖P‖ := hP.1
  have h₂ : ‖P‖ < R / (2 : ℝ)^l := hP.2
  refine ⟨norm_pos_iff.mp ((show 0 ≤ R / (2 : ℝ)^(l+1) by unfold R; positivity).trans_lt h₁), ?_⟩
  have hle : R / (2 : ℝ)^l ≤ R :=
    div_le_self (mul_nonneg hmass.le he.le) (one_le_pow₀ (by norm_num))
  exact (div_lt_iff₀ hmass).mpr (h₂.trans_le (hle.trans_eq (mul_comm _ _)))

private theorem reserveScalarWave_smul (p : Profile c M ϑ j)
    {x : Realized c} {v : x.H.E}
    (hv : tensorRange x p (fun _ => unitShapes (2+n)) v) (b : ℂ) :
    tensorRange x p (fun _ => unitShapes (2+n)) (b • v) := by
  obtain ⟨hv0, s, hs, hv⟩ := hv
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  refine ⟨fun l hl => (S.wave_smul l b v).trans ((hv0 l hl).const_smul b |>.trans ?_),
    fun P q i => b * s P q i, fun P q hq => ?_, (S.wave_smul (2+n) b v).trans
      ((hv.const_smul b).trans ?_)⟩
  · simp only [smul_zero]
    rfl
  · funext i
    simp [hs P q hq]
  · refine ae_of_all _ fun k => ?_
    funext i
    simp only [cartesian, Pi.smul_apply, smul_eq_mul, transportedProfile]
    split_ifs
    · rw [show transport (boostTo (total (c.hbar • k))) (restShape (c.hbar • k))
            (fun i => b * s (total (c.hbar • k)).2 (restShape (c.hbar • k)) i) i =
          b * transport (boostTo (total (c.hbar • k))) (restShape (c.hbar • k))
            (s (total (c.hbar • k)).2 (restShape (c.hbar • k))) i by
          unfold transport
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring]
      ring
    · simp

/-- A countably infinite orthonormal family in the actual untruncated
four-leg tensor range, with no auxiliary sector parameter. -/
theorem fourReserve_ample (x : Realized c) (p : Profile c M ϑ j) :
    ∃ v : ℕ → x.H.E, Orthonormal ℂ v ∧
      ∀ l, tensorRange x p (fun _ => unitShapes 4) (v l) := by
  let R := c.mass * M.edge (j+1)
  have hmass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have he : 0 < M.edge (j+1) := M.low.trans_le
    (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
  have hR : 0 < R := mul_pos hmass he
  have hV (l : ℕ) := exists_reserveScalarVector (n := 2) x p
    (reserveAnnulus_open R l).measurableSet (reserveAnnulus_eligible c M j l)
    (reserveAnnulus_measure hR l).2
  choose w hwT hwW hwN using hV
  have hw₀ (l : ℕ) : 0 < ‖w l‖ := by
    have h : 0 < ‖w l‖^2 := by
      rw [hwN l]
      apply ENNReal.toReal_pos
      · exact mul_ne_zero (reserveAnnulus_measure hR l).1.ne' (reserveRestMeasure_pos c ϑ 2).ne'
      · exact (ENNReal.mul_lt_top (reserveAnnulus_measure hR l).2 (measure_lt_top _ _)).ne
    by_contra! hn
    rw [le_antisymm hn (norm_nonneg _), zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (lt_irrefl 0) h
  let v (l : ℕ) := ((‖w l‖⁻¹ : ℝ) : ℂ) • w l
  refine ⟨v, ?_, fun l => reserveScalarWave_smul p (hwT l) _⟩
  refine orthonormal_iff_ite.2 fun l k => ?_
  by_cases hk : l = k
  · subst k
    have hv : ‖v l‖ = 1 := by
      simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hw₀ l).ne']
    simp only [ite_true, inner_self_eq_norm_sq_to_K, hv, one_pow, RCLike.ofReal_one]
  · simp only [v, hk, ite_false, inner_smul_left, inner_smul_right,
      reserveScalar_orthogonal p (reserveAnnulus_disjoint hR hk) (hwW l) (hwW k) (hwT k).1,
      mul_zero]

end QG.Scalar.Scattering
