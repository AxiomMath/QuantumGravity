import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial
import QG.Boson.Scale

/-! Extension of graph endomorphisms from the annular exponential core. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

variable {H : Hilbert}

/-- The free-energy graph core includes every finite linear combination
of the bounded annular exponential vectors. -/
theorem movingCore_annular_le (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    S.annularSpan h ≤ movingEnergyCore (S.fock h).energy :=
  fun _ hv => (Submodule.mem_iInf _).mpr fun m =>
    (S.energy_power_core hh (Nat.cast_nonneg m)).1 hv

/-- A bound at one input order extends an identity checked on the
bounded annular exponential vectors to the complete smooth domain. -/
theorem movingCore_eq_on_annular (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {T U : Module.End ℂ (movingEnergyCore (S.fock h).energy)}
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hB : movingCoreBound (T-U) 0 n C)
    (hEq : ∀ (w : movingEnergyCore (S.fock h).energy) (z : Label),
      BoundedLabel h z → w.1 = S.expVec (amplitude h z) → T w = U w) :
    T = U := by
  let E := (S.fock h).energy
  let V := movingEnergyCore E
  let D := T-U
  let A := (E.power n).domain
  have hAnn : S.annularSpan h ≤ D.ker.map V.subtype := by
    apply Submodule.span_le.mpr
    rintro v ⟨z,hz,rfl⟩
    have hz' : S.expVec (amplitude h z) ∈ S.annularSpan h :=
      Submodule.subset_span ⟨z,hz,rfl⟩
    let w : V := ⟨_,movingCore_annular_le S hh hz'⟩
    exact ⟨w, LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hEq w z hz rfl)),rfl⟩
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  change D v = 0
  apply Subtype.ext
  change (D v).1 = 0
  apply norm_eq_zero.mp
  by_contra hv
  let ε := ‖(D v).1‖ / (C+1)
  have hε : 0 < ε := div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)) (by linarith)
  let va : A := ⟨v.1,(movingCorePower_graph E n v).choose⟩
  obtain ⟨a,ha,hE⟩ := (S.energy_power_core hh (Nat.cast_nonneg n)).2 va ε hε
  obtain ⟨w,hw,hwa⟩ := Submodule.mem_map.mp (hAnn ha)
  have hwa' : w.1 = (a : H.E) := hwa
  have hw' : D w = 0 := LinearMap.mem_ker.mp hw
  have hd := hB (v-w)
  have hz (q : V) : movingCorePower E 0 q = q.1 := by
    have h := movingCorePower_graph E 0 q
    rw [Nat.cast_zero] at h
    exact ((powerZero E _ _).mp h).symm
  have haEq : (E.power n) a = movingCorePower E n w :=
    graphUnique ⟨a.property,rfl⟩ (hwa' ▸ movingCorePower_graph E n w)
  have hvEq : (E.power n) va = movingCorePower E n v := rfl
  rw [hz, map_sub, hw', sub_zero, map_sub] at hd
  rw [hvEq, haEq] at hE
  have hdist : ‖movingCorePower E n v - movingCorePower E n w‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hE)
  have hle : ‖(D v).1‖ ≤ C * ε := hd.trans (mul_le_mul_of_nonneg_left hdist.le hC)
  have hStrict : C * ε < ‖(D v).1‖ := by
    dsimp [ε]
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < C+1)]
    nlinarith [lt_of_le_of_ne (norm_nonneg (D v).1) (Ne.symm hv)]
  exact (not_lt_of_ge hle) hStrict

theorem movingCoreBound_sum {E : Spectrum H} {α : Type*} (s : Finset α)
    (T : α → Module.End ℂ (movingEnergyCore E)) (C : α → ℝ) {m n : ℕ}
    (hT : ∀ i ∈ s, movingCoreBound (T i) m n (C i)) :
    movingCoreBound (∑ i ∈ s, T i) m n (∑ i ∈ s, C i) := by
  intro v
  simp only [LinearMap.sum_apply, map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hT i hi v)

/-- An ordinary displacement with all weighted Stone labels acts on
the same smooth physical energy domain, with no graph loss. -/
theorem movingCore_of_displacement (S : Sectors H) {h : ℝ} (hh : 0 < h) {u : Amp}
    (hu : Amplitude u)
    (hu₁ : Amplitude (weightAmp (labelWeight 1) u))
    (hω : Amplitude (weightAmp (fun k => h * ‖k‖) u))
    (hω₁ : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) u)))
    (hWeighted : ∀ j : ℕ, Amplitude (weightAmp (labelWeight (j+1))
      (Complex.I • weightAmp (fun k => h * ‖k‖) u))) :
    let E := (S.fock h).energy
    ∃ D : Module.End ℂ (movingEnergyCore E),
      (∀ w, (D w).1 = S.displacement u w.1) ∧
      ∀ m, ∃ C ≥ (0 : ℝ), movingCoreBound D m m C := by
  let E := (S.fock h).energy
  let f := Complex.I • weightAmp (fun k => h * ‖k‖) u
  let B (m : ℕ) := ∑ j ∈ Finset.range m, normAmp (weightAmp (labelWeight (j+1)) f)
  have hB (m : ℕ) : 0 ≤ B m := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hGraph (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ w : movingEnergyCore E,
      E.graphBound m (S.displacement u w.1) (C * ‖movingCorePower E m w‖) := by
    obtain ⟨C,hC,hProof⟩ := moving_displacement_power_polynomial S hh m
    refine ⟨(3 + C * B m + |(pairAmp u (weightAmp (fun k => h * ‖k‖) u)).re|)^m,
      by positivity [hB m], fun w => ?_⟩
    exact hProof hu hu₁ hω hω₁ (B m) (hB m)
      (fun j hj => ⟨hWeighted j, Finset.single_le_sum (f := fun k => normAmp (weightAmp (labelWeight (k+1)) f))
        (fun _ _ => Real.sqrt_nonneg _)
        (Finset.mem_range.mpr hj)⟩) (movingCorePower_graph E m w)
  choose C hC hGraph using hGraph
  let D := movingCoreRestrict (E := E) (S.displacement u).toContinuousLinearEquiv.toContinuousLinearMap
    (fun m w => ⟨(hGraph m w).choose, (hGraph m w).choose_spec.1⟩)
  refine ⟨D,fun _ => rfl,fun m => ⟨C m,hC m,?_⟩⟩
  intro w
  obtain ⟨z,hz,hN⟩ := hGraph m w
  rw [graphUnique (movingCorePower_graph E m (D w)) hz]
  exact hN

end QG.Scalar.Fields
