import QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardReturns

/-! The labels and bounded-annulus tests at the raw guard row. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson QG.Scalar.Fields
open private secondPhysical_annularTests from QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondAnnulus

private theorem sharpGuard_softAnnulus_with_firstSupport
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) :
    ∃ e > (0:ℝ), ∀ (w : Field x) (z : Label),
      commutingShift z = 0 → Annular (amplitude c.hbar z) →
      0 < normAmp (amplitude c.hbar z) →
      (∀ k, e ≤ ‖k‖ → amplitude c.hbar z k = 0) →
      (Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z))) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {b : ℝ}, b ≠ 0 →
      ∀ {I : Set ℝ}, IsCompact I → I.Nonempty → I ⊆ Ioi 0 →
      ∃ a₀ > (0:ℝ),
        let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
        (∀ k ∈ V, frequency c k ∈ Icc (c.length*a₀) 1) ∧
        ∃ hV : MeasurableSet V, ∃ M : ℕ, ∃ μ > (0:ℝ),
          (∀ k ∉ V, amplitude c.hbar z (L • k) = 0) ∧
          SharpReturnAnnularTests S w z L b I V hV M μ := by
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let η := 1/c.length
  have hη : 0 < η := by positivity
  obtain ⟨e,he,heη,hcomm⟩ := sharpReturn_shearKick_soft_annulus_commutes A S B hη
  refine ⟨e,he,?_⟩
  intro w z hz hAnn hgN hSoft hflight L hL₁ b hb I hI hne hpos
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let g := amplitude c.hbar z
  let f (t : ℝ) := (L*b) • dilate L (-freeFlight t g)
  have hf (t : ℝ) : Amplitude (f t) :=
    line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hAnn.1))) _
  obtain ⟨r,R,hr,_,hzero⟩ := hAnn.2.2
  obtain ⟨ε,hε,hcomm⟩ := hcomm (div_pos hr hL)
  let a₀ := min (min ε (r/L)) η
  let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ η}
  have hV : MeasurableSet V := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hSym (k : Space3) : -k ∈ V ↔ k ∈ V := by simp [V]
  have hContains (k : Space3) (hk : ε ≤ ‖k‖ ∧ ‖k‖ ≤ η) : k ∈ V :=
    ⟨((min_le_left _ _).trans (min_le_left _ _)).trans hk.1,hk.2⟩
  have hscale (k : Space3) : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  have hlarge (k : Space3) (hk : e ≤ ‖k‖) : g (L • k) = 0 := by
    apply hSoft
    rw [hscale]
    exact hk.trans (le_mul_of_one_le_left (norm_nonneg _) hL₁)
  have hlow (k : Space3) (hk : ‖k‖ < r/L) : g (L • k) = 0 := by
    apply hzero
    intro hh
    exact hk.not_ge ((div_le_iff₀ hL).mpr (by simpa only [hscale,mul_comm] using hh.1))
  have hgV (k : Space3) (hk : k ∉ V) : g (L • k) = 0 := by
    by_cases h : a₀ ≤ ‖k‖
    · exact hlarge k (heη.trans (lt_of_not_ge fun hh => hk ⟨h,hh⟩).le)
    · exact hlow k ((lt_of_not_ge h).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hfV (t : ℝ) : ∀ᵐ k ∂volume, k ∉ V → f t k = 0 := by
    apply ae_of_all
    intro k hk
    funext i
    simp [f,dilate,freeFlight,congrFun (hgV k hk) i]
  have hfBand (t : ℝ) : ∀ᵐ k ∂volume,
      k ∉ {k : Space3 | r/L ≤ ‖k‖ ∧ ‖k‖ < e} → f t k = 0 := by
    apply ae_of_all
    intro k hk
    have hgk : g (L • k) = 0 := by
      by_cases h : r/L ≤ ‖k‖
      · exact hlarge k (le_of_not_gt fun hh => hk ⟨h,hh⟩)
      · exact hlow k (lt_of_not_ge h)
    funext i
    simp [f,dilate,freeFlight,congrFun hgk i]
  have hLocal (t : ℝ) (q : Amp) (hq : Amplitude q) (hqV : ∀ᵐ k ∂volume, k ∈ V → q k = 0)
      (u : x.H.E) : A.W S B (f t) (S.displacement q u) = S.displacement q (A.W S B (f t) u) :=
    hcomm hSym hContains (hf t) hq (hfBand t) (hfV t) hqV u
  have hFreq (k : Space3) (hk : k ∈ V) : frequency c k ∈ Icc (c.length*a₀) 1 := by
    change c.length*a₀ ≤ c.length*‖k‖ ∧ c.length*‖k‖ ≤ 1
    exact ⟨mul_le_mul_of_nonneg_left hk.1 hc.le,by
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp hk.2⟩
  obtain ⟨M,μ,hμ,hTests⟩ :=
    secondPhysical_annularTests A S B hx w z hz hAnn hgN hflight hL hb hI hne hpos hV hSym
      (ae_of_all _ hgV) hLocal
  exact ⟨a₀,lt_min (lt_min hε (div_pos hr hL)) hη,hFreq,hV,M,μ,hμ,hgV,hTests⟩


variable {c : Constants} {x : Realized c}

/-- The companion parts of the unshifted row remain in unchanged multiplier
support after either localized kick and every fixed finite count truncation. -/
def SharpGuardCompanionReads (S : Sectors x.H) (w : Field x) (z : Label)
    (U : Unitary x.H x.H) (v : ℕ → x.H.E) : Prop :=
  ∀ (large : Bool) (n : ℕ) {l u : ℝ}, 0 < l → l < u → ∀ a₀ > (0:ℝ),
    let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
    ∀ (hV : MeasurableSet V) (K : ℕ),
      let L := sharpScale n
      let b := sharpStrength large n
      let g := (L*b) • dilate L (amplitude c.hbar z)
      let P := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
      (∀ᶠ i : ℕ in atTop, let y := P (S.displacement g (v i))
        x.energyMap (x.J y) = U y) ∧
      (∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc l u,
        let y := P (x.J.symm (sharpReturnSecond w z L b t (x.J (v i))))
        x.energyMap (x.J y) = U y)

/-- A single soft nonzero tensor label works for both strengths, before
choosing the physical dilation and compact positive duration interval. -/
theorem sharpGuard_annularTests_of_soft_companionReads
    (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis) (w : Field x)
    (U : Unitary x.H x.H) (v : ℕ → x.H.E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : Label, ∃ _hAnn : Annular (amplitude c.hbar z),
      commutingShift z = 0 ∧ TensorOnly (amplitude c.hbar z) ∧
      0 < normAmp (amplitude c.hbar z) ∧
      (∀ k, ρ ≤ ‖k‖ → amplitude c.hbar z k = 0) ∧
      (SharpGuardCompanionReads S w z U v → SharpGuardAnnularTests S w z U v) := by
  obtain ⟨e, he, hTests⟩ := sharpGuard_softAnnulus_with_firstSupport shear S basis hx
  obtain ⟨label, hZero, hAnn, hNonzero, hTensor, hSoft⟩ :=
    sharpReturn_exists_softTensorLabel c (lt_min he hρ)
  let z : Label := ((label, 0), 0)
  refine ⟨z, hAnn, hZero, hTensor, hNonzero,
    fun k hk => hSoft k ((min_le_right _ _).trans hk), ?_⟩
  intro reads large n l u hl hlu
  have hScale : 1 ≤ sharpScale n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hStrength : sharpStrength large n ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hScale) _).ne'
  have hI : Icc l u ⊆ Ioi (0:ℝ) := fun _ ht => hl.trans_le ht.1
  obtain ⟨a₀, ha₀, hBand, hV, K, μ, hμ, hgV, hTest⟩ := hTests w z hZero hAnn hNonzero
    (fun k hk => hSoft k ((min_le_left _ _).trans hk)) (annular_freeFlight_continuous hAnn) hScale hStrength isCompact_Icc
      ⟨l, le_rfl, hlu.le⟩ hI
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
  refine ⟨c.length*a₀, mul_pos hLength ha₀, V, hV, K, μ, hμ, hBand, ?_, hTest,
    fun M => (reads large n hl hlu a₀ ha₀ hV M).1, (reads large n hl hlu a₀ ha₀ hV K).2⟩
  exact ae_of_all _ fun k hk => by
    funext i
    simp [dilate, congrFun (hgV k hk) i]

/-- A single annular tensor label for both strengths and every scale. -/
theorem sharpGuard_annularTests_of_companionReads
    (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis) (w : Field x)
    (U : Unitary x.H x.H) (v : ℕ → x.H.E) :
    ∃ z : Label, ∃ _hAnn : Annular (amplitude c.hbar z),
      commutingShift z = 0 ∧ TensorOnly (amplitude c.hbar z) ∧
      (SharpGuardCompanionReads S w z U v → SharpGuardAnnularTests S w z U v) := by
  obtain ⟨z, hAnn, hZero, hTensor, _, _, hTests⟩ :=
    sharpGuard_annularTests_of_soft_companionReads S shear basis hx w U v (ρ := 1) one_pos
  exact ⟨z, hAnn, hZero, hTensor, hTests⟩

end QG.Scalar.Dynamics.Radiation
