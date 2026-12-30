import QG.Scalar.Laboratory.Dials.ClockFourierBank
import QG.Scalar.Laboratory.Dials.InstalledLowGram

/-! The finite Fourier bank at the installed working and spare plane. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {U : Ordinary A} {m r : ℕ}

/-- The Fourier fields of the dial bank with the supplied finite plane.
The reached projection and excitation columns belong to `Timing.DialBank`. -/
structure InstalledDialModes (F : Canonical.Spares.Frame U m) (r : ℕ) where
  f : Canonical.Timing.Preset → Frequency r → Amp
  smooth : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k)
  distinct : ∀ s k u l,
    pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
    pairAmp (f s k) (realMate (f u l)) = 0
  disjoint : ∀ s k i, pairAmp (f s k) (F.q i) = 0 ∧ pairAmp (f s k) (F.p i) = 0 ∧
    pairAmp (realMate (f s k)) (F.q i) = 0 ∧ pairAmp (realMate (f s k)) (F.p i) = 0
  unitSupport : ∀ s k z, z ∈ tsupport (f s k) → c.length * ‖z‖ ≤ lowEdge x / 2

private theorem neg_mem_tsupport_of_mem_realMate {f : Amp} {z : Space3}
    (hz : z ∈ tsupport (realMate f)) : -z ∈ tsupport f := by
  have h : tsupport (realMate f) ⊆ (fun k : Space3 => -k) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).preimage continuous_neg)
    intro k hk
    by_contra hnot
    have hf := image_eq_zero_of_notMem_tsupport (show -k ∉ tsupport f from hnot)
    apply hk
    funext i
    simp [realMate, hf]
  exact h hz

/-- Choose the original ordinary and reflected dial modes inside any
prescribed positive momentum radius, retaining the working and spare
orthogonality and the physical unit-support bound. -/
theorem exists_installedDialModes_of_radius (F : Canonical.Spares.Frame U m) (r : ℕ)
    {R : ℝ} (hR : 0 < R) :
    ∃ M : InstalledDialModes F r,
      (∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R) ∧
      (∀ s k z, z ∈ tsupport (realMate (M.f s k)) → ‖z‖ < R) := by
  let _ : Finite Canonical.Timing.Preset := Fields.preset_finite
  let _ : Fintype Canonical.Timing.Preset := Fintype.ofFinite _
  have hlen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hE : 0 < lowEdge x := zero_lt_one.trans_le (le_max_left _ _)
  let physicalRadius : ℝ := (lowEdge x / 2) / c.length
  let radius := min physicalRadius R
  have hRadius : 0 < radius := lt_min (by dsimp [physicalRadius]; positivity) hR
  let I := Canonical.Timing.Preset × Frequency r
  let J := (ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)
  let g : J → Amp := Sum.elim F.q F.p
  have hg (j : J) : Amplitude (g j) := by
    cases j with
    | inl i => exact (F.pairs.1 i).1
    | inr i => exact (F.pairs.1 i).2
  obtain ⟨f, hf, hpair, horth⟩ := ClockFourier.exists_bank I J hRadius g hg
  refine ⟨⟨fun s k => f (s, k), fun s k => ⟨(hf (s, k)).1,
    Eventually.of_forall (hf (s, k)).2.1⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s k u l
    obtain ⟨hGram, hReflected⟩ := hpair (s, k) (u, l)
    refine ⟨hGram.trans ?_, hReflected⟩
    by_cases h : s = u ∧ k = l
    · simp [h]
    · have hp : (s, k) ≠ (u, l) :=
        fun he => h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      simp [hp, h]
  · intro s k i
    exact ⟨(horth (s, k) (.inl i)).1, (horth (s, k) (.inr i)).1,
      (horth (s, k) (.inl i)).2, (horth (s, k) (.inr i)).2⟩
  · intro s k z hz
    apply le_of_lt
    rw [mul_comm]
    apply (lt_div_iff₀ hlen).mp
    exact ((hf (s, k)).2.2 hz).2.trans_le (min_le_left _ _)
  · intro s k z hz
    exact ((hf (s, k)).2.2 hz).2.trans_le (min_le_right _ _)
  · intro s k z hz
    have hs := ((hf (s, k)).2.2 (neg_mem_tsupport_of_mem_realMate hz)).2
    rw [norm_neg] at hs
    exact hs.trans_le (min_le_right _ _)

/-- Construct the ordinary and reflected dial modes for every finite
frequency cutoff and every supplied working and spare plane. The physical
radial bound is independent of the plane and the number of modes. -/
theorem exists_installedDialModes (F : Canonical.Spares.Frame U m) (r : ℕ) :
    Nonempty (InstalledDialModes F r) := by
  obtain ⟨M, _, _⟩ := exists_installedDialModes_of_radius F r
    (R := max 1 ((lowEdge x / 2) / c.length)) (zero_lt_one.trans_le (le_max_left _ _))
  exact ⟨M⟩

omit [Fintype ι] in
/-- A dial bank using these modes meets the orthogonality and radial
support inputs of the installed low Gram theorem and frame constructor. -/
theorem InstalledDialModes.forInstalledLowGram {F : Canonical.Spares.Frame U m}
    (M : InstalledDialModes F r) (B : Canonical.Timing.DialBank x r) (hB : B.f = M.f) :
    Canonical.Spares.disjointClock F B ∧
      ∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2 := by
  exact ⟨by simpa only [Canonical.Spares.disjointClock, hB] using M.disjoint,
    by simpa only [hB] using M.unitSupport⟩

end QG.Scalar.Laboratory
