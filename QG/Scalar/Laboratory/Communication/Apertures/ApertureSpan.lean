import QG.Scalar.Laboratory.Communication.Apertures.ApertureFrame
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Laboratory.Controls.LabFrameOccupation

/-! A finite aperture built from resolved waves. Orthonormalization is in
the one-particle L² space, and each basis vector is represented by a
pointwise linear combination in its own slot. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ApertureSpan

open ScalarModel ScalarModel.Lab Boson
open ApertureFrame
open private annular_zero annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private pairAmp_zero_of_separated from QG.Scalar.Fields.Operators.MixedShift
open private labelBand_high labelBand_unique from QG.Scalar.Laboratory.Controls.LabFrameOccupation

variable {c : Constants} {j : ℕ} {R : ℝ}

private theorem resolved_add {l : Option (Fin 40)} {f g : Amp}
    (hf : resolvedSlot c j R f l) (hg : resolvedSlot c j R g l) :
    resolvedSlot c j R (f + g) l := by
  refine ⟨annular_add hf.1 hg.1, fun k hk => ?_⟩
  have hs : k ∈ Function.support f ∨ k ∈ Function.support g := by
    by_contra! h
    apply hk
    change f k + g k = 0
    rw [not_ne_iff.mp h.1, not_ne_iff.mp h.2, add_zero]
  refine ⟨hs.elim (fun h => (hf.2 k h).1) (fun h => (hg.2 k h).1), ?_⟩
  cases l with
  | none => exact hs.elim (fun h => (hf.2 k h).2) (fun h => (hg.2 k h).2)
  | some n =>
    refine ⟨hs.elim (fun h => (hf.2 k h).2.1) (fun h => (hg.2 k h).2.1), fun a b => ?_⟩
    have hTT {v : Amp} (hv : resolvedSlot c j R v (some n)) : v k (tt a b) = 0 := by
      by_cases hkv : k ∈ Function.support v
      · exact (hv.2 k hkv).2.2 a b
      · have hv0 : v k = 0 := not_ne_iff.mp hkv
        rw [hv0, Pi.zero_apply]
    change f k (tt a b) + g k (tt a b) = 0
    rw [hTT hf, hTT hg, add_zero]

private theorem resolved_smul {l : Option (Fin 40)} {f : Amp}
    (hf : resolvedSlot c j R f l) (z : ℂ) : resolvedSlot c j R (z • f) l := by
  refine ⟨annular_const_smul z hf.1, fun k hk => ?_⟩
  have hk' : k ∈ Function.support f := by
    intro hz
    apply hk
    change z • f k = 0
    rw [show f k = 0 from hz, smul_zero]
  have h := hf.2 k hk'
  refine ⟨h.1, ?_⟩
  cases l with
  | none => exact h.2
  | some n =>
    refine ⟨h.2.1, fun a b => ?_⟩
    change z * f k (tt a b) = 0
    rw [h.2.2 a b, mul_zero]

private theorem resolved_pair_zero (hj : 2 ≤ j) {l m : Option (Fin 40)} (hlm : l ≠ m)
    {f g : Amp} (hf : resolvedSlot c j R f l) (hg : resolvedSlot c j R g m) :
    pairAmp f g = 0 := by
  apply pairAmp_zero_of_separated
  refine ae_of_all _ fun k => ?_
  by_cases hk : f k = 0
  · exact Or.inl hk
  · right
    by_contra hgk
    have h₁ := (hf.2 k hk).2
    have h₂ := (hg.2 k hgk).2
    cases l with
    | none =>
      cases m with
      | none => exact hlm rfl
      | some n => exact (not_lt_of_ge (labelBand_high hj h₂.1).le) h₁.1
    | some n =>
      cases m with
      | none => exact (not_lt_of_ge (labelBand_high hj h₁.1).le) h₂.1
      | some p => exact hlm (congrArg some (labelBand_unique hj h₁.1 h₂.1))

private theorem resolved_span_representative {ι : Type} {l : Option (Fin 40)}
    (f : ι → Amp) (hf : ∀ i, resolvedSlot c j R (f i) l)
    {u : RealFrameAmbient} (hu : u ∈ Submodule.span ℂ (Set.range (ampLp ∘ f))) :
    ∃ g ∈ Submodule.span ℂ (Set.range f), resolvedSlot c j R g l ∧ ampLp g = u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact ⟨f i, Submodule.subset_span ⟨i, rfl⟩, hf i, rfl⟩
  | zero =>
    exact ⟨0, Submodule.zero_mem _, ⟨annular_zero, fun _ h => (h rfl).elim⟩, ampLp_zero⟩
  | add u v _ _ hu hv =>
    obtain ⟨g, hg, hgSlot, rfl⟩ := hu
    obtain ⟨q, hq, hqSlot, rfl⟩ := hv
    exact ⟨g + q, Submodule.add_mem _ hg hq, resolved_add hgSlot hqSlot,
      ampLp_add hgSlot.1.1 hqSlot.1.1⟩
  | smul z u _ hu =>
    obtain ⟨g, hg, hgSlot, rfl⟩ := hu
    exact ⟨z • g, Submodule.smul_mem _ z hg, resolved_smul hgSlot z, ampLp_smul z hgSlot.1.1⟩

private abbrev modeSpan {d : ℕ} (f : Fin d → Amp) : Submodule ℂ RealFrameAmbient :=
  Submodule.span ℂ (Set.range (ampLp ∘ f))

private theorem projectOn_valid {d : ℕ} {f : Fin d → Amp} (hf : ∀ i, Amplitude (f i))
    (g : Amp) : Amplitude (projectOn f g) :=
  QG.Scalar.Laboratory.faceFamilyAmplitude_valid hf Finset.univ g

private theorem ampLp_projectOn {d : ℕ} {f : Fin d → Amp} (hf : ∀ i, Amplitude (f i))
    (hOrtho : ∀ i k, pairAmp (f i) (f k) = if i = k then 1 else 0)
    {g : Amp} (hg : Amplitude g) :
    letI : FiniteDimensional ℂ (modeSpan f) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    ampLp (projectOn f g) = (modeSpan f).starProjection (ampLp g) := by
  let : FiniteDimensional ℂ (modeSpan f) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [projectOn, QG.Scalar.Laboratory.faceAmpLp_sum _ (fun i => amplitude_smul _ (hf i))]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [ampLp_smul _ (hf i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      have hp := QG.Scalar.Laboratory.faceFamilyAmplitude_pair_self hf Finset.univ g hOrtho
        (Finset.mem_univ i)
      change pairAmp (f i) (projectOn f g) = pairAmp (f i) g at hp
      change ⟪ampLp (f i), ampLp g - ampLp (projectOn f g)⟫_ℂ = 0
      rw [inner_sub_right, ampLp_inner (hf i) hg, ampLp_inner (hf i) (projectOn_valid hf g),
        hp, sub_self]
    | zero => exact inner_zero_left _
    | add _ _ _ _ hv hu => rw [inner_add_left, hv, hu, add_zero]
    | smul _ _ _ hv => rw [inner_smul_left, hv, mul_zero]

/-- The listed waves lie in the one-particle plane of the aperture. Each
basis amplitude belongs to the literal span of the list for its own tag. -/
theorem exists_aperture_spanning {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (hj : 2 ≤ j) (hR : 1 ≤ R) (n : Option (Fin 40) → ℕ)
    (f : (l : Option (Fin 40)) → Fin (n l) → Amp)
    (hf : ∀ l i, resolvedSlot c j R (f l i) l)
    (hNonzero : ∀ l, ∃ i, ampLp (f l i) ≠ 0) :
    ∃ (P : DS.Modes) (Z : Aperture w j P.d),
      P.d ≤ ∑ l, n l ∧ Z.f = P.b ∧ Z.R = R ∧ Z.P = QG.Scalar.Laboratory.labApertureProjection x P ∧
      (∀ i, Z.f i ∈ Submodule.span ℂ (Set.range (f (Z.tag i)))) ∧
      ∀ l i, projectOn Z.f (f l i) =ᵐ[volume] f l i := by
  let U (l : Option (Fin 40)) := modeSpan (f l)
  let (l : Option (Fin 40)) : FiniteDimensional ℂ (U l) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let m (l : Option (Fin 40)) := Module.finrank ℂ (U l)
  let B (l : Option (Fin 40)) := stdOrthonormalBasis ℂ (U l)
  have hm (l : Option (Fin 40)) : 0 < m l := by
    obtain ⟨i, hi⟩ := hNonzero l
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨ampLp (f l i), Submodule.subset_span ⟨i, rfl⟩⟩, fun h => hi (congrArg Subtype.val h)⟩
  choose g hgSpan hgSlot hgLp using fun (l : Option (Fin 40)) (k : Fin (m l)) =>
    resolved_span_representative (f l) (hf l) (B l k).property
  let σ := (l : Option (Fin 40)) × Fin (m l)
  let e := (Fintype.equivFin σ).symm
  have hOrtho (i k : σ) :
      pairAmp (g i.1 i.2) (g k.1 k.2) = if i = k then 1 else 0 := by
    rcases i with ⟨l, u⟩
    rcases k with ⟨p, v⟩
    by_cases h : l = p
    · subst p
      rw [← ampLp_inner (hgSlot l u).1.1 (hgSlot l v).1.1, hgLp, hgLp]
      change ⟪B l u, B l v⟫_ℂ = _
      have hEq : (⟨l, u⟩ : σ) = ⟨l, v⟩ ↔ u = v :=
        ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2,
          fun h => congrArg (fun z : Fin (m l) => (⟨l, z⟩ : σ)) h⟩
      simp only [orthonormal_iff_ite.mp (B l).orthonormal, hEq]
    · rw [resolved_pair_zero hj h (hgSlot _ _) (hgSlot _ _),
        ite_eq_right (fun he => h (congrArg Sigma.fst he))]
  let P : DS.Modes := {
    d := Fintype.card σ
    b := fun i => g (e i).1 (e i).2
    valid := fun i => (hgSlot (e i).1 (e i).2).1.1
    ortho := fun i k => by simpa only [e.injective.eq_iff] using hOrtho (e i) (e k)
  }
  let tag (i : Fin P.d) := (e i).1
  have hTag : Function.Surjective tag := by
    intro l
    exact ⟨e.symm ⟨l, ⟨0, hm l⟩⟩, by simp [tag]⟩
  obtain ⟨Z, hZF, hZTag, hZR, hZP⟩ := exists_aperture_of_modes w a S b hx P hR tag hTag
    (fun i => hgSlot (e i).1 (e i).2)
  refine ⟨P, Z, ?_, hZF, hZR, hZP, ?_, ?_⟩
  · change Fintype.card σ ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine Finset.sum_le_sum fun l _ => ?_
    exact (finrank_range_le_card (R := ℂ) (ampLp ∘ f l)).trans_eq (Fintype.card_fin _)
  · intro i
    rw [hZF, hZTag]
    exact hgSpan (e i).1 (e i).2
  · intro l i
    rw [hZF]
    let v : U l := ⟨ampLp (f l i), Submodule.subset_span ⟨i, rfl⟩⟩
    have hSum : (∑ k, ⟪B l k, v⟫_ℂ • ((B l k : U l) : RealFrameAmbient)) = ampLp (f l i) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg (fun u : U l => (u : RealFrameAmbient)) ((B l).sum_repr' v)
    have hMem : ampLp (f l i) ∈ modeSpan P.b := by
      rw [← hSum]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      rw [← hgLp l k]
      refine Submodule.subset_span ⟨e.symm ⟨l, k⟩, ?_⟩
      change ampLp (g (e (e.symm ⟨l, k⟩)).1 (e (e.symm ⟨l, k⟩)).2) = ampLp (g l k)
      rw [e.apply_symm_apply]
    have hValid := (hf l i).1.1
    have hProject := projectOn_valid P.valid (f l i)
    let : FiniteDimensional ℂ (modeSpan P.b) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hLp : ampLp (projectOn P.b (f l i)) = ampLp (f l i) :=
      (ampLp_projectOn P.valid P.ortho hValid).trans (Submodule.starProjection_eq_self_iff.mpr hMem)
    exact (frameRep_ampLp hProject).symm.trans (hLp.symm ▸ frameRep_ampLp hValid)

set_option maxHeartbeats 600000 in
private theorem projection_error_le_of_fixed {x : Realized c} {w : Field x} {d : ℕ}
    (Z : Aperture w j d) {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (hFix : projectOn Z.f v =ᵐ[volume] v) :
    normAmp (projectOn Z.f u - u) ≤ normAmp (v - u) := by
  have hMode (i : Fin d) : Amplitude (Z.f i) := (Z.finite.2 i).1.1
  let T := modeSpan Z.f
  let : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hProject {g : Amp} (hg : Amplitude g) : ampLp (projectOn Z.f g) = T.starProjection (ampLp g) :=
    ampLp_projectOn hMode Z.basis hg
  have hMem : ampLp v ∈ T := T.starProjection_eq_self_iff.mp
    ((hProject hv).symm.trans (ampLp_congr (projectOn_valid hMode v) hv hFix))
  have huValid := projectOn_valid hMode u
  calc
    normAmp (projectOn Z.f u - u) = ‖ampLp u - T.starProjection (ampLp u)‖ := by
      rw [← ampLp_norm (amplitude_sub huValid hu), ampLp_sub huValid hu,
        hProject hu, norm_sub_rev]
    _ ≤ ‖ampLp u - ampLp v‖ := by
      rw [T.starProjection_minimal]
      change _ ≤ ‖ampLp u - ((⟨ampLp v, hMem⟩ : T) : RealFrameAmbient)‖
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ _
    _ = normAmp (v - u) := by
      rw [← ampLp_norm (amplitude_sub hv hu), ampLp_sub hv hu, norm_sub_rev]

/-- A nearby listed wave in the aperture plane pays for each working and
clock direction without increasing the error allowance. -/
theorem approximates_of_nearby_lists {x : Realized c} {w : Field x} {d r : ℕ} {ι : Type}
    (Z : Aperture w j d) (A : OscFrame w ι) (D : DialBank x r) {ε : ℝ}
    {n : Option (Fin 40) → ℕ} (f : (l : Option (Fin 40)) → Fin (n l) → Amp)
    (hf : ∀ l i, Amplitude (f l i)) (hSpan : ∀ l i, projectOn Z.f (f l i) =ᵐ[volume] f l i)
    (hWorking : ∀ i, (∃ l k, normAmp (f l k - A.q i) ≤ ε) ∧
      (∃ l k, normAmp (f l k - A.p i) ≤ ε))
    (hClock : ∀ s k, (∃ l i, normAmp (f l i - D.f s k) ≤ ε) ∧
      (∃ l i, normAmp (f l i - realMate (D.f s k)) ≤ ε)) :
    approximates Z A D ε := by
  have hClose {v : Amp} (hv : Amplitude v) (h : ∃ l i, normAmp (f l i - v) ≤ ε) :
      normAmp (projectOn Z.f v - v) ≤ ε := by
    obtain ⟨l, i, hi⟩ := h
    exact (projection_error_le_of_fixed Z hv (hf l i) (hSpan l i)).trans hi
  refine ⟨fun i => ⟨hClose (A.skew.1 i).1 (hWorking i).1,
    hClose (A.skew.1 i).2 (hWorking i).2⟩, fun s k => ?_⟩
  have h := (D.smooth s k).1.1
  exact ⟨hClose h (hClock s k).1, hClose (mate_valid h) (hClock s k).2⟩

end QG.Scalar.Measurements.Laboratory.ApertureSpan
