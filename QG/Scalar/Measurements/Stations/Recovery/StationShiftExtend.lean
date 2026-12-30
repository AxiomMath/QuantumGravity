import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBandDimension
import QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates

/-! A partial station shift extends without changing its prescribed columns. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem stationOrthogonalPair {α : Type} [Finite α] (f : α → Amp)
    (hf : ∀ i, Amplitude (f i)) :
    ∃ u v : Amp, Amplitude u ∧ Amplitude v ∧
      (pairAmp u u).im = 0 ∧ (pairAmp v v).im = 0 ∧ 2 * (pairAmp u v).im = 1 ∧
      ∀ i, pairAmp (f i) u = 0 ∧ pairAmp (f i) v = 0 := by
  let V := faceOneBodyBand (Set.univ : Set Space3)
  let g (i : α) : V := faceAmpOfBand (f i) (hf i) (Eventually.of_forall (by simp))
  let K := Submodule.span ℂ (Set.range g)
  let hFinite : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  have hK : K ≠ ⊤ := by
    intro he
    let hTop : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := he ▸ hFinite
    have hFin : FiniteDimensional ℂ V :=
      LinearEquiv.finiteDimensional (K := ℂ) (V := ↥(⊤ : Submodule ℂ V)) Submodule.topEquiv
    exact faceOneBodyBand_not_finiteDimensional (q := (0 : Space3)) (r := 1)
      (by norm_num) (Set.subset_univ _) hFin
  have hOrth : Kᗮ ≠ ⊥ := fun he => hK (Submodule.orthogonal_eq_bot_iff.mp he)
  obtain ⟨y, hy, hne⟩ := Kᗮ.ne_bot_iff.mp hOrth
  let a : ℝ := (Real.sqrt 2 * ‖y‖)⁻¹
  let z := (a : ℂ) • y
  let u : Amp := frameRep z
  let v : Amp := Complex.I • u
  have hu : Amplitude u := faceOneBodyBand_valid z
  have hv : Amplitude v := amplitude_smul _ hu
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hne
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hzNorm : ‖z‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [a]; positivity)]
    dsimp only [a]
    field_simp
  have hSelf : pairAmp u u = (1/2 : ℂ) := by
    rw [pair_norm_sq hu, ← ampLp_norm hu]
    change (↑‖ampLp (frameRep z)‖ : ℂ)^2 = _
    rw [ampLp_faceOneBodyBand_rep]
    change (↑‖z‖ : ℂ)^2 = _
    rw [hzNorm, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hOrtho (i : α) : pairAmp (f i) u = 0 := by
    have hz : z ∈ Kᗮ := Kᗮ.smul_mem _ hy
    have he : ⟪g i,z⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span ⟨i,rfl⟩)
    rw [← ampLp_inner (hf i) hu]
    change ⟪(g i : RealFrameAmbient), ampLp (frameRep z)⟫_ℂ = 0
    rw [ampLp_faceOneBodyBand_rep]
    exact he
  refine ⟨u,v,hu,hv,?_,?_,?_, fun i => ⟨hOrtho i, ?_⟩⟩
  · rw [hSelf]; norm_num
  · dsimp only [v]
    rw [pair_smul_left, pair_smul_right, hSelf, Complex.conj_I, ← mul_assoc,
      neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    norm_num
  · dsimp only [v]
    rw [pair_smul_right, hSelf]
    norm_num [Complex.mul_im]
  · dsimp only [v]
    rw [pair_smul_right, hOrtho i, mul_zero]

private theorem stationShift_adjoin {ι : Type} {I J : Finset ι} {a : ι} (hIJ : I ⊆ J)
    (hNew : ∀ j ∈ J, j ∉ I → j = a) {q p : ↥I → Amp} (h : Shift q p) :
    ∃ Q P : ↥J → Amp, Shift Q P ∧
      ∀ j : ↥I, Q ⟨j.val,hIJ j.property⟩ = q j ∧ P ⟨j.val,hIJ j.property⟩ = p j := by
  let f (j : AxisIndex ↥I) := if j.2 then p j.1 else q j.1
  have hf (j : AxisIndex ↥I) : Amplitude (f j) := by
    rcases j with ⟨j,_|_⟩
    · exact (h.1 j).1
    · exact (h.1 j).2
  obtain ⟨u,v,hu,hv,huu,hvv,huv,hOrth⟩ := stationOrthogonalPair f hf
  let Q (j : ↥J) := if hj : j.val ∈ I then q ⟨j.val,hj⟩ else u
  let P (j : ↥J) := if hj : j.val ∈ I then p ⟨j.val,hj⟩ else v
  refine ⟨Q,P,⟨?_,?_⟩, fun j => ?_⟩
  · intro j
    by_cases hj : j.val ∈ I
    · simpa [Q,P,hj] using h.1 ⟨j.val,hj⟩
    · simpa [Q,P,hj] using And.intro hu hv
  · intro i j
    by_cases hi : i.val ∈ I <;> by_cases hj : j.val ∈ I
    · have he : (⟨i.val,hi⟩ : ↥I) = ⟨j.val,hj⟩ ↔ i = j :=
        ⟨fun h => Subtype.ext (congrArg (fun z : ↥I => z.val) h),
          fun h => Subtype.ext (congrArg (fun z : ↥J => z.val) h)⟩
      by_cases hij : i = j
      · simpa only [Q,P,dite_eq_left hi,dite_eq_left hj,he,ite_eq_left hij] using
          h.2 ⟨i.val,hi⟩ ⟨j.val,hj⟩
      · simpa only [Q,P,dite_eq_left hi,dite_eq_left hj,he,ite_eq_right hij] using
          h.2 ⟨i.val,hi⟩ ⟨j.val,hj⟩
    · have hne : i ≠ j := fun he => hj (he ▸ hi)
      have hqu : pairAmp (q ⟨i.val,hi⟩) u = 0 := (hOrth (⟨i.val,hi⟩,false)).1
      have hpv : pairAmp (p ⟨i.val,hi⟩) v = 0 := (hOrth (⟨i.val,hi⟩,true)).2
      have hqv : pairAmp (q ⟨i.val,hi⟩) v = 0 := (hOrth (⟨i.val,hi⟩,false)).2
      simp [Q,P,hi,hj,hne,hqu,hpv,hqv]
    · have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
      have huq : pairAmp u (q ⟨j.val,hj⟩) = 0 := by
        rw [← pair_conj (q ⟨j.val,hj⟩) u, show pairAmp (q ⟨j.val,hj⟩) u = 0 from
          (hOrth (⟨j.val,hj⟩,false)).1, map_zero]
      have hvp : pairAmp v (p ⟨j.val,hj⟩) = 0 := by
        rw [← pair_conj (p ⟨j.val,hj⟩) v, show pairAmp (p ⟨j.val,hj⟩) v = 0 from
          (hOrth (⟨j.val,hj⟩,true)).2, map_zero]
      have hup : pairAmp u (p ⟨j.val,hj⟩) = 0 := by
        rw [← pair_conj (p ⟨j.val,hj⟩) u, show pairAmp (p ⟨j.val,hj⟩) u = 0 from
          (hOrth (⟨j.val,hj⟩,true)).1, map_zero]
      simp [Q,P,hi,hj,hne,huq,hvp,hup]
    · have he : i = j := Subtype.ext ((hNew i.val i.property hi).trans (hNew j.val j.property hj).symm)
      rw [ite_eq_left he]
      simp [Q,P,hi,hj,huu,hvv,huv]
  · simp [Q,P,j.property]

/-- Complete a finite partial station frame in the ordinary amplitude
space, with exact equality on its prescribed physical slots. -/
theorem stationShift_extend {ι : Type} [Fintype ι] (I : Finset ι)
    {q p : ↥I → Amp} (h : Shift q p) :
    ∃ Q P : ι → Amp, Shift Q P ∧ ∀ j : ↥I, Q j.val = q j ∧ P j.val = p j := by
  have hAll (s : Finset ι) :
      ∀ (q p : ↥(Finset.univ \ s) → Amp), Shift q p →
        ∃ Q P : ι → Amp, Shift Q P ∧
          ∀ j : ↥(Finset.univ \ s), Q j.val = q j ∧ P j.val = p j := by
    induction s using Finset.induction_on with
    | empty =>
      intro q p h
      let j (i : ι) : ↥(Finset.univ \ ∅ : Finset ι) := ⟨i, by simp⟩
      refine ⟨fun i => q (j i), fun i => p (j i), ⟨fun i => h.1 (j i), fun i l => ?_⟩,
        fun i => ⟨rfl,rfl⟩⟩
      simpa [j, Subtype.ext_iff] using h.2 (j i) (j l)
    | @insert a s ha ih =>
      intro q p h
      let K := Finset.univ \ insert a s
      let J := Finset.univ \ s
      have hKJ : K ⊆ J := by
        intro i hi
        simpa only [J, Finset.mem_sdiff, Finset.mem_univ, true_and] using
          fun hs => (Finset.mem_sdiff.mp hi).2 (Finset.mem_insert_of_mem hs)
      have hNew (i : ι) (hi : i ∈ J) (hOut : i ∉ K) : i = a := by
        have hs : i ∉ s := (Finset.mem_sdiff.mp hi).2
        by_contra hn
        exact hOut (by simp [K, hn, hs])
      obtain ⟨q',p',h',hOld⟩ := stationShift_adjoin hKJ hNew h
      obtain ⟨Q,P,hFull,hKeep⟩ := ih q' p' h'
      refine ⟨Q,P,hFull,fun j => ?_⟩
      have hAt := hKeep ⟨j.val,hKJ j.property⟩
      exact ⟨hAt.1.trans (hOld j).1, hAt.2.trans (hOld j).2⟩
  have hs : Finset.univ \ (Finset.univ \ I) = I := by ext i; simp
  have hGoal := hAll (Finset.univ \ I)
  rw [hs] at hGoal
  exact hGoal q p h

end QG.Scalar.Measurements.Stations
