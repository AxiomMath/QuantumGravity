import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideRows
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightGuidePhaseCoefficient

/-! The original guide columns on a native fresh-space count projection. -/

noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.OldExchange

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}
variable {u : t.Port} {q : ℝ} {g : ℕ → U.guides.E}

private theorem guide_zero_count_otherColumn (B : Guide U u q g) {k : ℕ} (hk : k ≠ 0)
    (v : B.rem.E) :
    (U.number u).P {(0 : ℝ)} (B.V k v) = 0 := by
  let N := U.number u
  let C := fun j : ℕ => N.P {(j : ℝ)}
  have hs := ((B.complete v).mapL (B.V k).toContinuousLinearMap).mapL (C 0)
  have hzero (l : ℕ) : C 0 (B.V k (B.remainder l v)) = 0 := by
    have he : C (k + l) (B.V k v) = B.V k (B.remainder l v) := B.whole l k v
    rw [← he]
    change (C 0 * C (k + l)) (B.V k v) = 0
    have hn : 0 ≠ k + l := by omega
    rw [wholeCountSector_disjoint N hn, zero_apply]
  have hs' : HasSum (fun _ : ℕ => (0 : U.guides.E)) (C 0 (B.V k v)) :=
    hs.congr_fun fun l => (hzero l).symm
  simpa only [C, N, Nat.cast_zero] using hs'.unique hasSum_zero

def guideZeroActiveRemainder (B : Guide U u q g) (v : U.guides.E) : B.rem.E :=
  (B.V 0).toContinuousLinearMap.adjoint v

/-- The true zero-count sector of a port lies in the zero-active column
of every original guide chart at that port, at any read date. -/
theorem guideZeroActiveRemainder_of_zero_count (B : Guide U u q g) (v : U.guides.E)
    (hv : (U.number u).P {(0 : ℝ)} v = v) :
    B.V 0 (guideZeroActiveRemainder B v) = v := by
  have htotal : Total (fun z : ℕ × B.rem.E => B.V z.1 z.2) := by
    apply (totalSpan _).2
    have he : range (fun z : ℕ × B.rem.E => B.V z.1 z.2) =
        ⋃ k, range (B.V k) := by
      ext y
      simp only [mem_range, mem_iUnion]
      exact ⟨fun ⟨⟨k,w⟩, hw⟩ => ⟨k,w,hw⟩, fun ⟨k,w,hw⟩ => ⟨(k,w),hw⟩⟩
    rw [he]
    exact B.total
  apply eqByTotal htotal
  rintro ⟨k,w⟩
  change ⟪B.V k w, B.V 0 (guideZeroActiveRemainder B v)⟫_ℂ = ⟪B.V k w,v⟫_ℂ
  by_cases hk : k = 0
  · subst k
    rw [(B.V 0).inner_map_map, guideZeroActiveRemainder]
    exact (B.V 0).toContinuousLinearMap.adjoint_inner_right w v
  · rw [B.orthogonal _ _ hk]
    let N := U.number u
    calc
      _ = ⟪N.P {(0 : ℝ)} (B.V k w),v⟫_ℂ := by rw [guide_zero_count_otherColumn B hk, inner_zero_left]
      _ = ⟪B.V k w,N.P {(0 : ℝ)} v⟫_ℂ := by
        have h := (wholeCountSector_star N 0).isSelfAdjoint.adjoint_eq
        rw [Nat.cast_zero] at h
        rw [← ContinuousLinearMap.adjoint_inner_right, h]
      _ = _ := by rw [hv]

private theorem guidePair_smul_right {H K M : Hilbert} (S : Split H K M)
    (v : H.E) (z : ℂ) (w : K.E) : S.pair v (z • w) = z • S.pair v w := by
  apply eqByTotal (pairTotal S)
  rintro ⟨a,b⟩
  simp only [inner_smul_right, S.inner, mul_left_comm]

/-- Select the active occupation through the original fresh Weyl and
whole-port PVM, keeping the original old guide vector outside this action. -/
def freshGuideSelected (A : Guides U oldModes oldCount) (u : t.Port) (q : ℝ)
    (l k : ℕ) (seed : A.fresh.E) : A.fresh.E :=
  (Real.sqrt k.factorial : ℂ) • (A.freshFock.lineNumber (A.freshLine u)).P {((k + l : ℕ) : ℝ)}
    (Real.exp (1 / 2) • A.freshFock.displace (insertLine (A.freshLine u) (detuned L u q 0)) seed)

theorem freshGuideSelected_eq_column (A : Guides U oldModes oldCount) (B : Guide U u q g)
    (old : A.old.E) (seed : A.fresh.E) (l k : ℕ) (v : B.rem.E)
    (hv : B.V 0 v = A.split.pair old seed) (ht : B.remainder l v = v)
    (hf : MemLp (detuned L u q 0) 2 volume) :
    A.split.pair old (freshGuideSelected A u q l k seed) = B.V k v := by
  let S : Set ℝ := {((k + l : ℕ) : ℝ)}
  let w := detuned L u q 0
  have hW : U.modes u w (A.split.pair old seed) =
      A.split.pair old (A.freshFock.displace (insertLine (A.freshLine u) w) seed) := by
    change unitaryOp (U.modes u w) (A.split.pair old seed) = _
    rw [A.freshAction u w hf, A.split.second]
    rfl
  have hp := guide_phase_countCoefficient B v l k ht 1
  simp only [one_pow, norm_one, one_smul, hv] at hp
  have hp' : (U.number u).P S (Real.exp (1 / 2) • U.modes u w (A.split.pair old seed)) =
      ((1 : ℂ) / Real.sqrt k.factorial) • B.V k v := by simpa only [one_pow] using hp
  have hnz : (Real.sqrt k.factorial : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsmul (y : A.fresh.E) :
      A.split.pair old (Real.exp (1 / 2) • y) = Real.exp (1 / 2) • A.split.pair old y := by
    simpa only [Complex.coe_smul] using guidePair_smul_right A.split old (Real.exp (1 / 2) : ℂ) y
  calc
    _ = (Real.sqrt k.factorial : ℂ) • (U.number u).P S
        (Real.exp (1 / 2) • U.modes u w (A.split.pair old seed)) := by
      unfold freshGuideSelected
      rw [guidePair_smul_right, A.freshPopulation u S (measurableSet_singleton _), hW]
      rw [← hsmul, A.split.second]
    _ = _ := by rw [hp', smul_smul, mul_one_div, div_self hnz, one_smul]

/-- For a native row whose selected line is empty, the active vacuum
remainder is fixed by the original chart and needs no comparison premise. -/
theorem freshGuideSelected_from_blank (A : Guides U oldModes oldCount) (B : Guide U u q g)
    (old : A.old.E) {w : FlightGuideWord t} (seed : FlightFreshGuideWave A w)
    (hblank : w.degree u = 0) (k : ℕ) (hf : MemLp (detuned L u q 0) 2 volume) :
    A.split.pair old (freshGuideSelected A u q 0 k seed.fresh) =
      B.V k (guideZeroActiveRemainder B (seed.physical old)) := by
  have hcount : (U.number u).P {(0 : ℝ)} (seed.physical old) = seed.physical old := by
    rw [seed.physical_population old u _ (measurableSet_singleton _), hblank]
    simp
  have hv := guideZeroActiveRemainder_of_zero_count B (seed.physical old) hcount
  refine freshGuideSelected_eq_column A B old seed.fresh 0 k _ hv ?_ hf
  apply (B.V 0).injective
  rw [← B.whole 0 0, hv]
  simpa only [zero_add, Nat.cast_zero] using hcount

end QG.Scalar.Records
