import QG.Scalar.BlackHoles.Records.Histories.HistorySurprisal

/-! Retained-history mass from the full-law floor, mass, and surprisal estimates. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The numerical mass of the actual retained set. The predictable entropy error
is required only on positive-weight histories above the floor and in the terminal
mass window. The three exceptional probabilities are measured under the full law. -/
theorem retainedHistoryPaths_weight_ge_of_errors (hR : 0 < R) {m floor : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    {entropyRef massRef massTolerance β ε floorError massError surprisalError : ℝ}
    (hfloor : pathEventWeight t (fun π => prior t π m < floor) ≤ floorError)
    (hmass : pathEventWeight t (fun π =>
      massTolerance < |massLevel d R (prior t π m) - massRef|) ≤ massError)
    (hsurprisal : pathEventWeight t (fun π => probability t π ≠ 0 ∧
      ∃ j : Fin (m + 1), (∀ i < j.val, floor ≤ prior t π i) ∧
        β ≤ |-Real.log (pathLaw t π j.val) -
          contactMeanPrefix t (contactSurprisalIncrement t) π j.val|) ≤ surprisalError)
    (hentropy : ∀ π, probability t π ≠ 0 → floor ≤ prior t π m →
      |massLevel d R (prior t π m) - massRef| ≤ massTolerance →
      |contactMeanPrefix t (contactSurprisalIncrement t) π m - entropyRef| ≤ ε) :
    1 - (floorError + massError + surprisalError) ≤
      ∑ π ∈ retainedHistoryPaths t m floor τ (entropyRef - (β + ε)) (entropyRef + (β + ε)),
        pathLaw t π m := by
  rw [retainedHistoryPaths_weight_eq t hR m floor hm]
  let keep (π : Path t) := floor ≤ prior t π m ∧ 0 < pathLaw t π m ∧
    -Real.log (pathLaw t π m) ∈ Set.Icc (entropyRef - (β + ε)) (entropyRef + (β + ε))
  let below (π : Path t) := prior t π m < floor
  let outside (π : Path t) := massTolerance < |massLevel d R (prior t π m) - massRef|
  let fluctuate (π : Path t) := probability t π ≠ 0 ∧
    ∃ j : Fin (m + 1), (∀ i < j.val, floor ≤ prior t π i) ∧
      β ≤ |-Real.log (pathLaw t π j.val) -
        contactMeanPrefix t (contactSurprisalIncrement t) π j.val|
  have hcover (π : Path t) (hπ : probability t π ≠ 0) :
      keep π ∨ below π ∨ outside π ∨ fluctuate π := by
    by_cases hf : below π
    · exact Or.inr (Or.inl hf)
    by_cases hw : outside π
    · exact Or.inr (Or.inr (Or.inl hw))
    by_cases hs : fluctuate π
    · exact Or.inr (Or.inr (Or.inr hs))
    have hsurvive : floor ≤ prior t π m := le_of_not_gt hf
    have hterminal : |massLevel d R (prior t π m) - massRef| ≤ massTolerance := le_of_not_gt hw
    have hpath : 0 < pathLaw t π m := by
      unfold pathLaw
      refine Finset.prod_pos fun u _ => ?_
      by_cases hu : u.val < m
      · rw [ite_eq_left hu]
        refine lt_of_le_of_ne (contactLaw_nonneg t hR u _ _) ?_
        intro hz
        exact hπ (Finset.prod_eq_zero (Finset.mem_univ u) hz.symm)
      · rw [ite_eq_right hu]
        exact zero_lt_one
    have hfluct : |-Real.log (pathLaw t π m) -
        contactMeanPrefix t (contactSurprisalIncrement t) π m| ≤ β :=
      le_of_lt (lt_of_not_ge (fun h => hs ⟨hπ, ⟨m, Nat.lt_succ_self m⟩,
        fun i hi => hsurvive.trans (prior_antitone t π hi.le), h⟩))
    have hmean := hentropy π hπ hsurvive hterminal
    have habs : |-Real.log (pathLaw t π m) - entropyRef| ≤ β + ε := by
      calc
        _ = |(-Real.log (pathLaw t π m) -
              contactMeanPrefix t (contactSurprisalIncrement t) π m) +
              (contactMeanPrefix t (contactSurprisalIncrement t) π m - entropyRef)| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le ..).trans (add_le_add hfluct hmean)
    have ⟨hl, hr⟩ := abs_le.mp habs
    exact Or.inl ⟨hsurvive, hpath, by constructor <;> linarith⟩
  let indicator (E : Path t → Prop) (π : Path t) := if E π then probability t π else 0
  have hpoint (π : Path t) : probability t π ≤
      indicator keep π + indicator below π + indicator outside π + indicator fluctuate π := by
    by_cases hπ : probability t π = 0
    · simp only [indicator, hπ, ite_self, add_zero, le_refl]
    have hn (E : Path t → Prop) : 0 ≤ indicator E π := by
      unfold indicator
      split
      · exact path_probability_nonneg t hR π
      · exact le_rfl
    have hk := hn keep
    have hf := hn below
    have hw := hn outside
    have hs := hn fluctuate
    rcases hcover π hπ with h | h | h | h <;>
      simp only [indicator, ite_eq_left h] at hk hf hw hs ⊢ <;> linarith only [hk, hf, hw, hs]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hpoint π)
  simp only [Finset.sum_add_distrib, path_probability_sum t hR] at hsum
  change 1 ≤ pathEventWeight t keep + pathEventWeight t below +
    pathEventWeight t outside + pathEventWeight t fluctuate at hsum
  change 1 - (floorError + massError + surprisalError) ≤ pathEventWeight t keep
  change pathEventWeight t below ≤ floorError at hfloor
  change pathEventWeight t outside ≤ massError at hmass
  change pathEventWeight t fluctuate ≤ surprisalError at hsurprisal
  linarith only [hsum, hfloor, hmass, hsurprisal]

/-- The stopped floor and surprisal Gaussian estimates give high numerical
and Born mass for the same retained set. The terminal mass-window error and
predictable entropy approximation are supplied separately. -/
theorem retainedHistoryPaths_mass_ge_gaussian (hR : 0 < R) {q cFloor cSurprisal : ℝ}
    (hq : 0 < q) (hcFloor₀ : 0 ≤ cFloor) (hcFloor : cFloor ≤ q / 4)
    (hcSurprisal₀ : 0 ≤ cSurprisal) (hcSurprisal : cSurprisal ≤ 1 / 4) :
    ∃ KFloor KSurprisal : ℝ, 0 < KFloor ∧ 0 < KSurprisal ∧
      ∀ {m floor : ℕ}, m ≤ t.slots * t.rounds → 1 < D d R floor →
      q ≤ d.rate * massLevel d R floor / R →
      ∀ {N ηFloor ηSurprisal : ℝ}, (t.rounds : ℝ) ≤ N →
      0 ≤ ηFloor → ηFloor ≤ 2 * KFloor * cFloor →
      0 ≤ ηSurprisal → ηSurprisal ≤ 2 * KSurprisal * cSurprisal →
      (∀ (π : Path t) (j : ℕ), j ≤ m → probability t π ≠ 0 →
        (∀ i < j, floor ≤ prior t π i) →
        (∀ i < j, |stoppedContactSum t (contactLevelIncrement t d.δ) floor π i| < ηFloor * N) →
        d.δ * floor + ηFloor * N ≤ d.δ * s₀ +
          contactMeanPrefix t (contactLevelIncrement t d.δ) π j) →
      ∀ (τ : Path t) (z : Draw t) (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
        {entropyRef massRef massTolerance ε massError : ℝ},
      pathEventWeight t (fun π =>
        massTolerance < |massLevel d R (prior t π m) - massRef|) ≤ massError →
      (∀ π, probability t π ≠ 0 → floor ≤ prior t π m →
        |massLevel d R (prior t π m) - massRef| ≤ massTolerance →
        |contactMeanPrefix t (contactSurprisalIncrement t) π m - entropyRef| ≤ ε) →
      let radius := ηSurprisal * N + ε
      let selected := retainedHistoryPaths t m floor τ (entropyRef - radius) (entropyRef + radius)
      let lower := 1 - ((m + 1 : ℝ) * (2 * Real.exp (-(ηFloor ^ 2 * N / (4 * KFloor)))) +
        massError + (m + 1 : ℝ) * (2 * Real.exp (-(ηSurprisal ^ 2 * N / (4 * KSurprisal)))))
      lower ≤ (∑ π ∈ selected, pathLaw t π m) ∧
        lower - matrixHistoryDiscrepancy t z ρ m floor ≤
          (∑ π ∈ selected, matrixHistoryMass t z π m ρ) := by
  obtain ⟨KFloor, hKFloor, hfloorBound⟩ :=
    pathEventWeight_belowFloor_gaussian t hR hq hcFloor₀ hcFloor
  obtain ⟨KSurprisal, hKSurprisal, hsurprisalBound⟩ :=
    pathLaw_surprisal_gaussian t hR hq hcSurprisal₀ hcSurprisal
  refine ⟨KFloor, KSurprisal, hKFloor, hKSurprisal, ?_⟩
  intro m floor hm hd hqfloor N ηFloor ηSurprisal hN hηFloor hηFloor' hηSurprisal hηSurprisal'
    hmargin τ z ρ entropyRef massRef massTolerance ε massError hmass hentropy
  have hfloor := hfloorBound hm hd hqfloor hN hηFloor hηFloor' hmargin
  have hsurprisal := hsurprisalBound hm hd hqfloor hN hηSurprisal hηSurprisal'
  have hweight := retainedHistoryPaths_weight_ge_of_errors t hR hm τ hfloor hmass hsurprisal hentropy
  refine ⟨hweight, ?_⟩
  have hborn := retainedHistoryPaths_mass_error t hR z m floor hm τ
    (entropyRef - (ηSurprisal * N + ε)) (entropyRef + (ηSurprisal * N + ε)) ρ
  rw [← retainedHistoryPaths_weight_eq t hR m floor hm τ] at hborn
  have hbornLower := (abs_le.mp hborn).1
  linarith only [hweight, hbornLower]

end QG.Scalar.Records
