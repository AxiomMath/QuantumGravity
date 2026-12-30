import QG.Scalar.BlackHoles.Records.OpticalTransport.VaryingInletExchangeOperators

/-! The true number-graph price of coherent sums on the literal occupied chart. -/

noncomputable section

set_option maxHeartbeats 1100000
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Witness Boson Recognition QG.Scalar.Microscopic
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.CompactModes
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff
open private packetLow packetOccupation_support packetOccupation_degree packet_chart_pair from
  QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledPacketHousing
open private housingFrequencySplit_pure from QG.Scalar.BlackHoles.Records.Outgoing.HousingOpeningColumns
open private reachedLabel_ext from QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedReachedCoefficients
open private housingGridPair_ket from QG.Scalar.BlackHoles.Records.Outgoing.HousingGridInstall

variable {c : Constants} {x : Realized c}

/-- Number atoms act diagonally on a vector supported in one original sector. -/
private theorem flightNumberAtom_of_pure {v : x.H.E} {p : ℕ}
    (hv : ∀ n, n ≠ p → x.F.wave n v =ᵐ[volume] 0) (n : ℕ) :
    x.F.number.P {(n : ℝ)} v = if p = n then v else 0 := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro j
  have hd := x.F.count {(n : ℝ)} (measurableSet_singleton _) j v
  have hz : x.F.wave j 0 =ᵐ[volume] 0 := by
    simpa using S.wave_smul j 0 0
  change x.F.wave j (x.F.number.P {(n : ℝ)} v) =ᵐ[volume]
    x.F.wave j (if p = n then v else 0)
  by_cases hj : j = p
  · subst j
    by_cases hp : p = n
    · subst n
      filter_upwards [hd] with k hk
      simpa using hk
    · have hf : (p : ℝ) ≠ (n : ℝ) := by exact_mod_cast hp
      rw [ite_eq_right hp]
      filter_upwards [hd, hz] with k hk hzero
      rw [hk, Set.mem_singleton_iff, ite_eq_right hf, hzero, Pi.zero_apply]
  · filter_upwards [hd, hv j hj, hz] with k hk he hzero
    by_cases hp : p = n
    · simp [hk, he, hp]
    · simp [hk, he, hzero, hp]

/-- Exact weighted Parseval on any finite orthonormal family of true
number eigenvectors. The input may coherently mix arbitrary occupations. -/
theorem flightNumberGraph_orthonormal_sum {α : Type} (s : Finset α)
    (v : α → x.H.E) (degree : α → ℕ) (a : α → ℂ)
    (hunit : ∀ i ∈ s, ‖v i‖ = 1)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hpure : ∀ i ∈ s, ∀ n, n ≠ degree i → x.F.wave n (v i) =ᵐ[volume] 0) :
    numberGraph x (∑ i ∈ s, a i • v i)
      (Real.sqrt (∑ i ∈ s, (1 + (degree i : ℝ)) ^ 3 * ‖a i‖ ^ 2)) := by
  let P (n : ℕ) := x.F.number.P {(n : ℝ)}
  let w (n : ℕ) (i : α) := if i ∈ s ∧ degree i = n then a i • v i else 0
  let weight (n : ℕ) := (1 + (n : ℝ)) ^ 3
  let g (i : α) := weight (degree i) * ‖a i‖ ^ 2
  have hpos : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg fun i _ => by dsimp [g, weight]; positivity
  have hP (n : ℕ) :
      P n (∑ i ∈ s, a i • v i) = ∑ i ∈ s, w n i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, show P n (v i) = if degree i = n then v i else 0 from
      flightNumberAtom_of_pure (hpure i hi) n]
    by_cases h : degree i = n <;> simp [w, hi, h]
  have hw (n : ℕ) : Pairwise fun i j => ⟪w n i, w n j⟫_ℂ = 0 := by
    intro i j hij
    by_cases hi : i ∈ s ∧ degree i = n
    · by_cases hj : j ∈ s ∧ degree j = n
      · simp [w, hi, hj, horth i hi.1 j hj.1 hij]
      · simp [w, hj]
    · simp [w, hi]
  have hrow (n : ℕ) :
      weight n * ‖P n (∑ i ∈ s, a i • v i)‖ ^ 2 =
        ∑ i ∈ s, if degree i = n then g i else 0 := by
    rw [hP n, norm_sum_sq _ _ (hw n), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : degree i = n
    · simp [w, hi, h, norm_smul, hunit i hi, g, weight]
    · simp [w, h]
  have hfinite :
      (∑ n ∈ s.image degree, ∑ i ∈ s, if degree i = n then g i else 0) = ∑ i ∈ s, g i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi =>
      Finset.sum_eq_single_of_mem (degree i) (Finset.mem_image_of_mem degree hi)
        (fun n _ hn => ite_eq_right (Ne.symm hn)) |>.trans (ite_eq_left rfl)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  change HasSum (fun n => weight n * ‖P n (∑ i ∈ s, a i • v i)‖ ^ 2)
    ((Real.sqrt (∑ i ∈ s, g i)) ^ 2)
  rw [Real.sq_sqrt hpos, ← hfinite]
  simp_rw [hrow]
  refine hasSum_sum_of_ne_finset_zero fun n hn => Finset.sum_eq_zero fun i hi => ?_
  exact ite_eq_right (show degree i ≠ n from fun h => hn (h ▸ Finset.mem_image_of_mem degree hi))

/-- The original orthonormal packet words are multiplied by the fixed
ordinary high housing row through the actual frequency split. -/
def flightPacketField {R : ℝ} {ι : Type} [Fintype ι]
    (h : (housingHighFock x R).E) (P : HousingPacketFamily c R ι) (word : ι →₀ ℕ) : x.H.E :=
  (housingFrequencySplit x R).pair h (packetLow P word)

variable {R : ℝ} {ι : Type} [Fintype ι]

private theorem flightPacketField_inner (h : (housingHighFock x R).E) (hh : ‖h‖ = 1)
    (P : HousingPacketFamily c R ι) (w z : ι →₀ ℕ) :
    ⟪flightPacketField h P w, flightPacketField h P z⟫_ℂ = if w = z then 1 else 0 := by
  rw [flightPacketField, flightPacketField, (housingFrequencySplit x R).inner, inner_self_eq_norm_sq_to_K,
    hh]
  change (1 : ℂ) ^ 2 * ⟪packetLow P w, packetLow P z⟫_ℂ = _
  rw [one_pow, one_mul]
  exact visitOccupationVector_inner (housingSectors x) P.axis P.valid P.orthogonal w z

private theorem flightPacketField_pure (h : (housingHighFock x R).E) (n : ℕ)
    (hh : ∀ m, m ≠ n → x.F.wave m (h : x.H.E) =ᵐ[volume] 0)
    (P : HousingPacketFamily c R ι) (w : ι →₀ ℕ) :
    ∀ m, m ≠ n + packetOccupationCount w → x.F.wave m (flightPacketField h P w) =ᵐ[volume] 0 := by
  have hlow (m : ℕ) (hm : m ≠ packetOccupationCount w) :
      x.F.wave m (packetLow (x := x) P w : x.H.E) =ᵐ[volume] 0 := by
    filter_upwards [packetOccupation_support (x := x) P w m] with k hk
    funext σ
    by_contra hn
    exact hm ((hk σ hn).1.trans (packetOccupation_degree w))
  exact housingFrequencySplit_pure h (packetLow P w) hh hlow

/-- A coherent slice of normalized ordinary packet fields has a
number-graph bound from the highest admitted total field occupation.
Injectivity is required only on the selected coefficient slice. -/
theorem flightPacketField_numberGraph {α : Type} (h : (housingHighFock x R).E) (hh : ‖h‖ = 1)
    (n cap : ℕ) (hhigh : ∀ m, m ≠ n → x.F.wave m (h : x.H.E) =ᵐ[volume] 0)
    (P : HousingPacketFamily c R ι) (s : Finset α) (word : α → ι →₀ ℕ) (a : α → ℂ)
    (hinj : Set.InjOn word ↑s) (hcap : ∀ i ∈ s, packetOccupationCount (word i) ≤ cap) :
    ∃ K : ℝ, numberGraph x (∑ i ∈ s, a i • flightPacketField h P (word i)) K ∧
      K ≤ Real.sqrt ((1 + ((n + cap : ℕ) : ℝ)) ^ 3) * Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) := by
  let degree (i : α) := n + packetOccupationCount (word i)
  refine ⟨Real.sqrt (∑ i ∈ s, (1 + (degree i : ℝ)) ^ 3 * ‖a i‖ ^ 2), ?_, ?_⟩
  · refine flightNumberGraph_orthonormal_sum s _ degree a (fun i _ => ?_) (fun i hi j hj hij => ?_)
      (fun i _ => flightPacketField_pure h n hhigh P (word i))
    · have he := congrArg Complex.re (flightPacketField_inner h hh P (word i) (word i))
      rw [ite_eq_left rfl, ← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at he
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)
    · rw [flightPacketField_inner h hh P, ite_eq_right (fun he => hij (hinj hi hj he))]
  · rw [← Real.sqrt_mul (by positivity), Finset.mul_sum]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hd : (degree i : ℝ) ≤ ((n + cap : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (hcap i hi) n
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right hd 1) 3

variable {F : Barrier} {d : Mesh} {s₀ : ℕ} {t : Schedule F d R s₀}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ}

/-- The installed grid row of the written housing chart is exactly the
physical identification of the ordinary packet product. -/
theorem varyingInletGridField_eq {E : Base x d R} {T : Ports E t} {Z : PortBank T}
    {first : ℕ} {mass : LevelIndex d R s₀ → ℕ} {windows : LevelIndex d R s₀ → Set ℝ}
    (grid : HousingGridFamily x p first mass windows)
    (hgrid : ∀ (s : Fin (s₀ + 1)) u w, G.V s.val u (housingSoftIso x R d.ζ w) =
      housingGridPair grid.column grid.orthonormal s u w)
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (r : LevelIndex d R s₀)
    (armed : Bool) (z : VaryingInletLabel t ι (2 * guard d R))
    (rest : Z.spectators.E) (rotor : E.frame.body.E) :
    (varyingInletColumn S P (some r) armed z rest rotor).field =
      x.J (flightPacketField (grid.column r) P z.val.word) := by
  let soft := housingPacketSoft S P z.val.word (z.val.word_le_total.trans z.property)
  have hcut : S.softIso soft ∈ Set.range (housingSoftIso x R d.ζ) := by
    rw [housingSoftIso_range, ← S.softSpace]
    exact Set.mem_range_self soft
  obtain ⟨cut, hcut⟩ := hcut
  change x.J (G.V r.1.val (ket r.2) (S.softIso soft)) =
    x.J (flightPacketField (grid.column r) P z.val.word)
  rw [← hcut, hgrid, housingGridPair_ket, flightPacketField]
  have hlow : housingCutToLowFock x R d.ζ cut = packetLow P z.val.word := by
    apply Subtype.ext
    rw [housingCutToLowFock_val, hcut, housingPacketSoft_identified]
    rfl
  rw [hlow]

/-- A change of the one active occupation uses exactly one original
aperture remainder on both sides. -/
theorem flightPacketField_commonOpeningRemainder
    {L : Route t} {H : Harmonics} {v : t.Port} {q y : ℝ}
    (h : (housingHighFock x R).E) (P : HousingPacketFamily c R ι)
    (A : Opening x H L v q y δ) (hR : 0 < R) (i : ι) (hi : HousingPacketOpening P A i)
    (before after : ι →₀ ℕ) (hword : before.erase i = after.erase i) :
    ∃ rem : A.frame.rem.E,
      A.control.put (flightPacketField h P before) = A.frame.V (axisOccupation A.active (before i)) rem ∧
      A.control.put (flightPacketField h P after) = A.frame.V (axisOccupation A.active (after i)) rem := by
  let rem (w : ι →₀ ℕ) := (A.frame.V 0).toContinuousLinearMap.adjoint
    (A.control.put (flightPacketField h P (w.erase i)))
  have he (w : ι →₀ ℕ) :
      A.control.put (flightPacketField h P w) = A.frame.V (axisOccupation A.active (w i)) (rem w) := by
    have hp := packet_chart_pair P A hR hi w h (w i)
    change A.control.put.symm (A.frame.V (axisOccupation A.active (w i)) (rem w)) =
      flightPacketField h P (updatePacketOccupation w i (w i)) at hp
    rw [updatePacketOccupation_self] at hp
    have hc := congrArg A.control.put hp
    rwa [LinearIsometryEquiv.apply_symm_apply, eq_comm] at hc
  refine ⟨rem before, he before, ?_⟩
  have hr : rem before = rem after := by
    dsimp only [rem]
    rw [hword]
  rw [hr]
  exact he after

variable {κ : Type}

/-- The exact opening tag identifies stock, counter and the active guide.
Its remaining spectator coordinate must identify the other written guide
counts when they vary on the comparison space. -/
theorem varyingInletOpeningTag_word_injOn (armed loaned : Bool) (u : t.Port) (cap : ℕ)
    (restTag : VaryingInletLabel t ι cap → κ) (i : ι)
    (hrest : ∀ z z', restTag z = restTag z' → ∀ v, v ≠ u →
      (z.val.guideCount v, z.val.guideTail v) = (z'.val.guideCount v, z'.val.guideTail v))
    (tag : FlightOpeningTag t κ) (k : Fin (cap + 1)) :
    Set.InjOn (fun z : VaryingInletLabel t ι cap => z.val.word)
      (↑(flightTagFiber (varyingInletOpeningTag armed loaned u cap restTag)
        (varyingInletOpeningSlot i cap) tag k) : Set (VaryingInletLabel t ι cap)) := by
  intro z hz z' hz' hword
  have htag :
      varyingInletOpeningTag armed loaned u cap restTag z =
        varyingInletOpeningTag armed loaned u cap restTag z' :=
    ((Finset.mem_filter.mp hz).2.1).trans ((Finset.mem_filter.mp hz').2.1).symm
  have he (v : t.Port) :
      (z.val.guideCount v, z.val.guideTail v) = (z'.val.guideCount v, z'.val.guideTail v) := by
    by_cases hv : v = u
    · subst v
      exact congrArg (fun a => (a.guideCount, a.guideTail)) htag
    · exact hrest z z' (congrArg FlightOpeningTag.spectatorTag htag) v hv
  apply Subtype.ext
  exact reachedLabel_ext hword (congrArg FlightOpeningTag.stock htag)
    (funext fun v => congrArg Prod.fst (he v)) (funext fun v => congrArg Prod.snd (he v))
    (congrArg FlightOpeningTag.digit htag)

/-- The coherent number-graph premise of the compact applied-intertwiner
on the literal capped grid housing chart. The square root of the cubic
weight uses the original fixed high count plus the written total cap. -/
theorem varyingInletGridField_fiberNumberGraph
    {first : ℕ} {mass : LevelIndex d R s₀ → ℕ} {windows : LevelIndex d R s₀ → Set ℝ}
    (grid : HousingGridFamily x p first mass windows) (r : LevelIndex d R s₀)
    (P : HousingPacketFamily c R ι) (armed loaned : Bool) (u : t.Port) (cap : ℕ)
    (restTag : VaryingInletLabel t ι cap → κ) (i : ι)
    (hrest : ∀ z z', restTag z = restTag z' → ∀ v, v ≠ u →
      (z.val.guideCount v, z.val.guideTail v) = (z'.val.guideCount v, z'.val.guideTail v))
    (a : VaryingInletLabel t ι cap → ℂ) (tag : FlightOpeningTag t κ) (k : Fin (cap + 1)) :
    let s := flightTagFiber (varyingInletOpeningTag armed loaned u cap restTag)
      (varyingInletOpeningSlot i cap) tag k
    let b := Real.sqrt ((1 + ((seedSize (mass r) true + 3 + cap : ℕ) : ℝ)) ^ 3)
    ∃ K : ℝ, numberGraph x (∑ z ∈ s, a z • flightPacketField (grid.column r) P z.val.word) K ∧
      K ≤ b * Real.sqrt (∑ z ∈ s, ‖a z‖ ^ 2) := by
  dsimp only
  let s := flightTagFiber (varyingInletOpeningTag armed loaned u cap restTag)
    (varyingInletOpeningSlot i cap) tag k
  let word (z : VaryingInletLabel t ι cap) := z.val.word
  have hcut (z : VaryingInletLabel t ι cap) (_ : z ∈ s) :
      packetOccupationCount (word z) ≤ cap := z.val.word_le_total.trans z.property
  have hi : Set.InjOn word ↑s :=
    varyingInletOpeningTag_word_injOn armed loaned u cap restTag i hrest tag k
  have hn : ‖grid.column r‖ = 1 := grid.orthonormal.1 r
  exact flightPacketField_numberGraph (x := x) (R := R) (ι := ι) (grid.column r) hn
    (seedSize (mass r) true + 3) cap (grid.zero r) P s word a hi hcut

end QG.Scalar.Records
