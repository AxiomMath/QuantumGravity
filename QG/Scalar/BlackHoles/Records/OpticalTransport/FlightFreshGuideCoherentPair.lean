import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideProduct

/-! Coherent tests of the native simultaneous guide packet product. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.OldExchange

theorem freshGuideProduct_pair {I : Set ℕ} {n : ℕ} (h : Packet) (a : Fin n → Packet)
    (hh : MemLp h 2 (modes I)) (ha : ∀ i, MemLp (a i) 2 (modes I)) :
    sectorPair I (fun p => ∏ i, h (p i)) (freshGuideProduct a) =
      (n.factorial : ℂ) * ∏ i, pair I h (a i) := by
  let : SigmaFinite (modes I) := by unfold modes; infer_instance
  have hc : MemLp (fun y => conj (h y)) 2 (modes I) := hh.star
  have hi (σ : Equiv.Perm (Fin n)) : Integrable
      (fun p : QG.Canonical.OldExchange.Sector n => ∏ i, conj (h (p i)) * a (σ i) (p i))
      (momenta I n) :=
    Integrable.fintype_prod (μ := fun _ : Fin n => modes I) fun i => hc.integrable_mul (ha (σ i))
  unfold sectorPair freshGuideProduct
  simp_rw [map_prod, Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [integral_finsetSum _ fun σ _ => hi σ]
  have hf (σ : Equiv.Perm (Fin n)) :
      (∫ p : QG.Canonical.OldExchange.Sector n, ∏ i, conj (h (p i)) * a (σ i) (p i) ∂momenta I n) =
        ∏ i, pair I h (a i) := by
    exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin n => modes I)
      (fun i p => conj (h p) * a (σ i) p)).trans (Equiv.prod_comp σ fun i => pair I h (a i))
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

theorem freshGuideProduct_normalization (n : ℕ) {M : ℝ} (hM : 0 < M) :
    (Real.sqrt n.factorial : ℂ)⁻¹ * (Real.sqrt (n.factorial * M) : ℂ)⁻¹ * n.factorial =
      (Real.sqrt M : ℂ)⁻¹ := by
  have h₁ : (Real.sqrt n.factorial : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h₂ : (Real.sqrt M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  have hsq : (Real.sqrt n.factorial : ℂ) * (Real.sqrt n.factorial : ℂ) = n.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  conv_lhs => rhs; rw [← hsq]
  field_simp

/-- Coherent testing only uses the literal symmetrized sector and the
factorial weight of its mode labels. -/
theorem freshGuide_coherentPair_of_product {A : Guides U oldModes oldCount}
    {w : FlightGuideWord t} (B : FlightFreshGuideWave A w)
    (a : Fin w.totalDegree → Packet) (hL2 : ∀ i, MemLp (a i) 2 (modes (range A.freshLine)))
    {M : ℝ} (hM : 0 < M)
    (hwave : B.wave = (Real.sqrt (w.totalDegree.factorial * M) : ℂ)⁻¹ • freshGuideProduct a)
    (h : Packet) (hh : MemLp h 2 (modes (range A.freshLine))) :
    ⟪A.freshFock.exponential h,B.fresh⟫_ℂ =
      (∏ i, pair (range A.freshLine) h (a i)) / Real.sqrt M := by
  let I := range A.freshLine
  let n := w.totalDegree
  let Q := A.freshFock
  let v := Q.exponential h
  change ⟪v,B.fresh⟫_ℂ = (∏ i, pair I h (a i)) / Real.sqrt M
  rw [← (Q.inner v B.fresh).tsum_eq, tsum_eq_single n]
  · have hc :
        sectorPair I (Q.wave n v) (Q.wave n B.fresh) =
          sectorPair I (fun p => (∏ i, h (p i)) / Real.sqrt n.factorial) B.wave := by
      apply integral_congr_ae
      filter_upwards [Q.coherent h hh n, B.fresh_wave] with p hp hw
      rw [hp, hw]
    rw [hc]
    have he :
        sectorPair I (fun p => (∏ i, h (p i)) / Real.sqrt n.factorial) B.wave =
          (Real.sqrt n.factorial : ℂ)⁻¹ * (Real.sqrt (n.factorial * M) : ℂ)⁻¹ *
          sectorPair I (fun p => ∏ i, h (p i)) (freshGuideProduct a) := by
      unfold sectorPair
      simp only [hwave, Pi.smul_apply, smul_eq_mul,
        div_eq_mul_inv, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        simp only [map_mul, map_inv₀, Complex.conj_ofReal]
        ring
    rw [he, freshGuideProduct_pair h a hh hL2, ← mul_assoc,
      freshGuideProduct_normalization n hM, div_eq_mul_inv, mul_comm]
  · intro j hj
    apply integral_eq_zero_of_ae
    filter_upwards [B.fresh_wave_off j hj] with p hp
    rw [hp, Pi.zero_apply, mul_zero]

/-- A coherent probe evaluates the packet row as the product of all
single-particle pairings divided by its occupation factorials. -/
theorem flightFreshGuideProduct_coherentPair (A : Guides U oldModes oldCount)
    (active tail : t.Port → Wave) (w : FlightGuideWord t)
    (hm : ∀ i, Measurable (freshGuidePacket A active tail w i))
    (hL2 : ∀ i, MemLp (freshGuidePacket A active tail w i) 2 (modes (range A.freshLine)))
    (h : Packet) (hh : MemLp h 2 (modes (range A.freshLine))) :
    let B := flightFreshGuideProductWave A active tail w hm hL2
    ⟪A.freshFock.exponential h,B.fresh⟫_ℂ =
      (∏ i, pair (range A.freshLine) h (freshGuidePacket A active tail w i)) /
        Real.sqrt (∏ u, (((w u).1.factorial * (w u).2.factorial : ℕ) : ℝ)) := by
  exact freshGuide_coherentPair_of_product _ _ hL2 (by positivity) rfl h hh

def freshGuidePortPair (A : Guides U oldModes oldCount) (h : Packet) (u : t.Port) (f : Wave) : ℂ :=
  pair (range A.freshLine) h (insertLine (A.freshLine u) f)

def freshGuideCoherentCoeff (A : Guides U oldModes oldCount) (h : Packet)
    (active tail : t.Port → Wave) (w : FlightGuideWord t) : ℂ :=
  ∏ u, (freshGuidePortPair A h u (active u) ^ (w u).1 / Real.sqrt (w u).1.factorial) *
    (freshGuidePortPair A h u (tail u) ^ (w u).2 / Real.sqrt (w u).2.factorial)

private theorem freshGuidePacket_pair_prod (A : Guides U oldModes oldCount) (h : Packet)
    (active tail : t.Port → Wave) (w : FlightGuideWord t) :
    (∏ i, pair (range A.freshLine) h (freshGuidePacket A active tail w i)) =
      ∏ u, freshGuidePortPair A h u (active u) ^ (w u).1 *
        freshGuidePortPair A h u (tail u) ^ (w u).2 := by
  let f := fun j : w.Slots =>
    freshGuidePortPair A h j.1 (if j.2.val < (w j.1).1 then active j.1 else tail j.1)
  calc
    _ = ∏ j, f j := Equiv.prod_comp w.slotEquiv f
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro u _
      dsimp only [f]
      let g := fun y : Fin ((w u).1 + (w u).2) =>
        freshGuidePortPair A h u (if y.val < (w u).1 then active u else tail u)
      change (∏ y, g y) = _
      rw [Fin.prod_univ_add g]
      have hle (i : Fin (w u).2) : ¬ (Fin.natAdd (w u).1 i).val < (w u).1 := by simp
      simp only [g, Fin.val_castAdd, Fin.is_lt, ite_true, hle, ite_false, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]

/-- One active-mode replacement changes a coherent probe by precisely
the corresponding exponential generating coefficient. -/
theorem freshGuideCoherentCoeff_fill (A : Guides U oldModes oldCount) (h : Packet)
    (active tail : t.Port → Wave) (u : t.Port) (off : FlightOffGuideWord u) (n l : ℕ) :
    freshGuideCoherentCoeff A h active tail (off.fill (n,l)) =
      (freshGuidePortPair A h u (active u) ^ n / Real.sqrt n.factorial) *
        freshGuideCoherentCoeff A h active tail (off.fill (0,l)) := by
  unfold freshGuideCoherentCoeff
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ← Finset.mul_prod_erase _
    (fun v => (freshGuidePortPair A h v (active v) ^ ((off.fill (0,l)) v).1 /
      Real.sqrt ((off.fill (0,l)) v).1.factorial) *
      (freshGuidePortPair A h v (tail v) ^ ((off.fill (0,l)) v).2 /
        Real.sqrt ((off.fill (0,l)) v).2.factorial)) (Finset.mem_univ u)]
  simp only [FlightOffGuideWord.fill_at, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, div_one, one_mul]
  rw [mul_assoc]
  congr 1
  apply congrArg (fun p : ℂ => (freshGuidePortPair A h u (tail u) ^ l / Real.sqrt l.factorial) * p)
  apply Finset.prod_congr rfl
  intro v hv
  have hne := (Finset.mem_erase.mp hv).1
  simp only [FlightOffGuideWord.fill, dite_eq_right hne]

theorem flightFreshGuideProduct_coherentPair_eq_coeff (A : Guides U oldModes oldCount)
    (active tail : t.Port → Wave) (w : FlightGuideWord t)
    (hm : ∀ i, Measurable (freshGuidePacket A active tail w i))
    (hL2 : ∀ i, MemLp (freshGuidePacket A active tail w i) 2 (modes (range A.freshLine)))
    (h : Packet) (hh : MemLp h 2 (modes (range A.freshLine))) :
    ⟪A.freshFock.exponential h,(flightFreshGuideProductWave A active tail w hm hL2).fresh⟫_ℂ =
      freshGuideCoherentCoeff A h active tail w := by
  rw [flightFreshGuideProduct_coherentPair A active tail w hm hL2 h hh, freshGuidePacket_pair_prod]
  unfold freshGuideCoherentCoeff
  have hsqrt : (Real.sqrt (∏ u, (((w u).1.factorial * (w u).2.factorial : ℕ) : ℝ)) : ℂ) =
      ∏ u, (Real.sqrt (w u).1.factorial : ℂ) * Real.sqrt (w u).2.factorial := by
    rw [Real.sqrt_prod _ (fun _ _ => by positivity), Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro u _
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  rw [hsqrt, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro u _
  rw [div_mul_div_comm]


end QG.Scalar.Records
