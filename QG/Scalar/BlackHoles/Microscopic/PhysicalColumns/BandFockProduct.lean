import QG.Scalar.BlackHoles.Records.Outgoing.TensorWaveCoherent
import QG.Canonical.BlackHoles.BodyPlacement

/-! The canonical tensor wave and inner product for an arbitrary measurable
momentum cut on the realized field. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open QG.Canonical QG.Canonical.BH.Driven QG.Scalar.Records QG.Scalar.Fields
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.BandFockProduct

open private outsideHilbert maskedCoherent maskedCoherent_val maskedCoherent_total
  frequencySplit_exists bandJoin_valid housingSectors housingSectors_expVec
  from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private waveCoordinate waveCoordinate_ae from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave

variable {c : Constants} (x : Realized c)

/-- Every occupied leg is in the specified physical momentum region. -/
def InRegion (V : Set Space3) (v : x.H.E) : Prop :=
  BodyPlacement.Supported x v (fun _ k _ => ∀ i, k i ∈ V)

theorem InRegion.mono {V W : Set Space3} {v : x.H.E} (hv : InRegion x V v)
    (h : V ⊆ W) : InRegion x W v :=
  fun n => (hv n).mono fun _ hk σ hn i => h (hk σ hn i)

variable {x} {V : Set Space3}

private abbrev split (hV : MeasurableSet V) :=
  (frequencySplit_exists (housingSectors x) hV).choose

private theorem onCoherent (hV : MeasurableSet V) (f g : ValidAmp) :
    (split (x := x) hV).pair (maskedCoherent (housingSectors x) V f)
      (maskedCoherent (housingSectors x) Vᶜ g) =
      x.F.expVec (Vᶜ.indicator (f : Amp) + V.indicator (g : Amp)) :=
  ((frequencySplit_exists (housingSectors x) hV).choose_spec f g).trans
    (housingSectors_expVec x (bandJoin_valid hV f g))

private def left (hV : MeasurableSet V) {v : x.H.E} (hv : InRegion x Vᶜ v) :
    (outsideHilbert (housingSectors x) V).E :=
  ⟨v, sharpOffBand_mem_of_wave (housingSectors x) hV hv⟩

private def right (hV : MeasurableSet V) {v : x.H.E} (hv : InRegion x V v) :
    (outsideHilbert (housingSectors x) Vᶜ).E :=
  left hV.compl (show InRegion x (Vᶜ)ᶜ v by rwa [compl_compl])

/-- The normalized Fock product on the same field, outside and inside the cut. -/
def join (hV : MeasurableSet V) {v w : x.H.E}
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w) : x.H.E :=
  (split hV).pair (left hV hv) (right hV hw)

theorem join_inner (hV : MeasurableSet V) {v w v' w' : x.H.E}
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w)
    (hv' : InRegion x Vᶜ v') (hw' : InRegion x V w') :
    ⟪join hV hv hw, join hV hv' hw'⟫_ℂ = ⟪v,v'⟫_ℂ * ⟪w,w'⟫_ℂ :=
  (split hV).inner (left hV hv) (right hV hw) (left hV hv') (right hV hw')

private theorem masked_left (hV : MeasurableSet V) (f : ValidAmp) :
    (maskedCoherent (housingSectors x) V f : x.H.E) =
      x.F.expVec (Vᶜ.indicator (f : Amp)) :=
  (maskedCoherent_val (housingSectors x) hV f).trans
    (housingSectors_expVec x (amplitude_offBand hV f.property))

private theorem masked_right (hV : MeasurableSet V) (f : ValidAmp) :
    (maskedCoherent (housingSectors x) Vᶜ f : x.H.E) =
      x.F.expVec (V.indicator (f : Amp)) := by
  rw [masked_left hV.compl, compl_compl]

private theorem masked_read (hV : MeasurableSet V) {v : x.H.E}
    (hv : InRegion x Vᶜ v) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec (Vᶜ.indicator f), v⟫_ℂ = ⟪x.F.expVec f, v⟫_ℂ := by
  rw [← housingSectors_expVec x (amplitude_offBand hV hf), ← housingSectors_expVec x hf]
  exact expVec_pair_eq_of_wave_outside (housingSectors x) (amplitude_offBand hV hf) hf
    (ae_of_all _ fun _ hk => indicator_of_mem (mem_compl hk) _) hv

theorem join_coherent (hV : MeasurableSet V) {v w : x.H.E}
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f, join hV hv hw⟫_ℂ =
      ⟪x.F.expVec f,v⟫_ℂ * ⟪x.F.expVec f,w⟫_ℂ := by
  let g : ValidAmp := ⟨f,hf⟩
  have he : Vᶜ.indicator f + V.indicator f = f := by
    funext k
    by_cases hk : k ∈ V <;> simp [hk]
  have hc := onCoherent (x := x) hV g g
  change _ = x.F.expVec (Vᶜ.indicator f + V.indicator f) at hc
  rw [he] at hc
  rw [← hc, join, (split hV).inner]
  change ⟪(maskedCoherent (housingSectors x) V g : x.H.E),v⟫_ℂ *
    ⟪(maskedCoherent (housingSectors x) Vᶜ g : x.H.E),w⟫_ℂ = _
  rw [hc, masked_left hV, masked_right hV]
  exact congrArg₂ (· * ·) (masked_read hV hv hf)
    (by simpa only [compl_compl] using
      masked_read hV.compl (show InRegion x (Vᶜ)ᶜ w by rwa [compl_compl]) hf)

theorem eq_of_coherent {v w : x.H.E}
    (h : ∀ f, Amplitude f → ⟪x.F.expVec f,v⟫_ℂ = ⟪x.F.expVec f,w⟫_ℂ) : v = w := by
  apply eqByTotal (housingSectors x).total
  rintro ⟨f,hf⟩
  simpa only [housingSectors_expVec x hf] using h f hf

private theorem split_wave (hV : MeasurableSet V)
    (a : (outsideHilbert (housingSectors x) V).E)
    (b : (outsideHilbert (housingSectors x) Vᶜ).E) (n : ℕ) :
    x.F.wave n ((split hV).pair a b) =ᵐ[volume]
      tensorWave (a : x.H.E) (b : x.H.E) n := by
  let S := housingSectors x
  let J := split (x := x) hV
  let L := maskedCoherent S V
  let R := maskedCoherent S Vᶜ
  have hc (f g : ValidAmp) :
      x.F.wave n (J.pair (L f) (R g)) =ᵐ[volume] tensorWave (L f : x.H.E) (R g : x.H.E) n := by
    rw [show J.pair (L f) (R g) = _ from onCoherent hV f g,
      show (L f : x.H.E) = _ from masked_left hV f,
      show (R g : x.H.E) = _ from masked_right hV g]
    have hg : Amplitude (V.indicator (g : Amp)) := by
      simpa only [compl_compl] using amplitude_offBand hV.compl g.property
    exact (x.F.exponential _ (bandJoin_valid hV f g) n).trans
      ((occupationTensorWave_coherent V (f : Amp) (g : Amp) n).symm ▸
        (tensorWave_expVec_ae x _ _ (amplitude_offBand hV f.property) hg n).symm)
  apply (ae_all_iff.mpr fun σ : Spins n => ?_).mono
  · intro k hk
    exact funext hk
  let A := waveCoordinate x ⟨n, σ⟩
  let T := tensorWaveL2 x n σ
  have hcoh (f g : ValidAmp) :
      A (J.pair (L f) (R g)) = T (L f : x.H.E) (R g : x.H.E) := by
    apply Lp.ext
    have he : (fun k => x.F.wave n (J.pair (L f) (R g)) k σ) =ᵐ[volume]
        fun k => tensorWave (L f : x.H.E) (R g : x.H.E) n k σ :=
      (hc f g).mono fun _ hk => congrFun hk σ
    exact (waveCoordinate_ae x ⟨n, σ⟩ _).trans
      (he.trans (tensorWaveL2_ae x n σ _ _).symm)
  have ha (u : (outsideHilbert S V).E) (g : ValidAmp) :
      A (J.pair u (R g)) = T u (R g : x.H.E) := by
    have he : A.comp (pairWith J (R g)) =
        (T.flip (R g : x.H.E)).comp (sharpOffBand S V).subtypeL := by
      apply onTotal (maskedCoherent_total S V)
      exact fun f => hcoh f g
    exact DFunLike.congr_fun he u
  have hb : A.comp (pairWith (swapLegs J) a) =
      (T a).comp (sharpOffBand S Vᶜ).subtypeL := by
    apply onTotal (maskedCoherent_total S Vᶜ)
    exact ha a
  have he : A (J.pair a b) = T (a : x.H.E) (b : x.H.E) := DFunLike.congr_fun hb b
  exact (waveCoordinate_ae x ⟨n, σ⟩ _).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (volume : Measure (Shell n)) =>
      (u : Shell n → ℂ)) he)).trans (tensorWaveL2_ae x n σ _ _))

theorem join_wave (hV : MeasurableSet V) {v w : x.H.E}
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w) (n : ℕ) :
    x.F.wave n (join hV hv hw) =ᵐ[volume] tensorWave v w n :=
  split_wave hV (left hV hv) (right hV hw) n

/-- A nonzero product coefficient comes from a nonzero coefficient in
each factor, with the two tuples partitioning the actual occupied slots. -/
def SplitTest (A B : ∀ n, Shell n → Spins n → Prop) (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  ∃ a b : ℕ, ∃ e : Fin a ⊕ Fin b ≃ Fin n,
    A a (k ∘ e ∘ Sum.inl) (σ ∘ e ∘ Sum.inl) ∧
    B b (k ∘ e ∘ Sum.inr) (σ ∘ e ∘ Sum.inr)

theorem join_support (hV : MeasurableSet V) {v w : x.H.E}
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w)
    {A B : ∀ n, Shell n → Spins n → Prop}
    (hA : BodyPlacement.Supported x v A) (hB : BodyPlacement.Supported x w B) :
    BodyPlacement.Supported x (join hV hv hw) (SplitTest A B) := by
  intro n
  have hparts (m : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
      ∀ᵐ k : Shell n ∂volume,
        let h : m.val + (n-m.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
        (∀ σ, x.F.wave m.val v (shellParts h π k).1 σ ≠ 0 → A _ (shellParts h π k).1 σ) ∧
        ∀ σ, x.F.wave (n-m.val) w (shellParts h π k).2 σ ≠ 0 → B _ (shellParts h π k).2 σ := by
    let h : m.val + (n-m.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
    let P := (shellParts_preserving h π).quasiMeasurePreserving
    exact (P.ae (Measure.quasiMeasurePreserving_fst.ae (hA m.val))).and
      (P.ae (Measure.quasiMeasurePreserving_snd.ae (hB (n-m.val))))
  filter_upwards [join_wave hV hv hw n, ae_all_iff.mpr fun m => ae_all_iff.mpr (hparts m)]
    with k hwave hparts σ hn
  rw [hwave] at hn
  unfold tensorWave at hn
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hs := right_ne_zero_of_mul hm
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  let e := (finSumFinEquiv (m := m.val) (n := n-m.val)).trans
    ((finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))).trans π)
  refine ⟨m.val, n-m.val, e, ?_, ?_⟩
  · simpa [e, shellParts, Function.comp_def] using (hparts m π).1 _ (left_ne_zero_of_mul hπ)
  · simpa [e, shellParts, Function.comp_def] using (hparts m π).2 _ (right_ne_zero_of_mul hπ)

end QG.Scalar.Microscopic.BandFockProduct
