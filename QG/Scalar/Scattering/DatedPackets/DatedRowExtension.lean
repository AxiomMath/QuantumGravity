import QG.Scalar.Scattering.DatedPackets.DatedAnnularDense
import QG.Scalar.Scattering.DatedPackets.DatedDominated
import QG.Scalar.Scattering.Clustering.DatedFirstColumn
import QG.Scalar.Scattering.DatedPackets.DatedRowLimit

/-! Extend a fixed-scale row formula from annular products to ordered labels. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Canonical
open private cartesian_packet_linear from QG.Scalar.Scattering.Products.OrderedPacketLinear
open private orderedLabels from QG.Scalar.Scattering.Products.OrderedDense

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n m : ℕ} {j : Fin n → MarkKind} {M ρ L r R : ℝ}

/-- The row of a scaled first flight extends to every ordered Cartesian label
in the same annulus and species as the product generators. -/
theorem DatedFlightColumns.scaledFirst_extend (C : DatedFlightColumns z S T j)
    (B : Op x.H) (P : DatedResidueMaps z j M ρ) (hF : x.F = S.fock c.hbar)
    (hL : 0 < L) (t : ℝ) (tensor : Bool) (F : Sector n → Sector m)
    (hrow : ∀ s, DatedRow r R (fun G q => F G q s))
    (hp : ∀ g : Fin n → Amp, (∀ i, Amplitude (g i)) → (∀ i, inBand r R (g i)) →
      (∀ i, if tensor then TensorOnly (g i) else ScalarOnly (g i)) →
      x.F.wave m (C.scaledFirst B P L t m (invariant c (productLabel g))) =ᵐ[volume]
        F (productLabel g))
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Set.Icc r R)
    (ht : ∀ᵐ k ∂volume, ∀ s, cartesian c u k s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) :
    x.F.wave m (C.scaledFirst B P L t m u) =ᵐ[volume] F (cartesian c u) := by
  rw [hF] at hp ⊢
  let A := C.scaledFirst B P L t m
  let Good (v : Sector n) := Ordered (cartesian c v) ∧ DatedBand r R (cartesian c v) ∧
    S.wave m (A v) =ᵐ[volume] F (cartesian c v)
  have hA (a : ℂ) {v w : Sector n} (hv : Ordered (cartesian c v))
      (hw : Ordered (cartesian c w)) : A (a • v + w) = a • A v + A w :=
    C.scaledFirst_linear B P hL t m hv hw a
  have hZero : Good 0 := by
    have hOrd := ordered_packet_zero c n
    have hCart : cartesian c (0 : Sector n) = 0 := by
      funext k s
      simp only [cartesian, Pi.zero_apply, zero_div]
    have hBand : DatedBand r R (0 : Sector n) :=
      ⟨fun _ => MemLp.zero', Eventually.of_forall fun k hk => (hk (Pi.zero_apply k)).elim⟩
    have hAZero : A 0 = 0 := by
      have hh := hA 1 hOrd hOrd
      simp only [one_smul, add_zero] at hh
      exact add_left_cancel (hh.symm.trans (add_zero _).symm)
    have hFZero : F 0 =ᵐ[volume] 0 := by
      have hh (s : Spins m) := (hrow s).linear hBand hBand 1
      filter_upwards [ae_all_iff.mpr hh] with q hq
      funext s
      have he := hq s
      simp only [one_smul, add_zero, one_mul] at he
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    exact ⟨hOrd, hCart.symm ▸ hBand, by
      rw [hCart, hAZero]
      exact (wave_zero S m).trans hFZero.symm⟩
  have hLinear (a : ℂ) {v w : Sector n} (hv : Good v) (hw : Good w) : Good (a • v + w) := by
    obtain ⟨hvo, hvb, hve⟩ := hv
    obtain ⟨hwo, hwb, hwe⟩ := hw
    have hOrd := ordered_packet_linear c hvo hwo a
    refine ⟨hOrd, ⟨hOrd.1, ?_⟩, ?_⟩
    · filter_upwards [hvb.band, hwb.band] with k hk hl hne i
      by_contra hi
      have hvZero : cartesian c v k = 0 := not_not.mp fun h => hi (hk h i)
      have hwZero : cartesian c w k = 0 := not_not.mp fun h => hi (hl h i)
      exact hne (by rw [cartesian_packet_linear, Pi.add_apply, Pi.smul_apply, hvZero, hwZero,
        smul_zero, add_zero])
    · rw [hA a hvo hwo, cartesian_packet_linear]
      have hWave := (S.wave_add m (a • A v) (A w)).trans
        ((S.wave_smul m a (A v)).add EventuallyEq.rfl)
      have hRow (s : Spins m) := (hrow s).linear hvb hwb a
      filter_upwards [hWave, hve, hwe, ae_all_iff.mpr hRow] with q hq hqv hqw hqr
      funext s
      simp only [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqv, hqw, hqr s]
  let Q := Submodule.span ℂ {v : Sector n | ∃ g : Fin n → Amp,
    (∀ i, Amplitude (g i)) ∧ (∀ i, inBand r R (g i)) ∧
    (∀ i, if tensor then TensorOnly (g i) else ScalarOnly (g i)) ∧
    v = invariant c (productLabel g)}
  have hSpan (v : Sector n) (hv : v ∈ Q) : Good v := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, hg, hBand, hSpecies, rfl⟩ := hv
      have hOrd := ordered_productPacket c hg
      have hCart := ae_cartesian_invariant c (productLabel g)
      refine ⟨hOrd, ⟨hOrd.1, ?_⟩, ?_⟩
      · have hLeg (i : Fin n) : ∀ᵐ k : Shell n ∂volume,
            ‖k i‖ ∉ Set.Icc r R → g i (k i) = 0 :=
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).ae
            (hBand i)
        filter_upwards [hCart, ae_all_iff.mpr hLeg] with k hk hLegs hne i
        by_contra hi
        apply hne
        rw [hk]
        funext s
        exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun (hLegs i hi) (s i))
      · refine (hp g hg hBand hSpecies).trans ?_
        have he (s : Spins m) := (hrow s).congr hCart.symm
        filter_upwards [ae_all_iff.mpr he] with q hq
        exact funext hq
    | zero => exact hZero
    | add v w _ _ hv hw => simpa only [one_smul] using hLinear 1 hv hw
    | smul a v _ hv => simpa only [add_zero] using hLinear a hv hZero
  obtain ⟨v, hv, hSum⟩ := datedAnnular_dense tensor hu hs ht
  have hGood (l : ℕ) := hSpan (v l) (hv l)
  have hOrdered (l : ℕ) : Ordered (cartesian c (v l)) := (hGood l).1
  obtain ⟨K, hBound⟩ := C.scaledFirst_bound B P hL t m
  have hError : Summable (fun l => ‖A u - A (v l)‖) := by
    apply (hSum.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro l
    have hOrdDiff : Ordered (cartesian c (u - v l)) :=
      (orderedLabels c n).sub_mem hu (hOrdered l)
    have hDiff := hA 1 hOrdDiff (hOrdered l)
    simp only [one_smul, sub_add_cancel] at hDiff
    rw [← eq_sub_of_add_eq hDiff.symm]
    exact hBound _ hOrdDiff
  have hInput : DatedLimitData (fun l => cartesian c (v l)) (cartesian c u) :=
    datedDominated_sector hu hOrdered hSum
  have hOutput (s : Spins m) := (hrow s).limit (fun l => (hGood l).2.1) hInput
  change S.wave m (A u) =ᵐ[volume] F (cartesian c u)
  filter_upwards [datedDominated_wave S m hError, ae_all_iff.mpr hOutput,
    ae_all_iff.mpr (fun l => (hGood l).2.2)] with q hWave hRow hEq
  funext s
  exact tendsto_nhds_unique (hWave s) ((hRow s).congr fun l => (congrFun (hEq l) s).symm)

end QG.Scalar.Scattering
