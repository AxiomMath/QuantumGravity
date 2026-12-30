import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentBlocks
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

/-! The coherent pairing of an attached wave at one filling count. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedCoherentAssembly

open MovingBlockSymmetrization (Block Counts AdmissibleOccupations OccupationCoefficients
  attachOccupations attachOccupations_wave occupationSector)
open OccupiedCoherentBlocks (residual sectorInner_assemble)
open private piece piece_valid from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

private theorem sectorInner_sum_right {I : Type*} [Fintype I] {N : ℕ}
    (u : Sector N) (v : I → Sector N)
    (hu : ∀ σ, MemLp (fun k => u k σ) 2 volume)
    (hv : ∀ i σ, MemLp (fun k => v i k σ) 2 volume) :
    sectorInner u (∑ i, v i) = ∑ i, sectorInner u (v i) := by
  simp only [sectorInner, Finset.sum_apply, Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => QG.Boson.sector_integrable hu (hv i))]
  exact integral_congr_ae (Eventually.of_forall fun _ => Finset.sum_comm)

/-- The fixed filling count leaves the travelling coherent pairing times the
hard and filling coherent pairing. -/
theorem inner_attachOccupations {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) {h L : ℕ}
    {band : Block → Set Space3} (hb : Pairwise fun i j => Disjoint (band i) (band j))
    {g : OccupationCoefficients h} (hg : AdmissibleOccupations band g) (w : H.E)
    (d : ∀ l, Shell h × Shell l → Spins l → ℂ)
    (hd : ∀ l, l ≠ L → ∀ q r, d l q r = 0)
    (hprod : ∀ n l, ∀ᵐ q : Shell n × Shell h × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
        ∀ t : Spins n, ∀ r : Spins l, g n l q t r = F.wave n w q.1 t * d l q.2 r)
    (f : Amp) (hf : Amplitude f) :
    ⟪F.expVec f, attachOccupations F hb hg⟫_ℂ = ⟪F.expVec f, w⟫_ℂ * residual f (d L) := by
  let fullPairing (N : ℕ) := sectorInner (exponentialSector f N) (occupationSector g N)
  let travelPairing (n : ℕ) := sectorInner (exponentialSector f n) (F.wave n w)
  have hpiece (N : ℕ) (q : Counts h N) :
      sectorInner (exponentialSector f N) (piece g q) =
        travelPairing q.val.1 * residual f (d q.val.2) := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact sectorInner_assemble f hf (F.wave n w) (d l) (g n l) (hg.blocks n l).ordered (hprod n l)
  have hsum (N : ℕ) : fullPairing N = ∑ q : Counts h N, travelPairing q.val.1 * residual f (d q.val.2) := by
    change sectorInner (exponentialSector f N) (∑ q : Counts h N, piece g q) = _
    rw [sectorInner_sum_right _ _ (QG.Boson.exponential_valid hf N).1 (fun q => (piece_valid hg q).1)]
    exact Finset.sum_congr rfl fun q _ => hpiece N q
  have hzero (l : ℕ) (hl : l ≠ L) : residual f (d l) = 0 := by
    simp [OccupiedCoherentBlocks.residual, hd l hl]
  have hhead (N : ℕ) (hN : N < h + L) : fullPairing N = 0 := by
    rw [hsum]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hl : q.val.2 ≠ L := by
      have htotal := q.property
      omega
    rw [hzero _ hl, mul_zero]
  have htail (n : ℕ) : fullPairing (n + (h + L)) = travelPairing n * residual f (d L) := by
    rw [hsum, Finset.sum_eq_single (Counts.original h n L)]
    · rfl
    · intro q _ hq
      have hl : q.val.2 ≠ L := by
        intro he
        apply hq
        apply Counts.ext_travel
        change q.val.1 = n
        have htotal := q.property
        omega
      rw [hzero _ hl, mul_zero]
    · simp
  have hfull : HasSum fullPairing ⟪F.expVec f, attachOccupations F hb hg⟫_ℂ :=
    (F.inner (F.expVec f) (attachOccupations F hb hg)).congr_fun fun N =>
      (QG.Boson.sectorInner_congr (F.exponential f hf N) (attachOccupations_wave F hb hg N)).symm
  have htravel : HasSum travelPairing ⟪F.expVec f, w⟫_ℂ :=
    (F.inner (F.expVec f) w).congr_fun fun n =>
      (QG.Boson.sectorInner_congr (F.exponential f hf n) EventuallyEq.rfl).symm
  have hprefix : (∑ N ∈ Finset.range (h + L), fullPairing N) = 0 :=
    Finset.sum_eq_zero fun N hN => hhead N (Finset.mem_range.mp hN)
  have hshift : HasSum (fun n => fullPairing (n + (h + L)))
      ⟪F.expVec f, attachOccupations F hb hg⟫_ℂ := by
    apply (hasSum_nat_add_iff (f := fullPairing) (h + L)).mpr
    simpa only [hprefix, add_zero] using hfull
  exact hshift.unique ((htravel.mul_right (residual f (d L))).congr_fun htail)

end QG.Scalar.Binding.OccupiedCoherentAssembly
