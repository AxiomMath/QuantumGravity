import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainCylinder

/-! Exact Weyl matrix elements of the original occupation fibres after the
passive train exchange, obtained from its action on exponential vectors. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology
open QG.ScalarModel QG.Oscillator QG.Boson QG.Recognition QG.Witness QG.Canonical.TrainTransfer

namespace QG.Scalar.Records

open RetainedTrain
open QG.Scalar.Binding.ReceiptFreeCharge (coordinates coordinates_pair)
open private retainedTrainMemoryBasis from QG.Scalar.BlackHoles.Records.Release.ReleasedTrainCylinder
open private mapFibreEquiv from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtWickReadings
open private mapped_total from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOrdinaryExchange

variable {c : Constants} {x : Realized c} {m n : ℕ} {packet : Fin m → Amp}

/-- The original field column read in one memory occupation after the
installed passive exchange with its memory initially in vacuum. -/
def retainedTrainExchangeFibre (reset : Reset x packet) (i : Fin m → ℕ) : Op x.H :=
  (lp.evalCLM ℂ (fun _ : Fin m → ℕ => x.H.E) 2 i).comp
    ((retainedTrainOrdinaryCoordinates reset).toLinearIsometry.toContinuousLinearMap.comp
      (reset.exchange.toLinearIsometry.toContinuousLinearMap.comp (pairWith reset.split (reset.basis 0))))

theorem retainedTrainExchangeFibre_apply (reset : Reset x packet) (i : Fin m → ℕ) (u : x.H.E) :
    retainedTrainExchangeFibre reset i u =
      retainedTrainOrdinaryCoordinates reset (reset.exchange (reset.split.pair u (reset.basis 0))) i :=
  rfl

private theorem retainedTrain_coordinates_pair (reset : Reset x packet) (u : x.H.E)
    (v : reset.memory.E) (i : Fin m → ℕ) :
    retainedTrainOrdinaryCoordinates reset (reset.split.pair u v) i =
      ⟪reset.basis i, v⟫_ℂ • x.J.symm u := by
  change x.J.symm (coordinates reset.split (retainedTrainMemoryBasis reset) (reset.split.pair u v) i) = _
  rw [coordinates_pair, map_smul]
  congr 1
  simp only [retainedTrainMemoryBasis, HilbertBasis.coe_mk]

private theorem retainedTrain_ready_coherent (reset : Reset x packet) :
    reset.coherent 0 = reset.basis 0 := by
  apply (retainedTrainMemoryBasis reset).repr.injective
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  simp only [retainedTrainMemoryBasis, HilbertBasis.coe_mk]
  rw [reset.coefficients, reset.unit]
  by_cases hi : i = 0
  · subst i
    simp
  · obtain ⟨j, hj⟩ : ∃ j, i j ≠ 0 := by
      by_contra! h
      exact hi (funext h)
    rw [ite_eq_right hi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])

/-- Remove the finite train amplitudes from the physical one-particle wave. -/
def retainedTrainExchangeRemainder (packet : Fin m → Amp) (f : Amp) : Amp :=
  f + ∑ j, (-(pairAmp (packet j) f)) • packet j

/-- The exact coherent coefficient of the original occupation. -/
def retainedTrainExchangeCoefficient (packet : Fin m → Amp) (i : Fin m → ℕ) (f : Amp) : ℂ :=
  ∏ j, pairAmp (packet j) f ^ i j / Real.sqrt (i j).factorial

/-- Coherent inputs identify every occupation fibre, including the field
spectator and the phase of the occupation coefficient. -/
theorem retainedTrainExchangeFibre_coherent (reset : Reset x packet) (i : Fin m → ℕ)
    {f : Amp} (hf : Amplitude f) :
    retainedTrainExchangeFibre reset i (x.J (x.F.expVec f)) =
      retainedTrainExchangeCoefficient packet i f • x.F.expVec (retainedTrainExchangeRemainder packet f) := by
  rw [retainedTrainExchangeFibre_apply, ← retainedTrain_ready_coherent reset]
  have h := reset.passive f hf 0
  simp only [Pi.zero_apply, zero_sub] at h
  rw [h, retainedTrain_coordinates_pair, LinearIsometryEquiv.symm_apply_apply, reset.coefficients]
  rfl

/-- The off-diagonal field-test kernel for two original coherent
amplitudes, in the same occupation fibre. -/
def retainedTrainExchangeKernel (packet : Fin m → Amp) (i : Fin m → ℕ)
    (iTest : Op x.H) (f g : Amp) : ℂ :=
  conj (retainedTrainExchangeCoefficient packet i f) *
    retainedTrainExchangeCoefficient packet i g *
    ⟪x.F.expVec (retainedTrainExchangeRemainder packet f),
      iTest (x.F.expVec (retainedTrainExchangeRemainder packet g))⟫_ℂ

/-- The coherent kernel is the exact matrix element of the original field
test compressed to the given reached occupation fibre. -/
theorem retainedTrainExchangeFibre_kernel (reset : Reset x packet) (i : Fin m → ℕ)
    (T : Op x.H) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪retainedTrainExchangeFibre reset i (x.J (x.F.expVec f)),
      T (retainedTrainExchangeFibre reset i (x.J (x.F.expVec g)))⟫_ℂ =
      retainedTrainExchangeKernel packet i T f g := by
  rw [retainedTrainExchangeFibre_coherent reset i hf, retainedTrainExchangeFibre_coherent reset i hg,
    map_smul, inner_smul_right, inner_smul_left, retainedTrainExchangeKernel, mul_left_comm]
  ring

private theorem retainedTrainRemainder_amplitude
    (hPacket : ∀ j, Amplitude (packet j)) {f : Amp} (hf : Amplitude f) :
    Amplitude (retainedTrainExchangeRemainder packet f) := by
  apply amplitude_add hf
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact amplitude_add (amplitude_smul _ (hPacket j)) ih

/-- On the physical exponential family the kernel of a position Weyl
is an explicit exponential in the two surviving field amplitudes. -/
theorem retainedTrainExchangeKernel_weyl (S : Sectors x.H) (b : WhiteBasis)
    (hExp : ∀ f, Amplitude f → S.expVec f = x.F.expVec f)
    (hPacket : ∀ j, Amplitude (packet j)) (i : Fin m → ℕ) (a : Fin n → ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let A := configuration (Boson.assemble b a)
    let f₀ := retainedTrainExchangeRemainder packet f
    let g₀ := retainedTrainExchangeRemainder packet g
    retainedTrainExchangeKernel packet i (unitaryOp (S.M (Boson.assemble b a))) f g =
      conj (retainedTrainExchangeCoefficient packet i f) * retainedTrainExchangeCoefficient packet i g *
        (shiftCoeff A g₀ * Complex.exp (pairAmp f₀ (A + g₀))) := by
  intro A f₀ g₀
  have hf₀ : Amplitude f₀ := retainedTrainRemainder_amplitude hPacket hf
  have hg₀ : Amplitude g₀ := retainedTrainRemainder_amplitude hPacket hg
  change conj (retainedTrainExchangeCoefficient packet i f) * retainedTrainExchangeCoefficient packet i g *
    ⟪x.F.expVec f₀, S.displacement A (x.F.expVec g₀)⟫_ℂ = _
  rw [← hExp f₀ hf₀, ← hExp g₀ hg₀, S.ordinary (config_valid _) hg₀, inner_smul_right,
    S.coherent_pair hf₀ (amplitude_add (config_valid _) hg₀)]

/-- Exact finite sums on the coherent span keep all cross terms between
the input amplitudes on the given memory occupation. -/
theorem retainedTrainExchangeFibre_sum_kernel {k l : ℕ} (reset : Reset x packet) (i : Fin m → ℕ)
    (T : Op x.H) (f : Fin k → ValidAmp) (g : Fin l → ValidAmp) (a : Fin k → ℂ) (d : Fin l → ℂ) :
    ⟪retainedTrainExchangeFibre reset i (∑ j, a j • x.J (x.F.expVec (f j).val)),
      T (retainedTrainExchangeFibre reset i (∑ q, d q • x.J (x.F.expVec (g q).val)))⟫_ℂ =
      ∑ j, ∑ q, conj (a j) * d q * retainedTrainExchangeKernel packet i T (f j).val (g q).val := by
  simp only [map_sum, map_smul, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_right, inner_smul_left, retainedTrainExchangeFibre_kernel reset i T
    (f j).property (g q).property]
  ring

/-- Every physical field column is the norm limit of finite sums of its
original exponential vectors. -/
theorem retainedTrain_exists_coherent_approximation (v : x.H.E) :
    ∃ (k : ℕ → ℕ) (f : ∀ q, Fin (k q) → ValidAmp) (d : ∀ q, Fin (k q) → ℂ),
      Tendsto (fun q => ∑ j, d q j • x.J (x.F.expVec (f q j).val)) atTop (𝓝 v) := by
  let g := fun f : ValidAmp => x.J (x.F.expVec f.val)
  have hRaw : Total (fun f : ValidAmp => x.F.expVec f.val) :=
    (totalSpan _).mpr ((coherent_range x.F.expVec).symm ▸ x.F.total)
  have hg : Total g := mapped_total x.J hRaw
  have hv : v ∈ closure (Submodule.span ℂ (Set.range g) : Set x.H.E) :=
    ((totalSpan g).mp hg) v
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  choose d hd using fun q => Finsupp.mem_span_range_iff_exists_finsupp.mp (hu q)
  let k := fun q => (d q).support.card
  let e (q : ℕ) : Fin (k q) ≃ ↥(d q).support := (d q).support.equivFin.symm
  refine ⟨k, fun q j => (e q j).val, fun q j => d q (e q j).val, ?_⟩
  apply hlim.congr
  intro q
  change u q = ∑ j, d q (e q j).val • g (e q j).val
  rw [← hd q, Finsupp.sum, ← Finset.sum_coe_sort]
  exact ((e q).sum_comp (fun j => d q j.val • g j.val)).symm

/-- The exact diagonal Weyl read of the finite physical release section
is the limit of the explicit coherent kernels of any strongly convergent
coherent expansion of the actual inverse-phase input. -/
theorem retainedTrainReachedWeyl_tendsto (reset : Reset x packet) (Γ : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (u : x.H.E) (i : Fin m → ℕ) (a : Fin n → ℝ)
    (k : ℕ → ℕ) (f : ∀ q, Fin (k q) → ValidAmp) (d : ∀ q, Fin (k q) → ℂ)
    (h : Tendsto (fun q => ∑ j, d q j • x.J (x.F.expVec (f q j).val)) atTop
      (𝓝 ((trainPhaseCylinder x Γ packet S b n).symm u))) :
    let T := unitaryOp (S.M (Boson.assemble b a))
    let w := reset.exchange
      (reset.split.pair ((trainPhaseCylinder x Γ packet S b n).symm u) (reset.basis 0))
    let v := retainedTrainOrdinaryCoordinates reset w i
    Tendsto (fun q => ∑ j, ∑ p, conj (d q j) * d q p *
      retainedTrainExchangeKernel packet i T (f q j).val (f q p).val) atTop
      (𝓝 ⟪v, T v⟫_ℂ) := by
  intro T w v
  have hF := ((retainedTrainExchangeFibre reset i).continuous.tendsto _).comp h
  have hW := (T.continuous.tendsto _).comp hF
  have hWeyl := hF.inner (𝕜 := ℂ) hW
  rw [retainedTrainExchangeFibre_apply] at hWeyl
  exact hWeyl.congr fun q => retainedTrainExchangeFibre_sum_kernel reset i T
    (f q) (f q) (d q) (d q)

/-- A reference chart identified by these explicit coherent kernel
limits reads the same law on every original memory occupation. -/
theorem retainedTrain_twoCylinder_laws_of_kernel_limits (reset : Reset x packet) (Γ : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (gIn : SchwartzMap (Coord n) ℂ)
    (gReached : (Fin m → ℕ) → SchwartzMap (Coord n) ℂ)
    (k : ℕ → ℕ) (f : ∀ q, Fin (k q) → ValidAmp) (d : ∀ q, Fin (k q) → ℂ) :
    let u := x.J (ordinaryReceiptSchwartzChart S b gIn)
    let phase := trainPhaseCylinder x Γ packet S b n
    let reached := reset.exchange (reset.split.pair (phase.symm u) (reset.basis 0))
    Tendsto (fun q => ∑ j, d q j • x.J (x.F.expVec (f q j).val)) atTop (𝓝 (phase.symm u)) →
    (∀ i (a : Fin n → ℝ), Tendsto (fun q => ∑ j, ∑ p, conj (d q j) * d q p *
      retainedTrainExchangeKernel packet i (unitaryOp (S.M (Boson.assemble b a)))
        (f q j).val (f q p).val) atTop (𝓝 (receiptChartCharacteristic (gReached i) a))) →
    (retainedTrainCylinder reset S b n).law (reset.split.pair u (reset.basis 0)) =
      receiptSchwartzChartLaw gIn ∧
    (retainedTrainCylinder reset S b n).law reached =
      Measure.sum (fun i => receiptSchwartzChartLaw (gReached i)) := by
  intro u phase reached h hChar
  apply retainedTrain_twoCylinder_laws reset Γ S b gIn gReached
  intro i a
  exact tendsto_nhds_unique (retainedTrainReachedWeyl_tendsto reset Γ S b u i a k f d h) (hChar i a)

end QG.Scalar.Records
