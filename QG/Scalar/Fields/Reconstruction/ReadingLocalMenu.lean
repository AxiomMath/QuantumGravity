import QG.Scalar.Fields.Reconstruction.FiniteReadingSmooth

/-! Finite interpolation menus assembled from compact local coordinate carriers. -/

noncomputable section
open Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel

private theorem compact_graph_local_carrier {P E : Type*} [MetricSpace P] [MetricSpace E]
    {Q : Set E} (hQ : IsCompact Q) {S V : Set (P × E)} (hS : IsCompact S)
    (hSQ : ∀ z ∈ S, z.2 ∈ interior Q) (hV : IsOpen V) (hSV : S ⊆ V) (p : P) :
    ∃ (W : Set P) (C U : Set E), IsOpen W ∧ p ∈ W ∧ IsCompact C ∧ C ⊆ Q ∧
      IsOpen U ∧ C ⊆ U ∧ W ×ˢ U ⊆ V ∧
      ∀ q ∈ W, ∀ u, (q, u) ∈ S → u ∈ interior C := by
  let fiber : Set E := Prod.snd '' (S ∩ Prod.fst ⁻¹' {p})
  have hfiber : IsCompact fiber :=
    (hS.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  let O : Set E := interior Q ∩ (fun u => (p, u)) ⁻¹' V
  have hO : IsOpen O := isOpen_interior.inter (hV.preimage (continuous_const.prodMk continuous_id))
  have hfiberO : fiber ⊆ O := by
    rintro u ⟨⟨q, v⟩, ⟨hz, hq⟩, rfl⟩
    change q ∈ ({p} : Set P) at hq
    have heq := Set.mem_singleton_iff.mp hq
    subst q
    exact ⟨hSQ _ hz, hSV hz⟩
  obtain ⟨δ, hδ, hthick⟩ := hfiber.exists_thickening_subset_open hO hfiberO
  let C := Metric.cthickening (δ / 2) fiber
  have hCO : C ⊆ O := (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hthick
  have hCQ : C ⊆ Q := hCO.trans (inter_subset_left.trans interior_subset)
  have hC : IsCompact C := hQ.of_isClosed_subset Metric.isClosed_cthickening hCQ
  have hfiberC : fiber ⊆ interior C := (Metric.self_subset_thickening (half_pos hδ) _).trans
    (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  have hrectangle : ({p} : Set P) ×ˢ C ⊆ V := by
    rintro ⟨q, u⟩ ⟨hq, hu⟩
    change q ∈ ({p} : Set P) at hq
    have heq := Set.mem_singleton_iff.mp hq
    subst q
    exact (hCO hu).2
  obtain ⟨W, U, hW, hU, hpW, hCU, hWU⟩ := generalized_tube_lemma isCompact_singleton hC hV hrectangle
  let bad := Prod.fst '' (S \ (Prod.snd ⁻¹' interior C))
  have hbad : IsClosed bad := ((hS.diff (isOpen_interior.preimage continuous_snd)).image continuous_fst).isClosed
  have hpbad : p ∉ bad := by
    rintro ⟨⟨q, u⟩, ⟨hqu, hu⟩, rfl⟩
    exact hu (hfiberC ⟨(q, u), ⟨hqu, mem_singleton q⟩, rfl⟩)
  refine ⟨W ∩ badᶜ, C, U, hW.inter hbad.isOpen_compl, ⟨hpW (mem_singleton p), hpbad⟩,
    hC, hCQ, hU, hCU, ?_, ?_⟩
  · exact fun _ hz => hWU ⟨hz.1.1, hz.2⟩
  · intro q hq u hqu
    by_contra hu
    exact hq.2 ⟨(q, u), ⟨hqu, hu⟩, rfl⟩

/-- A compact graph in an open regularity domain has finitely many compact centre patches,
    each with a common compact coordinate carrier containing all graph fibres in its interior. -/
theorem compact_graph_reading_cover {P E : Type*} [MetricSpace P] [MetricSpace E]
    {K : Set P} (hK : IsCompact K) {Q : Set E} (hQ : IsCompact Q)
    {S V : Set (P × E)} (hS : IsCompact S) (hSQ : S ⊆ K ×ˢ interior Q)
    (hV : IsOpen V) (hSV : S ⊆ V) :
    ∃ (J : Finset K) (patch : K → Set P) (carrier domain : K → Set E),
      (∀ p ∈ K, ∃ j ∈ J, p ∈ patch j) ∧
      ∀ j ∈ J, j.val ∈ patch j ∧ IsCompact (patch j) ∧ patch j ⊆ K ∧ IsCompact (carrier j) ∧ carrier j ⊆ Q ∧
        IsOpen (domain j) ∧ carrier j ⊆ domain j ∧ patch j ×ˢ domain j ⊆ V ∧
        ∀ p ∈ patch j, ∀ u, (p, u) ∈ S → u ∈ interior (carrier j) := by
  classical
  have hlocal (p : K) : ∃ (ε : ℝ) (C U : Set E), 0 < ε ∧ IsCompact C ∧ C ⊆ Q ∧
      IsOpen U ∧ C ⊆ U ∧ Metric.closedBall p.val ε ×ˢ U ⊆ V ∧
      ∀ q ∈ Metric.closedBall p.val ε, ∀ u, (q, u) ∈ S → u ∈ interior C := by
    obtain ⟨W, C, U, hW, hpW, hC, hCQ, hU, hCU, hWV, hreach⟩ :=
      compact_graph_local_carrier hQ hS (fun z hz => (hSQ hz).2) hV hSV p.val
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpW)
    have hclosed : Metric.closedBall p.val (δ / 2) ⊆ W :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
    exact ⟨δ / 2, C, U, half_pos hδ, hC, hCQ, hU, hCU, fun _ hz => hWV ⟨hclosed hz.1, hz.2⟩,
      fun q hq => hreach q (hclosed hq)⟩
  choose ε carrier domain hε hcarrier hCQ hopen hCU hrect hreach using hlocal
  have hcover : K ⊆ ⋃ j : K, Metric.ball j.val (ε j) :=
    fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hε ⟨p, hp⟩)⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover (fun j : K => Metric.ball j.val (ε j))
    (fun _ => Metric.isOpen_ball) hcover
  let patch (j : K) := K ∩ Metric.closedBall j.val (ε j)
  refine ⟨J, patch, carrier, domain, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ hp)
    obtain ⟨hjJ, hpj⟩ := mem_iUnion.mp hj
    exact ⟨j, hjJ, hp, Metric.ball_subset_closedBall hpj⟩
  · intro j _
    exact ⟨⟨j.property, Metric.ball_subset_closedBall (Metric.mem_ball_self (hε j))⟩,
      hK.inter_right Metric.isClosed_closedBall, inter_subset_left, hcarrier j, hCQ j, hopen j,
      hCU j, fun _ hz => hrect j ⟨hz.1.2, hz.2⟩, fun p hp => hreach j p hp.2⟩

/-- A single finite Fourier menu interpolates canonical readings on local coordinate carriers. -/
theorem finiteRead_interpolates_local_menu {c : Constants} {x : Realized c} {n : ℕ}
    (e : Canonical.Background x) (b : ℕ → Amp) (φ : Function4) (a : Sampling n)
    {D : Set History} (i : ℕ) {K : Set Four} (hK : IsCompact K)
    {Q : Set (SampleSpace a)} (hQ : IsCompact Q) {S V : Set (Four × SampleSpace a)}
    (hS : IsCompact S) (hSQ : S ⊆ K ×ˢ interior Q) (hV : IsOpen V) (hSV : S ⊆ V)
    (hreached : ∀ p ∈ K, ∀ d ∈ D, (p,
      fun j k => ell c (coordinate c b k.val) (Canonical.segment e d i (p + a.offset j).1)) ∈ S)
    (hbranch : ∀ z ∈ V, ∀ j, Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b (z.2 j)))
    (hsmooth : ∀ p ∈ K, ∀ r, ∀ m : ℕ, ContDiffOn ℝ m (fun u => Canonical.finiteRead e b φ p a u r)
      ((fun u => (p, u)) ⁻¹' V))
    (hjoint : ∀ r, ContinuousOn (fun z : Four × SampleSpace a => Canonical.finiteRead e b φ z.1 a z.2 r)
      (V ∩ (K ×ˢ Q))) :
    ∃ (select : Four → Reading → PolynomialRead a) (menu : List (PolynomialRead a)),
      (∀ p r, select p r ∈ menu) ∧ ∀ p ∈ K, ∀ r, Canonical.Interpolates e b D i p φ r (select p r) := by
  classical
  obtain ⟨J, patch, carrier, domain, hcover, hpatch⟩ := compact_graph_reading_cover hK hQ hS hSQ hV hSV
  have hlocal (j : J) : ∃ (select : Four → Reading → PolynomialRead a) (menu : List (PolynomialRead a)),
      (∀ p r, select p r ∈ menu) ∧ ∀ p ∈ patch j.val, ∀ r,
        Canonical.Interpolates e b D i p φ r (select p r) := by
    obtain ⟨hj, hKj, hKsub, hQj, hQsub, hU, hQU, hrect, hreach⟩ := hpatch j.val j.property
    exact finiteRead_interpolates_finite_menu e b φ a i hKj hQj hU hQU
      (fun p hp d hd => hreach p hp _ (hreached p (hKsub hp) d hd))
      (fun u hu => hbranch (j.val.val, u) (hrect ⟨hj, hQU hu⟩))
      (fun p hp r m => (hsmooth p (hKsub hp) r m).mono fun _ hu => hrect ⟨hp, hu⟩)
      (fun r => (hjoint r).mono fun _ hz => ⟨hrect ⟨hz.1, hQU hz.2⟩, hKsub hz.1, hQsub hz.2⟩)
  choose select menu hmem hinterp using hlocal
  have hchoose (p : Four) (hp : p ∈ K) : ∃ j : J, p ∈ patch j.val := by
    obtain ⟨j, hj, hpj⟩ := hcover p hp
    exact ⟨⟨j, hj⟩, hpj⟩
  let choice (p : Four) (r : Reading) := if hp : p ∈ K then select (hchoose p hp).choose p r else []
  let allMenus : List (PolynomialRead a) := [] :: J.attach.toList.flatMap menu
  refine ⟨choice, allMenus, ?_, ?_⟩
  · intro p r
    by_cases hp : p ∈ K
    · simpa only [choice, dite_eq_left hp, allMenus] using List.mem_cons_of_mem [] (List.mem_flatMap.mpr
        ⟨(hchoose p hp).choose, Finset.mem_toList.mpr (Finset.mem_attach _ _), hmem _ p r⟩)
    · simp [choice, hp, allMenus]
  · intro p hp r
    simpa only [choice, dite_eq_left hp] using hinterp (hchoose p hp).choose p (hchoose p hp).choose_spec r

end QG.Scalar.Fields
