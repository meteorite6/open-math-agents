import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1

/-!
# Dirac's edge bound for vertex-6-critical graphs

Source: [G. A. Dirac, *A Theorem of R. L. Brooks and a Conjecture of H. Hadwiger*]
(https://doi.org/10.1112/plms/s3-7.1.161), 1957.

We use the vertex-identification proof of Deuber, Kostochka and Sachs
as presented in [Kostochka's lecture notes]
(https://www.ime.usp.br/~spschool2016/wp-content/uploads/2016/07/Kostochka.pdf),
Theorem 3. At chromatic number six, two 5-cliques with at most two common
vertices cannot meet if the total degree surplus is at most two.
-/

namespace DiracSix

open Finset SimpleGraph OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1

private def Critical {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ G.Colorable 5 ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem colorable_on_proper (G : SimpleGraph V) (hG : Critical G)
    {S : Finset V} (hS : S ≠ univ) : (G.induce (S : Set V)).Colorable 5 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by simpa [eq_univ_iff_forall] using hS
  have hs : (S : Set V) ⊆ {u : V | u ≠ v} := fun _ hw h => hv (h ▸ hw)
  exact colorable_induce_of_subset G hs (hG.2 v)

private def arcs (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter fun p => G.Adj p.1 p.2

omit [Fintype V] [DecidableEq V] in
private theorem mem_arcs (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} {a b : V} :
    (a, b) ∈ arcs G S T ↔ a ∈ S ∧ b ∈ T ∧ G.Adj a b := by
  simp [arcs, and_assoc]

omit [Fintype V] in
private theorem card_arcs (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (arcs G S T).card = ∑ a ∈ S, (T.filter (G.Adj a)).card := by
  let fiber (a : V) := (T.filter (G.Adj a)).map
    (⟨Prod.mk a, fun _ _ h => (Prod.mk.inj h).2⟩ : V ↪ V × V)
  have heq : arcs G S T = S.biUnion fiber := by
    ext ⟨a, b⟩
    rw [mem_arcs, mem_biUnion]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨a, ha, mem_map.mpr ⟨b, mem_filter.mpr ⟨hb, hab⟩, rfl⟩⟩
    · rintro ⟨u, hu, hm⟩
      obtain ⟨v, hv, he⟩ := mem_map.mp hm
      change (u, v) = (a, b) at he
      cases he
      exact ⟨hu, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  rw [heq, card_biUnion]
  · simp [fiber]
  · intro a _ b _ hab
    change Disjoint (fiber a) (fiber b)
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    obtain ⟨_, _, ha⟩ := mem_map.mp hx
    obtain ⟨_, _, hb⟩ := mem_map.mp hy
    exact hab ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)

private theorem degree_induce_finset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v)).card := by
  have h := congrArg Finset.card (G.map_neighborFinset_induce v)
  rw [card_map, card_neighborFinset_eq_degree, toFinset_coe] at h
  have heq : G.neighborFinset v ∩ S = S.filter (G.Adj v) := by
    ext w
    simp [and_comm]
  rw [heq] at h
  exact (congrArg (@SimpleGraph.degree _ (G.induce (S : Set V)) v)
    (Subsingleton.elim _ _)).trans h

private theorem card_internal_arcs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (arcs G S S).card = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  rw [card_arcs, ← sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_attach S]
  change ∑ v ∈ S.attach, (S.filter (G.Adj v)).card =
    ∑ v ∈ S.attach, (G.induce (S : Set V)).degree v
  exact sum_congr rfl fun v _ => (degree_induce_finset G S v).symm

/-- A critical graph has at least five edges across any nontrivial cut.
Each edge forbids just one of the five cyclic shifts of the colors on one side. -/
private theorem cut_card_ge (G : SimpleGraph V) [DecidableRel G.Adj] (hG : Critical G)
    {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    5 ≤ (arcs G S Sᶜ).card := by
  classical
  by_contra! hsmall
  have proper {T : Finset V} (h : Tᶜ.Nonempty) : T ≠ univ := by
    intro he
    simp [he] at h
  obtain ⟨a⟩ := colorable_on_proper G hG (proper hSc)
  obtain ⟨b⟩ := colorable_on_proper G hG (proper (T := Sᶜ) (by simpa using hS))
  let e := ZMod.finEquiv 5
  let cut := arcs G S Sᶜ
  let forbidden (p : ↥cut) : ZMod 5 :=
    let hp := (mem_arcs G).mp p.property
    e (a ⟨p.val.1, hp.1⟩) - e (b ⟨p.val.2, hp.2.1⟩)
  have hf : (cut.attach.image forbidden).card < 5 :=
    lt_of_le_of_lt card_image_le (by simpa [cut] using hsmall)
  obtain ⟨shift, hshift⟩ : ∃ t : ZMod 5, t ∉ cut.attach.image forbidden := by
    by_contra! hall
    have h := card_mono (fun t (_ : t ∈ univ) => hall t)
    simp [ZMod.card] at h
    omega
  let c (v : V) : ZMod 5 :=
    if hv : v ∈ S then e (a ⟨v, hv⟩) else e (b ⟨v, mem_compl.mpr hv⟩) + shift
  have cross {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y) : c x ≠ c y := by
    intro h
    have hp : (x, y) ∈ cut := (mem_arcs G).mpr ⟨hx, mem_compl.mpr hy, hxy⟩
    apply hshift
    refine mem_image.mpr ⟨⟨(x, y), hp⟩, mem_attach _ _, ?_⟩
    simp only [c, dif_pos hx, dif_neg hy] at h
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h)
  apply hG.1
  refine ⟨Coloring.mk (fun v => e.symm (c v)) (fun {x y} hxy he => ?_)⟩
  have he' : c x = c y := e.symm.injective he
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have h : (G.induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact a.valid h (e.injective (by simpa only [c, dif_pos hx, dif_pos hy] using he'))
  · exact cross hx hy hxy he'
  · exact cross hy hx hxy.symm he'.symm
  · simp only [c, dif_neg hx, dif_neg hy, add_left_inj] at he'
    have h : (G.induce (Sᶜ : Finset V)).Adj
        ⟨x, mem_compl.mpr hx⟩ ⟨y, mem_compl.mpr hy⟩ := hxy
    exact b.valid h (e.injective he')

private theorem sum_degree_partition (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * G.edgeFinset.card =
      (arcs G S S).card + (arcs G S Sᶜ).card + ∑ v ∈ Sᶜ, G.degree v := by
  have h (v : V) :
      (S.filter (G.Adj v)).card + (Sᶜ.filter (G.Adj v)).card = G.degree v := by
    have hu : Disjoint (S.filter (G.Adj v)) (Sᶜ.filter (G.Adj v)) := by
      refine Finset.disjoint_left.mpr ?_
      intro w hw hcw
      exact (mem_compl.mp (mem_filter.mp hcw).1) (mem_filter.mp hw).1
    have heq : S.filter (G.Adj v) ∪ Sᶜ.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp
      tauto
    rw [← card_union_of_disjoint hu, heq, card_neighborFinset_eq_degree]
  rw [← sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl S (fun v => G.degree v)]
  rw [card_arcs, card_arcs, ← sum_add_distrib]
  simp only [h]

private theorem degree_surplus (G : SimpleGraph V) [DecidableRel G.Adj] (hG : Critical G)
    (hedges : 2 * G.edgeFinset.card < 5 * Fintype.card V + 3) (S : Finset V) :
    ∑ v ∈ S, (G.degree v - 5) ≤ 2 := by
  have hdeg := min_degree_ge_five G hG.1 hG.2
  have h (v : V) : 5 + (G.degree v - 5) = G.degree v := by have := hdeg v; omega
  have heq : 5 * Fintype.card V + ∑ v, (G.degree v - 5) = 2 * G.edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges, ← sum_congr rfl (fun v _ => h v), sum_add_distrib]
    simp [mul_comm]
  have hle : ∑ v ∈ S, (G.degree v - 5) ≤ ∑ v, (G.degree v - 5) :=
    sum_le_sum_of_subset (subset_univ _)
  omega

private def identify (y z v : V) : V := if v = z then y else v

private def merged (G : SimpleGraph V) (y z : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v =>
    ∃ a b, G.Adj a b ∧ identify y z a = u ∧ identify y z b = v

omit [Fintype V] in
private theorem merged_adj (G : SimpleGraph V) (y z u v : V) :
    (merged G y z).Adj u v ↔
      u ≠ v ∧ ∃ a b, G.Adj a b ∧ identify y z a = u ∧ identify y z b = v := by
  rw [merged, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | ⟨a, b, hab, ha, hb⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, b, a, hab.symm, hb, ha⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

omit [Fintype V] in
private theorem identify_preimage {y z v u : V} (h : identify y z u = v) (hvy : v ≠ y) :
    u = v := by
  by_cases huz : u = z
  · exact (hvy (by simpa [identify, huz] using h.symm)).elim
  · simpa [identify, huz] using h

omit [Fintype V] in
private theorem adj_identify (G : SimpleGraph V) {y z u v : V}
    (hn : ¬ G.Adj y z) (huv : G.Adj u v) :
    (merged G y z).Adj (identify y z u) (identify y z v) := by
  refine (merged_adj G _ _ _ _).mpr ⟨?_, u, v, huv, rfl, rfl⟩
  by_cases hu : u = z <;> by_cases hv : v = z <;> simp only [identify, hu, hv, if_true, if_false]
  · exact (huv.ne (hu.trans hv.symm)).elim
  · rintro rfl
    exact hn (hu ▸ huv.symm)
  · rintro rfl
    exact hn (hv ▸ huv)
  · exact huv.ne

omit [Fintype V] in
private theorem internal_arcs_merge_le (G : SimpleGraph V) [DecidableRel G.Adj] (y z : V)
    [DecidableRel (merged G y z).Adj] (S : Finset V) :
    (arcs (merged G y z) S S).card ≤ (arcs G (insert z S) (insert z S)).card := by
  calc
    _ ≤ ((arcs G (insert z S) (insert z S)).image
        (Prod.map (identify y z) (identify y z))).card := by
      apply card_le_card
      rintro ⟨u, v⟩ h
      obtain ⟨hu, hv, hadj⟩ := (mem_arcs _).mp h
      obtain ⟨_, a, b, hab, ha, hb⟩ := (merged_adj G y z u v).mp hadj
      have hm {w t : V} (hwt : identify y z w = t) (ht : t ∈ S) : w ∈ insert z S := by
        by_cases hw : w = z
        · exact mem_insert.mpr (Or.inl hw)
        · exact mem_insert.mpr (Or.inr ((by simpa [identify, hw] using hwt : w = t) ▸ ht))
      exact mem_image.mpr ⟨(a, b), (mem_arcs G).mpr ⟨hm ha hu, hm hb hv, hab⟩,
        Prod.ext ha hb⟩
    _ ≤ _ := card_image_le

omit [Fintype V] in
private theorem critical_subset (G : SimpleGraph V) (S : Finset V)
    (hn : ¬ (G.induce (S : Set V)).Colorable 5) :
    ∃ T ⊆ S, Critical (G.induce (T : Set V)) := by
  classical
  let bad := S.powerset.filter fun (T : Finset V) => ¬ (G.induce (T : Set V)).Colorable 5
  have he : S ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hn⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image bad card ⟨S, he⟩
  obtain ⟨ht, hnc⟩ := mem_filter.mp hT
  refine ⟨T, mem_powerset.mp ht, hnc, fun v => ?_⟩
  have hx : (G.induce (↑(T.erase v.val) : Set V)).Colorable 5 := by
    by_contra h
    have hm : T.erase v.val ∈ bad :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp ht)), h⟩
    exact (card_erase_lt_of_mem v.property).not_ge (hmin _ hm)
  obtain ⟨f⟩ := hx
  refine ⟨Coloring.mk (fun u => f ⟨u.val.val, mem_erase.mpr
    ⟨fun h => u.property (Subtype.ext h), u.val.property⟩⟩) (fun {_ _} hab => f.valid hab)⟩

private theorem induced_clique_of_card_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hcard : S.card = 6) (hcrit : Critical (G.induce (S : Set V))) :
    G.IsClique (S : Set V) := by
  intro u hu v hv hne
  have hd := min_degree_ge_five _ hcrit.1 hcrit.2 ⟨u, hu⟩
  rw [degree_induce_finset] at hd
  have hN : S.filter (G.Adj u) = S.erase u := by
    apply eq_of_subset_of_card_le
    · intro w hw
      have := mem_filter.mp hw
      exact mem_erase.mpr ⟨this.2.ne.symm, this.1⟩
    · rw [card_erase_of_mem hu, hcard]
      exact hd
  exact (mem_filter.mp (hN ▸ mem_erase.mpr ⟨hne.symm, hv⟩)).2

/-- Identification of two nonadjacent neighbors of a degree-five vertex
produces a smaller non-five-colorable graph. Its critical core is a clique. -/
private theorem clique_after_merge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Critical G) (hedges : 2 * G.edgeFinset.card < 5 * Fintype.card V + 3)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 7 ≤ Fintype.card W → Critical H →
      5 * Fintype.card W + 3 ≤ 2 * H.edgeFinset.card)
    {x y z : V} (hyz : y ≠ z) (hn : ¬ G.Adj y z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hd : G.degree x = 5) :
    ∃ C : Finset V, C.card = 5 ∧ G.IsClique (C : Set V) ∧ y ∉ C ∧ z ∉ C ∧ x ∉ C ∧
      (∀ v ∈ C, G.Adj y v ∨ G.Adj z v) ∧ (∀ v ∈ C, G.Adj x v → 5 < G.degree v) := by
  classical
  let H := merged G y z
  have huncol : ¬ (H.induce (↑(univ.erase z) : Set V)).Colorable 5 := by
    rintro ⟨c⟩
    have hmap (v : V) : identify y z v ∈ (univ.erase z : Finset V) := by
      by_cases h : v = z <;> simp [identify, h, hyz]
    exact hG.1 ⟨Coloring.mk (fun v => c ⟨identify y z v, hmap v⟩)
      (fun {_ _} hadj => c.valid (adj_identify G hn hadj))⟩
  obtain ⟨S, hS, hcrit⟩ := critical_subset H (univ.erase z) huncol
  have hsz : z ∉ S := fun hz => (mem_erase.mp (hS hz)).1 rfl
  have hproper : S ≠ univ := fun h => hsz (by simp [h])
  have hslt : S.card < Fintype.card V := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, hproper⟩)
  have hyS : y ∈ S := by
    by_contra hyn
    obtain ⟨c⟩ := colorable_on_proper G hG hproper
    apply hcrit.1
    refine ⟨Coloring.mk (fun v => c v) (fun {u v} hadj => c.valid ?_)⟩
    obtain ⟨_, a, b, hab, ha, hb⟩ := (merged_adj G y z u v).mp hadj
    change G.Adj u.val v.val
    rwa [identify_preimage ha (fun h => hyn (h ▸ u.property)),
      identify_preimage hb (fun h => hyn (h ▸ v.property))] at hab
  have hdegS := min_degree_ge_five (H.induce (S : Set V)) hcrit.1 hcrit.2
  have hneighborImage {v : V} (hvy : v ≠ y) {w : V} (h : H.Adj v w) :
      ∃ u ∈ G.neighborFinset v, identify y z u = w := by
    obtain ⟨_, a, b, hab, ha, hb⟩ := (merged_adj G y z v w).mp h
    exact ⟨b, (G.mem_neighborFinset v b).mpr (identify_preimage ha hvy ▸ hab), hb⟩
  have hxS : x ∉ S := by
    intro hx
    have hsub : S.filter (H.Adj x) ⊆ ((G.neighborFinset x).erase z).image (identify y z) := by
      intro w hw
      obtain ⟨u, hu, hh⟩ := hneighborImage hxy.ne (mem_filter.mp hw).2
      by_cases huz : u = z
      · have hw' : y = w := by simpa [identify, huz] using hh
        exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyz, (G.mem_neighborFinset x y).mpr hxy⟩,
          by simpa [identify, hyz] using hw'⟩
      · exact mem_image.mpr ⟨u, mem_erase.mpr ⟨huz, hu⟩, hh⟩
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_erase_of_mem ((G.mem_neighborFinset x z).mpr hxz),
      card_neighborFinset_eq_degree, hd] at hle
    have hh := hdegS ⟨x, hx⟩
    rw [degree_induce_finset] at hh
    change 5 ≤ (S.filter (H.Adj x)).card at hh
    omega
  let R := insert z S
  have hxR : x ∉ R := by simp [R, hxz.ne, hxS]
  have hRcard : R.card = S.card + 1 := card_insert_of_notMem hsz
  have hcut := cut_card_ge G hG (show R.Nonempty from ⟨z, mem_insert_self _ _⟩)
    (show Rᶜ.Nonempty from ⟨x, mem_compl.mpr hxR⟩)
  have hsum := sum_degree_partition G R
  have hrest : 5 * (Fintype.card V - R.card) ≤ ∑ v ∈ Rᶜ, G.degree v := by
    have h := sum_le_sum (s := Rᶜ) (fun v _ => min_degree_ge_five G hG.1 hG.2 v)
    simpa [card_compl, Nat.mul_comm] using h
  have hcomp : (arcs H S S).card ≤ (arcs G R R).card := internal_arcs_merge_le G y z S
  have hsize : S.card ≤ 6 := by
    by_contra! h
    let : Fintype (S : Set V) := FinsetCoe.fintype S
    have hcard : Fintype.card (S : Set V) = S.card := by simp
    have hi : 5 * S.card + 3 ≤ 2 * (H.induce (S : Set V)).edgeFinset.card := by
      simpa only [hcard] using smaller (S : Set V) (H.induce (S : Set V))
        (by rwa [hcard]) (by rw [hcard]; omega) hcrit
    have hc : 5 * S.card + 3 ≤ (arcs G R R).card := by
      exact (hi.trans_eq (card_internal_arcs H S).symm).trans hcomp
    have hle : R.card ≤ Fintype.card V := card_le_univ _
    omega
  have hsize' : S.card = 6 := by
    have hh : ¬ S.card ≤ 5 := fun h => hcrit.1 (colorable_of_card_le _ (by simpa using h))
    omega
  have hclique := induced_clique_of_card_six H S hsize' hcrit
  let C := S.erase y
  refine ⟨C, by simp [C, hyS, hsize'], ?_, notMem_erase _ _, fun h => hsz (mem_of_mem_erase h),
    fun h => hxS (mem_of_mem_erase h), ?_, ?_⟩
  · intro u hu v hv hne
    have hadj := hclique (mem_of_mem_erase hu) (mem_of_mem_erase hv) hne
    obtain ⟨_, a, b, hab, ha, hb⟩ := (merged_adj G y z u v).mp hadj
    exact identify_preimage ha (ne_of_mem_erase hu) ▸
      identify_preimage hb (ne_of_mem_erase hv) ▸ hab
  · intro v hv
    have hadj := hclique hyS (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm
    obtain ⟨_, a, b, hab, ha, hb⟩ := (merged_adj G y z y v).mp hadj
    have hab' : G.Adj a v := identify_preimage hb (ne_of_mem_erase hv) ▸ hab
    by_cases h : a = z
    · exact Or.inr (h ▸ hab')
    · exact Or.inl ((by simpa [identify, h] using ha : a = y) ▸ hab')
  · intro v hv hvx
    by_contra! h
    have hsub : S.filter (H.Adj v) ⊆ ((G.neighborFinset v).erase x).image (identify y z) := by
      intro w hw
      obtain ⟨u, hu, hh⟩ := hneighborImage (ne_of_mem_erase hv) (mem_filter.mp hw).2
      have hux : u ≠ x := by
        intro hu'
        have hwx : x = w := by simpa [identify, hu', hxz.ne] using hh
        exact hxS (hwx ▸ (mem_filter.mp hw).1)
      exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hux, hu⟩, hh⟩
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_erase_of_mem ((G.mem_neighborFinset v x).mpr hvx.symm),
      card_neighborFinset_eq_degree] at hle
    have hh := hdegS ⟨v, mem_of_mem_erase hv⟩
    rw [degree_induce_finset] at hh
    change 5 ≤ (S.filter (H.Adj v)).card at hh
    omega

omit [DecidableEq V] in
private theorem no_large_clique (G : SimpleGraph V) (hG : Critical G)
    (hn : 7 ≤ Fintype.card V) {S : Finset V} (hS : G.IsClique (S : Set V)) :
    S.card ≤ 5 := by
  by_contra! hcard
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (show 6 ≤ S.card by omega)
  have hp : T ≠ univ := by
    intro eq
    rw [eq, card_univ] at hc
    omega
  obtain ⟨c⟩ := colorable_on_proper G hG hp
  have hj : Function.Injective c := by
    intro a b heq
    by_contra hne
    have hadj : (G.induce (T : Set V)).Adj a b :=
      hS (ht a.property) (ht b.property) (fun h => hne (Subtype.ext h))
    exact c.valid hadj heq
  have h := Fintype.card_le_of_injective c hj
  simp [hc] at h

omit [Fintype V] in
private theorem clique_insert (G : SimpleGraph V) {C : Finset V} {v : V}
    (hC : G.IsClique (C : Set V)) (h : ∀ w ∈ C, G.Adj v w) :
    G.IsClique (↑(insert v C) : Set V) := by
  intro a ha b hb hne
  rcases mem_insert.mp (show a ∈ insert v C from ha) with ea | ha
  · rcases mem_insert.mp (show b ∈ insert v C from hb) with eb | hb
    · exact (hne (ea.trans eb.symm)).elim
    · exact ea ▸ h b hb
  · rcases mem_insert.mp (show b ∈ insert v C from hb) with eb | hb
    · exact eb ▸ (h a ha).symm
    · exact hC ha hb hne

omit [DecidableEq V] in
private theorem surplus_lower (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (k : ℕ) (hk : ∀ v ∈ S, k ≤ G.degree v - 5) :
    S.card * k ≤ ∑ v ∈ S, (G.degree v - 5) := by
  simpa using (sum_le_sum hk : (∑ _v ∈ S, k) ≤ _)

private theorem exists_low (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Critical G) (hedges : 2 * G.edgeFinset.card < 5 * Fintype.card V + 3)
    (S : Finset V) (hS : 3 ≤ S.card) : ∃ v ∈ S, G.degree v = 5 := by
  by_contra! h
  have hle := surplus_lower G S 1 (fun v hv => by
    have := min_degree_ge_five G hG.1 hG.2 v
    have := h v hv
    omega)
  have := degree_surplus G hG hedges S
  omega

private theorem dirac_bound (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 7 ≤ n → Critical G →
      5 * Fintype.card V + 3 ≤ 2 * G.edgeFinset.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hn h7 hG
    classical
    by_contra! hedges
    have small := degree_surplus G hG hedges
    have low (S : Finset V) := exists_low G hG hedges S
    have noSix {S : Finset V} := no_large_clique G hG (hn ▸ h7 : 7 ≤ Fintype.card V) (S := S)
    have split {x y z : V} := clique_after_merge G hG hedges
      (fun W _ _ H _ hlt hW hH => ih (Fintype.card W) (hn ▸ hlt) W H rfl hW hH)
      (x := x) (y := y) (z := z)
    obtain ⟨x₀, _, hx₀⟩ := low univ (by simpa [hn] using (show 3 ≤ n by omega))
    have hN : ¬ G.IsClique (G.neighborFinset x₀ : Set V) := by
      intro hclique
      have h := noSix (clique_insert G hclique fun w hw => (G.mem_neighborFinset x₀ w).mp hw)
      rw [card_insert_of_notMem (notMem_neighborFinset_self G x₀),
        card_neighborFinset_eq_degree, hx₀] at h
      omega
    obtain ⟨y₀, hy₀, z₀, hz₀, hyz₀, hn₀⟩ :
        ∃ y ∈ G.neighborFinset x₀, ∃ z ∈ G.neighborFinset x₀, y ≠ z ∧ ¬ G.Adj y z := by
      by_contra! hall
      exact hN hall
    obtain ⟨C₀, hc₀, hcl₀, _, _, _, _, _⟩ :=
      split hyz₀ hn₀ ((G.mem_neighborFinset x₀ y₀).mp hy₀) ((G.mem_neighborFinset x₀ z₀).mp hz₀) hx₀
    obtain ⟨u₀, hu₀, hdu₀⟩ := low C₀ (by omega)
    obtain ⟨v₀, hva₀, hv₀⟩ : ∃ v, G.Adj u₀ v ∧ v ∉ C₀ := by
      by_contra! h
      have hsub : G.neighborFinset u₀ ⊆ C₀.erase u₀ := by
        intro v hv
        have ha := (G.mem_neighborFinset u₀ v).mp hv
        exact mem_erase.mpr ⟨ha.ne.symm, h v ha⟩
      have h' := card_le_card hsub
      rw [card_neighborFinset_eq_degree, card_erase_of_mem hu₀, hc₀, hdu₀] at h'
      omega
    -- Maximize how many vertices of a 5-clique an outside vertex touches,
    -- among pairs for which at least one of those neighbors has degree five.
    let candidates := ((univ : Finset V).powersetCard 5 ×ˢ univ).filter fun p =>
      G.IsClique (p.1 : Set V) ∧ p.2 ∉ p.1 ∧ ∃ x ∈ p.1, G.Adj x p.2 ∧ G.degree x = 5
    let count (p : Finset V × V) := (p.1.filter (G.Adj p.2)).card
    have hcan : (C₀, v₀) ∈ candidates := by
      simp only [candidates, mem_filter, mem_product, mem_powersetCard, mem_univ, and_true]
      exact ⟨⟨subset_univ _, hc₀⟩, hcl₀, hv₀, u₀, hu₀, hva₀, hdu₀⟩
    obtain ⟨⟨C, y⟩, hcand, hmax⟩ := exists_max_image candidates count ⟨_, hcan⟩
    simp only [candidates, mem_filter, mem_product, mem_powersetCard, mem_univ, and_true] at hcand
    obtain ⟨⟨_, hc⟩, hcl, hyC, x, hxC, hxy, hdx⟩ := hcand
    let bad := C.filter fun v => ¬ G.Adj y v
    let t := count (C, y)
    have htbad : t + bad.card = 5 := (card_filter_add_card_filter_not (s := C) (G.Adj y)).trans hc
    have hbad : bad.Nonempty := by
      by_contra h
      have hall : ∀ v ∈ C, G.Adj y v := fun v hv =>
        Classical.byContradiction fun hv' => h ⟨v, mem_filter.mpr ⟨hv, hv'⟩⟩
      have h' := noSix (clique_insert G hcl hall)
      rw [card_insert_of_notMem hyC, hc] at h'
      omega
    obtain ⟨z, hz, hzmin⟩ := exists_min_image bad (fun v => G.degree v) hbad
    obtain ⟨hzC, hyz⟩ := mem_filter.mp hz
    have hzx : z ≠ x := fun h => hyz (h ▸ hxy.symm)
    have hyne : y ≠ z := by
      intro h
      exact hyC (h.symm ▸ hzC)
    obtain ⟨D, hD, hclD, hyD, hzD, hxD, hcov, hnotlow⟩ :=
      split hyne hyz hxy (hcl hxC hzC hzx.symm) hdx
    let E := (C.erase x).erase z
    have hE : E.card = 3 := by
      rw [show E = (C.erase x).erase z from rfl,
        card_erase_of_mem (mem_erase.mpr ⟨hzx, hzC⟩), card_erase_of_mem hxC, hc]
    obtain ⟨w, hw, hdw⟩ := low E (by omega)
    have hwx := mem_erase.mp (mem_erase.mp hw).2
    have hwD : w ∉ D := fun hmem => by
      have := hnotlow w hmem (hcl hxC hwx.2 hwx.1.symm)
      omega
    have hI : (C ∩ D).card ≤ 2 := by
      have hsub : C ∩ D ⊆ E.erase w := by
        intro v hv
        obtain ⟨hvC, hvD⟩ := mem_inter.mp hv
        refine mem_erase.mpr ⟨fun h => hwD (h ▸ hvD), mem_erase.mpr
          ⟨fun h => hzD (h ▸ hvD), mem_erase.mpr ⟨fun h => hxD (h ▸ hvD), hvC⟩⟩⟩
      exact (card_le_card hsub).trans (by simp [card_erase_of_mem hw, hE])
    -- A common vertex sees every other vertex of the union of the two cliques.
    have hdis : Disjoint C D := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
      by_contra! h
      have hdu : ∀ v ∈ C ∩ D, 4 - (C ∩ D).card ≤ G.degree v - 5 := by
        intro v hv
        obtain ⟨hvC, hvD⟩ := mem_inter.mp hv
        have hm : (C ∪ D).erase v ⊆ G.neighborFinset v := by
          intro u hu
          obtain ⟨hvu, hmem⟩ := mem_erase.mp hu
          exact (G.mem_neighborFinset v u).mpr ((mem_union.mp hmem).elim
            (fun hu => hcl hvC hu hvu.symm) (fun hu => hclD hvD hu hvu.symm))
        have hle := card_le_card hm
        rw [card_erase_of_mem (mem_union_left D hvC), card_neighborFinset_eq_degree] at hle
        have hh := card_union_add_card_inter C D
        omega
      have hb := (surplus_lower G (C ∩ D) _ hdu).trans (small (C ∩ D))
      interval_cases (C ∩ D).card <;> omega
    let U := D.filter (G.Adj y)
    let s := U.card
    let W := D.filter fun v => ¬ G.Adj y v
    have hsW : s + W.card = 5 := (card_filter_add_card_filter_not (s := D) (G.Adj y)).trans hD
    have hdz : 9 ≤ G.degree z + s := by
      have hsub : C.erase z ∪ W ⊆ G.neighborFinset z := by
        intro v hv
        refine (G.mem_neighborFinset z v).mpr ((mem_union.mp hv).elim
          (fun hv => hcl hzC (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm)
          (fun hv => (hcov v (mem_filter.mp hv).1).resolve_left (mem_filter.mp hv).2))
      have hle := card_le_card hsub
      have dis : Disjoint (C.erase z) W := hdis.mono (erase_subset _ _) (filter_subset _ _)
      rw [card_union_of_disjoint dis, card_erase_of_mem hzC, hc, card_neighborFinset_eq_degree] at hle
      omega
    obtain ⟨u, hu, hdu⟩ : ∃ u ∈ U, G.degree u = 5 := by
      by_contra! h
      have hlow : ∀ v ∈ U, 1 ≤ G.degree v - 5 := fun v hv => by
        have := min_degree_ge_five G hG.1 hG.2 v
        have := h v hv
        omega
      have hle := surplus_lower G U 1 hlow
      have hsmall := small (insert z U)
      rw [sum_insert (fun hv => hzD ((mem_filter.mp hv).1))] at hsmall
      have hminD := min_degree_ge_five G hG.1 hG.2 z
      have ht : G.degree z - 5 + s * 1 ≤ 2 :=
        (Nat.add_le_add_left hle _).trans hsmall
      omega
    have hst : s ≤ t := hmax (D, y) (by
      simp only [candidates, mem_filter, mem_product, mem_powersetCard, mem_univ, and_true]
      exact ⟨⟨subset_univ _, hD⟩, hclD, hyD, u, (mem_filter.mp hu).1, (mem_filter.mp hu).2.symm, hdu⟩)
    have hdy : t + s ≤ G.degree y := by
      have hsub : C.filter (G.Adj y) ∪ U ⊆ G.neighborFinset y := by
        intro v hv
        exact (G.mem_neighborFinset y v).mpr ((mem_union.mp hv).elim
          (fun hv => (mem_filter.mp hv).2) (fun hv => (mem_filter.mp hv).2))
      have hle := card_le_card hsub
      rw [card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _)),
        card_neighborFinset_eq_degree] at hle
      exact hle
    have hle := surplus_lower G bad (G.degree z - 5)
      (fun v hv => Nat.sub_le_sub_right (hzmin v hv) 5)
    -- Charge the excess at y and at each of its nonneighbors in C.
    have hb := small (insert y bad)
    rw [sum_insert (fun hv => hyC ((mem_filter.mp hv).1))] at hb
    have hbound : (5 - t) * (G.degree z - 5) + (G.degree y - 5) ≤ 2 := by
      have he : bad.card = 5 - t := by omega
      rw [← he, add_comm]
      exact (Nat.add_le_add_left hle _).trans hb
    have ht : t ≤ 4 := by have := card_pos.mpr hbad; omega
    have hy := min_degree_ge_five G hG.1 hG.2 y
    have hz' := min_degree_ge_five G hG.1 hG.2 z
    interval_cases t <;> interval_cases s <;> omega

end DiracSix

/-- Dirac's edge bound for a vertex-6-critical graph on more than six vertices. -/
theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.H1 := by
  intro V _ _ G _ hn hnc hcrit
  exact DiracSix.dirac_bound _ V G rfl hn ⟨hnc, hcrit⟩
