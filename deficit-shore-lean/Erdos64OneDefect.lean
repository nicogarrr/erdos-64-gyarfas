import Erdos64DeficitDegrees

namespace Erdos64
namespace Fusion

variable {V : Type}

/-- A complete repetition-free list supplies an actual label bijection. -/
theorem VertexList.renumber (E : VertexList V) :
    ∃ f : V → Fin E.vertices.length, Inj f ∧ ∀ i, ∃ x, f x = i := by
  have ex (x : V) : ∃ i : Fin E.vertices.length, E.vertices.get i = x := List.mem_iff_get.mp (E.all x)
  let f (x : V) := Classical.choose (ex x)
  have hf (x : V) : E.vertices.get (f x) = x := Classical.choose_spec (ex x)
  refine ⟨f,?_,?_⟩
  · intro x y e
    exact (hf x).symm.trans ((congrArg E.vertices.get e).trans (hf y))
  · intro i
    let x := E.vertices.get i
    refine ⟨x,Fin.ext ?_⟩
    apply List.getElem?_inj (f x).isLt E.nodup
    have eq : E.vertices.get (f x) = E.vertices.get i := hf x
    have e : E.vertices[(f x).val]'(f x).isLt = E.vertices[i.val]'i.isLt := eq
    simp only [List.getElem?_eq, dif_pos (f x).isLt, dif_pos i.isLt, e]

theorem candidate_of_degree {bound : Nat} {F : Nat → Prop}
    (E : VertexList V) (hp : 0 < E.vertices.length) (hs : E.vertices.length < bound)
    (adj : V → V → Prop) (symm : Symm adj) (loopless : ∀ x, ¬ adj x x)
    (degree : ∀ x, Deg3 adj x) (av : Avoids adj F) : SmallerCounterexample bound F :=
  ⟨V,adj,E.vertices.length,hp,hs,E.renumber,symm,loopless,degree,av⟩

private theorem edgeBit_step {adj : V → V → Prop} {x y : V} : edgeBit adj x y = true ↔ adj x y :=
  @decide_eq_true_iff (adj x y) (Classical.propDecidable _)

private theorem bitStep_bound (b : Bool) : (if b then (1 : Nat) else 0) ≤ 1 := by
  cases b <;> decide

theorem deleted_avoids {adj : V → V → Prop} {F : Nat → Prop}
    (av : Avoids adj F) (z : V) : Avoids (deleteAdj adj z) F := by
  intro k hk c
  exact av k hk (cycleTransfer Subtype.val (fun {_ _} h => Subtype.ext h)
    (fun {_ _} e => e) c)

theorem two_same_colour_repair [DecidableEq V] {adj : V → V → Prop} {F : Nat → Prop}
    {col : V → Bool} (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0)
    (bip : ∀ ⦃u v⦄, adj u v → col u ≠ col v) (ss : Symm adj) (av : Avoids adj F)
    {x y : V} (same : col x = col y) (xy : x ≠ y)
    (dx : Deg2 adj x) (dy : Deg2 adj y) (rest : ∀ t, t ≠ x → t ≠ y → Deg3 adj t) :
    Symm (addEdge adj x y) ∧ (∀ t, ¬ addEdge adj x y t t) ∧
      (∀ t, Deg3 (addEdge adj x y) t) ∧ Avoids (addEdge adj x y) F := by
  have sa : Symm (addEdge adj x y) := by
    rintro i j (h | ⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact Or.inl (ss h)
    · exact Or.inr (Or.inr ⟨hy,hx⟩)
    · exact Or.inr (Or.inl ⟨hy,hx⟩)
  have la (t : V) : ¬ addEdge adj x y t t := by
    rintro (h | ⟨a,b⟩ | ⟨a,b⟩)
    · exact (bip h) rfl
    · exact xy (a.symm.trans b)
    · exact xy (b.symm.trans a)
  obtain ⟨_,one⟩ := piece_after_same_color_edge bip same dx dy dx (fun t h1 h2 _ => rest t h1 h2)
  obtain ⟨_,two⟩ := piece_after_same_color_edge bip same dx dy dy (fun t h1 h2 _ => rest t h1 h2)
  refine ⟨sa,la,?_,?_⟩
  · intro t
    by_cases ht : t=x
    · subst t
      exact two x xy
    · exact one t ht
  · intro k hk cyc
    have h := len k hk
    exact av k hk (same_color_edge_evenCycle bip same h.1 h.2 cyc)

/-- Order-decreasing repair for an enumerated bipartite graph with at most one
    deficient vertex of positive degree. The graph starts strictly below the
    ambient bound and has at least two vertices. No half-order premise. -/
theorem one_defect_smaller {bound : Nat} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) :
    ∀ m, ∀ {T : Type} [DecidableEq T] (E : VertexList T) (adj : T → T → Prop) (col : T → Bool),
    E.vertices.length = m → 2 ≤ m → m < bound → Symm adj →
    (∀ ⦃x y⦄, adj x y → col x ≠ col y) → Avoids adj F →
    (∃ z, 1 ≤ degreeCount E adj z ∧ ∀ x, x ≠ z → 3 ≤ degreeCount E adj x) →
    SmallerCounterexample bound F := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro T dec E adj col eq hn hb symm bip av defic
    by_cases all : ∀ x, 3 ≤ degreeCount E adj x
    · exact candidate_of_degree E (by omega) (by omega) adj symm (fun x ee => (bip ee) rfl)
        (fun x => (deg3_count_iff E adj x).mp (all x)) av
    · obtain ⟨z,_,outside⟩ := defic
      have zSmall : ¬3 ≤ degreeCount E adj z := by
        intro hz
        apply all
        intro x
        by_cases h : x=z
        · simpa [h] using hz
        · exact outside x h
      let E' := E.without z
      let a' := deleteAdj adj z
      let c' (x : Deleted z) := col x.val
      have he' : E'.vertices.length = m-1 := (E.without_length z).trans (congrArg (fun k : Nat => k-1) eq)
      have nonempty' : 0 < E'.vertices.length := by omega
      obtain ⟨w,_⟩ := List.exists_mem_of_length_pos nonempty'
      have upper := List.length_filter_le (edgeBit adj w.val) E.vertices
      have wl := outside w.val w.property
      change 3 ≤ (neighbors E adj w.val).length at wl
      change (neighbors E adj w.val).length ≤ E.vertices.length at upper
      have size' : 2 ≤ E'.vertices.length := by omega
      have small' : E'.vertices.length < m := by omega
      have under' : E'.vertices.length < bound := by omega
      have sb' : Symm a' := fun {_ _} ee => symm ee
      have cb' : ∀ ⦃x y⦄, a' x y → c' x ≠ c' y := fun {_ _} ee => bip ee
      have av' : Avoids a' F := deleted_avoids av z
      have lower (x : Deleted z) : 2 ≤ degreeCount E' a' x := by
        have h := delete_degree_exact E adj z x
        have d := outside x.val x.property
        have k := bitStep_bound (edgeBit adj x.val z)
        change degreeCount E adj x.val = degreeCount E' a' x + _ at h
        omega
      have adjacent (x : Deleted z) (bad : ¬3 ≤ degreeCount E' a' x) : adj z x.val := by
        apply symm
        apply Classical.byContradiction
        intro hh
        have he : ¬edgeBit adj x.val z = true := fun hx => hh (edgeBit_step.mp hx)
        have h := delete_degree_exact E adj z x
        rw [if_neg he,Nat.add_zero] at h
        apply bad
        change 3 ≤ degreeCount (E.without z) (deleteAdj adj z) x
        rw [←h]
        exact outside x.val x.property
      by_cases done : ∀ x, 3 ≤ degreeCount E' a' x
      · exact candidate_of_degree E' nonempty' under' a' sb' (fun x ee => (cb' ee) rfl)
          (fun x => (deg3_count_iff E' a' x).mp (done x)) av'
      · obtain ⟨x,hx⟩ := Classical.not_forall.mp done
        by_cases second : ∃ y, y ≠ x ∧ ¬3 ≤ degreeCount E' a' y
        · obtain ⟨y,yx,hy⟩ := second
          have zx := adjacent x hx
          have zy := adjacent y hy
          have xy' : x.val ≠ y.val := fun e => yx (Subtype.ext e.symm)
          have same : c' x = c' y := by
            have xcol := bip zx
            have ycol := bip zy
            change col x.val = col y.val
            cases h : col z <;> cases h' : col x.val <;> cases h'' : col y.val <;> simp_all
          have rest (t : Deleted z) (tx : t ≠ x) (ty : t ≠ y) : Deg3 a' t := by
            apply (deg3_count_iff E' a' t).mp
            apply Classical.byContradiction
            intro ht
            have zt := adjacent t ht
            have d : Deg3 adj z := ⟨x.val,y.val,t.val,xy',
              fun e => tx (Subtype.ext e.symm),fun e => ty (Subtype.ext e.symm),zx,zy,zt⟩
            exact zSmall ((deg3_count_iff E adj z).mpr d)
          obtain ⟨ss,lp,dd,aa⟩ := two_same_colour_repair len cb' sb' av' same (Ne.symm yx)
            ((deg2_count_iff E' a' x).mp (lower x)) ((deg2_count_iff E' a' y).mp (lower y)) rest
          exact candidate_of_degree E' nonempty' under' _ ss lp dd aa
        · have others (t : Deleted z) (tx : t ≠ x) : 3 ≤ degreeCount E' a' t := by
            apply Classical.byContradiction
            exact fun hh => second ⟨t,tx,hh⟩
          exact ih E'.vertices.length small' E' a' c' rfl size' under' sb' cb' av'
            ⟨x,by have := lower x; omega,others⟩

/-- A finite bipartite subgraph of strictly smaller order cannot have just
    one positive-degree deficiency in a global minimum. -/
theorem minimal_excludes_one_defect {n bound : Nat} {adj : Fin n → Fin n → Prop}
    {col : Fin n → Bool} {F : Nat → Prop} (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0)
    (hs : 2 ≤ n) (small : n < bound) (symm : Symm adj)
    (bip : ∀ ⦃x y⦄, adj x y → col x ≠ col y) (av : Avoids adj F)
    (minimal : ¬ SmallerCounterexample bound F)
    (defic : ∃ z, 1 ≤ degreeCount (VertexList.ofFin n) adj z ∧
      ∀ x, x ≠ z → 3 ≤ degreeCount (VertexList.ofFin n) adj x) : False :=
  minimal (one_defect_smaller len n (VertexList.ofFin n) adj col (VertexList.ofFin_length n) hs small symm bip av defic)

#print axioms VertexList.renumber
#print axioms one_defect_smaller
#print axioms minimal_excludes_one_defect

end Fusion
end Erdos64
