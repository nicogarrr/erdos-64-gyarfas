import Erdos64TwoDeficit

namespace Erdos64
namespace Fusion

variable {V : Type}

private theorem edgeBit_true {adj : V → V → Prop} {x y : V} : edgeBit adj x y = true ↔ adj x y :=
  @decide_eq_true_iff (adj x y) (Classical.propDecidable _)

private theorem simple_degree_bound [DecidableEq V] (E : VertexList V) {adj : V → V → Prop}
    {c : V → Bool} (bip : ∀ ⦃x y⦄, adj x y → c x ≠ c y) (x : V) :
    degreeCount E adj x ≤ E.vertices.length-1 := by
  have hx : x ∉ neighbors E adj x := fun h => (bip ((neighbor_iff E adj x x).mp h)) rfl
  have e : (neighbors E adj x).erase x = neighbors E adj x := List.erase_eq_self_iff.mpr hx
  change (neighbors E adj x).length ≤ E.vertices.length-1
  rw [← e]
  unfold neighbors
  rw [List.erase_filter,← List.length_erase_of_mem (E.all x)]
  exact List.length_filter_le _ _

private def partitionList {a b : Nat} (f : Fin a → V) (g : Fin b → V) (fi : Inj f) (gi : Inj g)
    (disj : ∀ i j, f i ≠ g j) (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z)) : VertexList V where
  vertices := (VertexList.ofFin a).vertices.map f ++ (VertexList.ofFin b).vertices.map g
  nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.map f (fun _ _ h e => h (fi e)) (VertexList.ofFin a).nodup,
      List.Pairwise.map g (fun _ _ h e => h (gi e)) (VertexList.ofFin b).nodup,?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact disj i j
  all z := by
    apply List.mem_append.mpr
    rcases cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl (List.mem_map_of_mem f ((VertexList.ofFin a).all x))
    · exact Or.inr (List.mem_map_of_mem g ((VertexList.ofFin b).all y))

private theorem nodup_subset_len [DecidableEq V] {xs ys : List V} (nx : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have mh : x ∈ ys := sub (List.mem_cons_self _ _)
    have htail := ih (List.nodup_cons.mp nx).2 (ys:=ys.erase x) (by
      intro z hz
      have ne : z≠x := fun e => (List.nodup_cons.mp nx).1 (e ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hz)))
    have hp := List.length_pos_of_mem mh
    rw [List.length_erase_of_mem mh] at htail
    simp only [List.length_cons]
    omega

private theorem memThree (i : Fin 3) : i ∈ ([0,1,2] : List (Fin 3)) := by
  have hi := i.isLt
  have e : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases e with h | h | h
  · rw [show i=0 from Fin.ext h]; decide
  · rw [show i=1 from Fin.ext h]; decide
  · rw [show i=2 from Fin.ext h]; decide

private theorem bool3_length (f : Fin 3 → Bool) :
    (([0,1,2] : List (Fin 3)).filter f).length =
      (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> simp [List.filter,h0,h1,h2]

private theorem three_list_length {a : Nat} (lport : Fin 3 → Fin a) (x : Fin a) :
    (([0,1,2] : List (Fin 3)).filter (fun i => decide (x = lport i))).length =
      endpointHit x (lport 0) + endpointHit x (lport 1) + endpointHit x (lport 2) := by
  rw [bool3_length]
  simp only [decide_eq_true_eq,endpointHit]

/-- The graph adapter for the three incidences. The cut listing can repeat
    either endpoint; only coverage of all crossing edges is required. -/
theorem three_edge_degree_bound {a b : Nat} {adj : V → V → Prop}
    (E0 : VertexList V) (f : Fin a → V) (g : Fin b → V) (fi : Inj f) (gi : Inj g)
    (disj : ∀ i j, f i ≠ g j) (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (lport : Fin 3 → Fin a) (rport : Fin 3 → Fin b)
    (cross : ∀ x y, adj (f x) (g y) → ∃ i, lport i = x ∧ rport i = y) (x : Fin a) :
    degreeCount E0 adj (f x) ≤ degreeCount (VertexList.ofFin a) (Induced adj f) x +
      endpointHit x (lport 0) + endpointHit x (lport 1) + endpointHit x (lport 2) := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  let E := partitionList f g fi gi disj cover
  let right (y : Fin b) := edgeBit adj (f x) (g y)
  let L := (VertexList.ofFin b).vertices.filter right
  let R := (([0,1,2] : List (Fin 3)).filter (fun i => decide (x = lport i))).map rport
  have hh : degreeCount E0 adj (f x) ≤ degreeCount E adj (f x) := by
    have ns : (neighbors E0 adj (f x)).Nodup :=
      List.Nodup.sublist (List.filter_sublist _) E0.nodup
    exact nodup_subset_len ns (fun {y} h => (neighbor_iff E adj (f x) y).mpr
      ((neighbor_iff E0 adj (f x) y).mp h))
  have split : degreeCount E adj (f x) = degreeCount (VertexList.ofFin a) (Induced adj f) x + L.length := by
    unfold degreeCount neighbors
    change (((VertexList.ofFin a).vertices.map f ++ (VertexList.ofFin b).vertices.map g).filter
      (edgeBit adj (f x))).length = _
    rw [List.filter_append,List.length_append,List.filter_map,List.filter_map,List.length_map,List.length_map]
    rfl
  have sub : L ⊆ R := by
    intro y hy
    have adjxy : adj (f x) (g y) := edgeBit_true.mp (List.mem_filter.mp hy).2
    obtain ⟨i,hi,ry⟩ := cross x y adjxy
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨memThree i,decide_eq_true hi.symm⟩,ry⟩
  have nL : L.Nodup := List.Nodup.sublist (List.filter_sublist _) (VertexList.ofFin b).nodup
  have hLR := nodup_subset_len nL sub
  have hR : R.length = endpointHit x (lport 0) + endpointHit x (lport 1) + endpointHit x (lport 2) := by
    change (List.map rport _).length = _
    rw [List.length_map,three_list_length]
  omega

/-- Lower bound on the ambient degree combined with the cut incidence count. -/
theorem three_edge_degree_supply {a b : Nat} {adj : V → V → Prop}
    (degree : ∀ z, Deg3 adj z) (f : Fin a → V) (g : Fin b → V) (fi : Inj f) (gi : Inj g)
    (disj : ∀ i j, f i ≠ g j) (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (lport : Fin 3 → Fin a) (rport : Fin 3 → Fin b)
    (cross : ∀ x y, adj (f x) (g y) → ∃ i, lport i = x ∧ rport i = y) (x : Fin a) :
    3 ≤ degreeCount (VertexList.ofFin a) (Induced adj f) x +
      endpointHit x (lport 0) + endpointHit x (lport 1) + endpointHit x (lport 2) := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  let E := partitionList f g fi gi disj cover
  exact Nat.le_trans ((deg3_count_iff E adj (f x)).mpr (degree (f x)))
    (three_edge_degree_bound E f g fi gi disj cover lport rport cross x)

private theorem partition_size {n a b : Nat} {f : Fin a → Fin n} {g : Fin b → Fin n}
    (fi : Inj f) (gi : Inj g) (disj : ∀ i j, f i ≠ g j)
    (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z)) : a+b=n := by
  let E := partitionList f g fi gi disj cover
  have sz : E.vertices.length = a+b := by
    change ((VertexList.ofFin a).vertices.map f ++ (VertexList.ofFin b).vertices.map g).length = a+b
    rw [List.length_append,List.length_map,List.length_map,VertexList.ofFin_length,VertexList.ofFin_length]
  have p := nodup_subset_len E.nodup (ys:=(VertexList.ofFin n).vertices) (fun {_} _ => (VertexList.ofFin n).all _)
  have q := nodup_subset_len (VertexList.ofFin n).nodup (ys:=E.vertices) (fun {_} _ => E.all _)
  rw [VertexList.ofFin_length,sz] at p q
  omega

private theorem shore_balance {a bound : Nat} {F : Nat → Prop} (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0)
    (four : F 4) (minimal : ¬ SmallerCounterexample bound F) {adj : Fin a → Fin a → Prop} {c : Fin a → Bool}
    (symm : Symm adj) (bip : ∀ ⦃x y⦄, adj x y → c x ≠ c y) (av : Avoids adj F)
    (hs : 2 ≤ a) (small : a < bound) (p q r : Fin a)
    (supply : ∀ x, 3 ≤ degreeCount (VertexList.ofFin a) adj x + endpointHit x p + endpointHit x q + endpointHit x r) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      degreeCount (VertexList.ofFin a) adj p = 2 ∧ degreeCount (VertexList.ofFin a) adj q = 2 ∧
      degreeCount (VertexList.ofFin a) adj r = 2 ∧
      ∀ x, x ≠ p → x ≠ q → x ≠ r → 3 ≤ degreeCount (VertexList.ofFin a) adj x := by
  let E := VertexList.ofFin a
  let d := degreeCount E adj
  have hE : E.vertices.length = a := VertexList.ofFin_length a
  have hbound (x : Fin a) : d x ≤ a-1 := by simpa only [← hE] using simple_degree_bound E bip x
  have remains := shore_remaining_at_least_two d p q r hs hbound supply
  have no : ¬ DeficitAtMostTwo d := fun h => minimal
    (two_deficit_smaller len four E (by omega) (by omega) symm bip av h)
  have noDeleted (z : Fin a) : ¬ DeficitAtMostTwo (degreeCount (E.without z) (deleteAdj adj z)) := by
    intro h
    have sz : (E.without z).vertices.length = a-1 := (E.without_length z).trans (congrArg (fun n : Nat => n-1) hE)
    exact minimal (two_deficit_smaller len four (E.without z) (by omega) (by omega)
      (fun {_ _} e => symm e) (c := fun x => c x.val) (fun {_ _} e => bip e) (deleted_avoids av z) h)
  refine saturated_three_edge_shore d p q r supply no ?_ ?_
  · intro z hz
    refine ⟨degreeCount (E.without z) (deleteAdj adj z),?_,noDeleted z⟩
    intro x
    have none : ¬ adj x.val z := by
      intro he
      have d1 := (deg1_count_iff E adj z).mpr ⟨x.val,symm he⟩
      change d z = 0 at hz
      change 1 ≤ d z at d1
      omega
    have e := delete_degree_exact E adj z x
    rw [if_neg (fun h => none (edgeBit_true.mp h)),Nat.add_zero] at e
    exact Nat.le_of_eq e
  · intro z hz
    have dz : 1 ≤ degreeCount E adj z := by change d z = 1 at hz; change 1 ≤ d z; omega
    obtain ⟨v,ev⟩ := (deg1_count_iff E adj z).mp dz
    have hv : v≠z := fun e => (bip ev) (congrArg c e).symm
    let w : Deleted z := ⟨v,hv⟩
    refine ⟨w,degreeCount (E.without z) (deleteAdj adj z),?_,noDeleted z⟩
    intro x
    have eq := delete_degree_exact E adj z x
    by_cases hx : edgeBit adj x.val z = true
    · have ex := symm (edgeBit_true.mp hx)
      have same : x = w := by
        apply Subtype.ext
        apply Classical.byContradiction
        intro ne
        have bad := (deg2_count_iff E adj z).mpr ⟨x.val,v,ne,ex,ev⟩
        change 2 ≤ d z at bad
        omega
      rw [if_pos hx] at eq
      simpa only [endpointHit,if_pos same] using Nat.le_of_eq eq
    · rw [if_neg hx,Nat.add_zero] at eq
      exact Nat.le_trans (Nat.le_of_eq eq) (Nat.le_add_right _ _)

/-- An actual bipartite non-singleton side of a three-edge separation in a
    global minimal counterexample has three distinct degree-two endpoints.
    The cut labels may initially repeat on either side. There is no half-order
    bound. The two vertex lists describe a partition, and the three indexed
    edges cover all crossing edges. -/
theorem minimal_bipartite_shore_three_distinct_ports {n a b : Nat} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (four : F 4) {adj : Fin n → Fin n → Prop}
    (degree : ∀ z, Deg3 adj z) (sy : Symm adj) (av : Avoids adj F) (minimal : ¬ SmallerCounterexample n F)
    (f : Fin a → Fin n) (g : Fin b → Fin n) (fi : Inj f) (gi : Inj g)
    (disj : ∀ i j, f i ≠ g j) (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (lport : Fin 3 → Fin a) (rport : Fin 3 → Fin b)
    (cross : ∀ x y, adj (f x) (g y) → ∃ i, lport i = x ∧ rport i = y)
    (nonsingle : 2 ≤ a) {c : Fin a → Bool}
    (bip : ∀ ⦃x y⦄, Induced adj f x y → c x ≠ c y) :
    lport 0 ≠ lport 1 ∧ lport 0 ≠ lport 2 ∧ lport 1 ≠ lport 2 ∧
    degreeCount (VertexList.ofFin a) (Induced adj f) (lport 0) = 2 ∧
    degreeCount (VertexList.ofFin a) (Induced adj f) (lport 1) = 2 ∧
    degreeCount (VertexList.ofFin a) (Induced adj f) (lport 2) = 2 ∧
    ∀ x, x ≠ lport 0 → x ≠ lport 1 → x ≠ lport 2 → 3 ≤ degreeCount (VertexList.ofFin a) (Induced adj f) x := by
  have sz := partition_size fi gi disj cover
  have pos := (rport 0).isLt
  have sa : Symm (Induced adj f) := fun {_ _} e => sy e
  have va : Avoids (Induced adj f) F := by
    intro k hk cyc
    exact av k hk (cycleTransfer f fi (fun {_ _} e => e) cyc)
  exact shore_balance len four minimal sa bip va nonsingle (by omega) _ _ _
    (three_edge_degree_supply degree f g fi gi disj cover lport rport cross)

/-- Each of the three ports in the previous theorem also has global degree
    exactly three: its internal degree is two and there is only one listed
    incidence at that port. -/
theorem minimal_bipartite_shore_ports_global_degree_three {n a b : Nat} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (four : F 4) {adj : Fin n → Fin n → Prop}
    (degree : ∀ z, Deg3 adj z) (sy : Symm adj) (av : Avoids adj F) (minimal : ¬ SmallerCounterexample n F)
    (f : Fin a → Fin n) (g : Fin b → Fin n) (fi : Inj f) (gi : Inj g)
    (disj : ∀ i j, f i ≠ g j) (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (lport : Fin 3 → Fin a) (rport : Fin 3 → Fin b)
    (cross : ∀ x y, adj (f x) (g y) → ∃ i, lport i = x ∧ rport i = y)
    (nonsingle : 2 ≤ a) {c : Fin a → Bool}
    (bip : ∀ ⦃x y⦄, Induced adj f x y → c x ≠ c y) :
    ∀ i, degreeCount (VertexList.ofFin n) adj (f (lport i)) = 3 := by
  obtain ⟨n01,n02,n12,d0,d1,d2,_⟩ := minimal_bipartite_shore_three_distinct_ports
    len four degree sy av minimal f g fi gi disj cover lport rport cross nonsingle bip
  intro i
  have lo := (deg3_count_iff (VertexList.ofFin n) adj _).mpr (degree (f (lport i)))
  have hi := three_edge_degree_bound (VertexList.ofFin n) f g fi gi disj cover lport rport cross (lport i)
  have il := i.isLt
  have casesI : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases casesI with he | he | he
  · have e : i=0 := Fin.ext he
    subst i
    simp [d0,endpointHit,n01,n02] at hi
    omega
  · have e : i=1 := Fin.ext he
    subst i
    simp [d1,endpointHit,Ne.symm n01,n12] at hi
    omega
  · have e : i=2 := Fin.ext he
    subst i
    simp [d2,endpointHit,Ne.symm n02,Ne.symm n12] at hi
    omega

#print axioms minimal_bipartite_shore_ports_global_degree_three
#print axioms three_edge_degree_supply
#print axioms minimal_bipartite_shore_three_distinct_ports

end Fusion
end Erdos64
