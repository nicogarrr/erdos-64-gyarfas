import Erdos64ThreeEdgeCut
import Erdos64DeficitAccounting

namespace Erdos64
namespace Fusion

variable {V : Type}

/-- An exhaustive enumeration without repeated labels. -/
structure VertexList (V : Type) where
  vertices : List V
  nodup : vertices.Nodup
  all : ∀ x, x ∈ vertices

private def listFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (listFin n).map Fin.succ

private theorem listFin_all : ∀ (n : Nat) (x : Fin n), x ∈ listFin n := by
  intro n
  induction n with
  | zero => intro x; exact Fin.elim0 x
  | succ n ih =>
    intro x
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y,rfl⟩
    · simp [listFin]
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem Fin.succ (ih y))

private theorem listFin_nodup : ∀ n, (listFin n).Nodup := by
  intro n
  induction n with
  | zero => simp [listFin]
  | succ n ih =>
    simp only [listFin,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,_,hx⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero x hx
    · exact List.Pairwise.map Fin.succ (fun _ _ h eq => h (Fin.succ_inj.mp eq)) ih

private theorem listFin_length : ∀ n, (listFin n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [listFin,ih]

def VertexList.ofFin (n : Nat) : VertexList (Fin n) := ⟨listFin n,listFin_nodup n,listFin_all n⟩

theorem VertexList.ofFin_length (n : Nat) : (VertexList.ofFin n).vertices.length = n := listFin_length n

noncomputable def edgeBit (adj : V → V → Prop) (x y : V) : Bool :=
  @decide (adj x y) (Classical.propDecidable _)

private theorem edgeBit_spec {adj : V → V → Prop} {x y : V} : edgeBit adj x y = true ↔ adj x y := by
  unfold edgeBit
  exact @decide_eq_true_iff (adj x y) (Classical.propDecidable _)

noncomputable def neighbors (E : VertexList V) (adj : V → V → Prop) (x : V) : List V :=
  E.vertices.filter (edgeBit adj x)

noncomputable def degreeCount (E : VertexList V) (adj : V → V → Prop) (x : V) : Nat :=
  (neighbors E adj x).length

theorem neighbor_iff (E : VertexList V) (adj : V → V → Prop) (x y : V) :
    y ∈ neighbors E adj x ↔ adj x y := by
  exact ⟨fun h => edgeBit_spec.mp (List.mem_filter.mp h).2,
    fun h => List.mem_filter.mpr ⟨E.all y,edgeBit_spec.mpr h⟩⟩

private theorem neighbors_nodup (E : VertexList V) (adj : V → V → Prop) (x : V) :
    (neighbors E adj x).Nodup := List.Nodup.sublist (List.filter_sublist _) E.nodup

theorem deg1_count_iff (E : VertexList V) (adj : V → V → Prop) (x : V) :
    1 ≤ degreeCount E adj x ↔ ∃ y, adj x y := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos h
    exact ⟨y,(neighbor_iff E adj x y).mp hy⟩
  · rintro ⟨y,hy⟩
    exact List.length_pos_of_mem ((neighbor_iff E adj x y).mpr hy)

private theorem two_of_list {l : List V} (hn : l.Nodup) (hl : 2 ≤ l.length) :
    ∃ a b, a ≠ b ∧ a ∈ l ∧ b ∈ l := by
  cases l with
  | nil => simp at hl
  | cons a tl =>
    cases tl with
    | nil => simp at hl
    | cons b tl =>
      have h := (List.nodup_cons.mp hn).1
      refine ⟨a,b,?_,List.mem_cons_self _ _,List.mem_cons_of_mem _ (List.mem_cons_self _ _)⟩
      intro e
      apply h
      rw [e]
      exact List.mem_cons_self _ _

private theorem three_of_list {l : List V} (hn : l.Nodup) (hl : 3 ≤ l.length) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l := by
  cases l with
  | nil => simp at hl
  | cons a tl =>
    have ht : 2 ≤ tl.length := by simpa using hl
    obtain ⟨b,c,bc,mb,mc⟩ := two_of_list (List.nodup_cons.mp hn).2 ht
    have h := (List.nodup_cons.mp hn).1
    exact ⟨a,b,c,fun e => h (e ▸ mb),fun e => h (e ▸ mc),bc,List.mem_cons_self _ _,
      List.mem_cons_of_mem _ mb,List.mem_cons_of_mem _ mc⟩

theorem deg2_count_iff [DecidableEq V] (E : VertexList V) (adj : V → V → Prop) (x : V) :
    2 ≤ degreeCount E adj x ↔ Deg2 adj x := by
  constructor
  · intro h
    obtain ⟨a,b,ab,ha,hb⟩ := two_of_list (neighbors_nodup E adj x) h
    exact ⟨a,b,ab,(neighbor_iff E adj x a).mp ha,(neighbor_iff E adj x b).mp hb⟩
  · rintro ⟨a,b,ab,ha,hb⟩
    have ma := (neighbor_iff E adj x a).mpr ha
    have mb := (neighbor_iff E adj x b).mpr hb
    have mb' := (List.mem_erase_of_ne (Ne.symm ab)).mpr mb
    have h1 := List.length_pos_of_mem mb'
    rw [List.length_erase_of_mem ma] at h1
    change 2 ≤ (neighbors E adj x).length
    omega

theorem deg3_count_iff [DecidableEq V] (E : VertexList V) (adj : V → V → Prop) (x : V) :
    3 ≤ degreeCount E adj x ↔ Deg3 adj x := by
  constructor
  · intro h
    obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := three_of_list (neighbors_nodup E adj x) h
    exact ⟨a,b,c,ab,ac,bc,(neighbor_iff E adj x a).mp ha,(neighbor_iff E adj x b).mp hb,
      (neighbor_iff E adj x c).mp hc⟩
  · rintro ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩
    have ma := (neighbor_iff E adj x a).mpr ha
    have mb := (neighbor_iff E adj x b).mpr hb
    have mc := (neighbor_iff E adj x c).mpr hc
    have mb' := (List.mem_erase_of_ne (Ne.symm ab)).mpr mb
    have mc' := (List.mem_erase_of_ne (Ne.symm ac)).mpr mc
    have mc'' := (List.mem_erase_of_ne (Ne.symm bc)).mpr mc'
    have h1 := List.length_pos_of_mem mc''
    rw [List.length_erase_of_mem mb',List.length_erase_of_mem ma] at h1
    change 3 ≤ (neighbors E adj x).length
    omega

private def toSurvivor [DecidableEq V] (E : VertexList V) (z : V)
    (x : {x : V // x ∈ E.vertices.erase z}) : {x : V // x ≠ z} :=
  ⟨x.val,(E.nodup.mem_erase_iff.mp x.property).1⟩

def VertexList.without [DecidableEq V] (E : VertexList V) (z : V) : VertexList {x : V // x ≠ z} where
  vertices := (E.vertices.erase z).attach.map (toSurvivor E z)
  nodup := by
    have hm : ((E.vertices.erase z).attach.map (toSurvivor E z)).map Subtype.val = E.vertices.erase z := by
      rw [List.map_map]
      exact List.attach_map_subtype_val _
    have he := List.Nodup.sublist (List.erase_sublist z E.vertices) E.nodup
    have h' : (((E.vertices.erase z).attach.map (toSurvivor E z)).map Subtype.val).Nodup := hm.symm ▸ he
    exact List.Pairwise.of_map (R := fun x y : {x : V // x ≠ z} => x ≠ y)
      (S := fun x y : V => x ≠ y) Subtype.val (fun _ _ h eq => h (congrArg Subtype.val eq)) h'
  all x := by
    have h : x.val ∈ E.vertices.erase z := (List.mem_erase_of_ne x.property).mpr (E.all x.val)
    exact List.mem_map.mpr ⟨⟨x.val,h⟩,List.mem_attach _ _,Subtype.ext rfl⟩

theorem VertexList.without_map [DecidableEq V] (E : VertexList V) (z : V) :
    (E.without z).vertices.map Subtype.val = E.vertices.erase z := by
  change ((E.vertices.erase z).attach.map (toSurvivor E z)).map Subtype.val = E.vertices.erase z
  rw [List.map_map]
  exact List.attach_map_subtype_val _

theorem VertexList.without_length [DecidableEq V] (E : VertexList V) (z : V) :
    (E.without z).vertices.length = E.vertices.length-1 := by
  rw [← List.length_erase_of_mem (E.all z),← E.without_map z,List.length_map]

abbrev Deleted (z : V) := {x : V // x ≠ z}

def deleteAdj (adj : V → V → Prop) (z : V) (x y : Deleted z) : Prop := adj x.val y.val

/-- Deletion removes exactly one from a neighbour's degree and nothing from
    a non-neighbour. This identifies all effects in the numerical shore lemma. -/
theorem delete_degree_exact [DecidableEq V] (E : VertexList V) (adj : V → V → Prop)
    (z : V) (x : Deleted z) :
    degreeCount E adj x.val = degreeCount (E.without z) (deleteAdj adj z) x +
      (if edgeBit adj x.val z then 1 else 0) := by
  have mapped : (neighbors (E.without z) (deleteAdj adj z) x).map Subtype.val =
      (neighbors E adj x.val).erase z := by
    unfold neighbors
    rw [List.erase_filter,← E.without_map z,List.filter_map]
    rfl
  have lens := congrArg List.length mapped
  rw [List.length_map] at lens
  unfold degreeCount
  rw [lens]
  by_cases he : adj x.val z
  · have hz := (neighbor_iff E adj x.val z).mpr he
    have hp := List.length_pos_of_mem hz
    rw [if_pos (edgeBit_spec.mpr he),List.length_erase_of_mem hz]
    omega
  · have hz : z ∉ neighbors E adj x.val := fun h => he ((neighbor_iff E adj x.val z).mp h)
    rw [if_neg (fun h => he (edgeBit_spec.mp h)),List.erase_eq_self_iff.mpr hz,Nat.add_zero]

/-- A checked finite renumbering for the graph after one vertex is deleted. -/
theorem deleted_renumber {n : Nat} (z : Fin n) :
    ∃ f : Deleted z → Fin (n-1), Inj f ∧ ∀ i, ∃ x, f x = i := by
  obtain ⟨f,fi,fo⟩ := glue_order_exact (a:=0) z
  have dst : 0+n-1=n-1 := by omega
  refine ⟨fun x => (f (.inr x)).cast dst,?_,?_⟩
  · intro x y h
    have h' : f (.inr x) = f (.inr y) := Fin.ext (congrArg (fun i : Fin (n-1) => i.val) h)
    exact Sum.inr.inj (fi h')
  · intro i
    obtain ⟨s,hs⟩ := fo (i.cast dst.symm)
    cases s with
    | inl x => exact Fin.elim0 x
    | inr x => exact ⟨x,Fin.ext (congrArg (fun i : Fin (0+n-1) => i.val) hs)⟩

theorem delete_nonempty {n : Nat} (z : Fin n) (hn : 2 ≤ n) : Nonempty (Deleted z) := by
  obtain ⟨_,_,onto⟩ := deleted_renumber z
  obtain ⟨x,_⟩ := onto ⟨0,by omega⟩
  exact ⟨x⟩

#print axioms deg2_count_iff
#print axioms deg3_count_iff
#print axioms delete_degree_exact
#print axioms deleted_renumber
#print axioms delete_nonempty

end Fusion
end Erdos64
