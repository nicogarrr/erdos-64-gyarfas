import Erdos64OneDefect

namespace Erdos64
namespace Fusion

variable {V : Type}

private def VertexList.along {W : Type} (E : VertexList V) (f : V → W) (fi : Inj f)
    (onto : ∀ y, ∃ x, f x = y) : VertexList W where
  vertices := E.vertices.map f
  nodup := List.Pairwise.map f (fun _ _ h e => h (fi e)) E.nodup
  all y := by
    obtain ⟨x,h⟩ := onto y
    exact List.mem_map.mpr ⟨x,E.all x,h⟩

private theorem fuse_opposite_candidate [DecidableEq V] {bound : Nat} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (E : VertexList V) (small : E.vertices.length < bound)
    {adj : V → V → Prop} {c : V → Bool} (ss : Symm adj)
    (bip : ∀ ⦃x y⦄, adj x y → c x ≠ c y) (av : Avoids adj F)
    {u v : V} (opp : c u ≠ c v) (notEdge : ¬adj u v)
    (du : Deg2 adj u) (dv : Deg2 adj v) (rest : ∀ x, x ≠ u → x ≠ v → Deg3 adj x) :
    SmallerCounterexample bound F := by
  have uv : u ≠ v := fun e => opp (congrArg c e)
  let f (x : Deleted v) := mergeMap u v x.val
  have fi : Inj f := by
    intro x y e
    have xnv := x.property
    have ynv := y.property
    by_cases xu : x.val = u <;> by_cases yu : y.val = u
    · exact Subtype.ext (xu.trans yu.symm)
    · have hp : ¬(y.val = u ∨ y.val = v) := fun b => b.elim yu ynv
      simp [f,mergeMap,xu,hp] at e
    · have hp : ¬(x.val = u ∨ x.val = v) := fun b => b.elim xu xnv
      simp [f,mergeMap,yu,hp] at e
    · have hp : ¬(x.val = u ∨ x.val = v) := fun b => b.elim xu xnv
      have hq : ¬(y.val = u ∨ y.val = v) := fun b => b.elim yu ynv
      exact Subtype.ext (by simpa [f,mergeMap,hp,hq] using e)
  have fo (x : MergedVertex u v) : ∃ y, f y = x := by
    cases x with
    | none => exact ⟨⟨u,uv⟩,by simp [f,mergeMap]⟩
    | some x =>
      have hn : ¬(x.val = u ∨ x.val = v) := fun h => h.elim x.property.1 x.property.2
      exact ⟨⟨x.val,x.property.2⟩,by simp [f,mergeMap,hn]⟩
  let EE := (E.without v).along f fi fo
  have size : EE.vertices.length = E.vertices.length-1 := by
    change ((E.without v).vertices.map f).length = E.vertices.length-1
    rw [List.length_map,E.without_length]
  let g := QuotAdj (mergeMap u v) adj
  have sp : Symm g := by
    rintro x y ⟨a,b,ha,hb,edge⟩
    exact ⟨b,a,hb,ha,ss edge⟩
  have rev : ¬adj v u := fun e => notEdge (ss e)
  have lp (x : MergedVertex u v) : ¬g x x := merge_opposite_loopless bip notEdge rev x
  have dd (x : MergedVertex u v) : Deg3 g x := by
    cases x with
    | none =>
      obtain ⟨n,_,_,e,_⟩ := dv
      exact merged_deg3 bip opp notEdge rev du ⟨n,e⟩
    | some x =>
      have hn : ¬(x.val = u ∨ x.val = v) := fun e => e.elim x.property.1 x.property.2
      have he : mergeMap u v x.val = some x := by simp [mergeMap,hn]
      rw [←he]
      exact deg3_preserved bip opp (rest x.val x.property.1 x.property.2)
  have no : Avoids g F := by
    intro k hk cyc
    have le := (len k hk).1
    exact av k hk (merge_opposite_evenCycle bip opp (by omega) (len k hk).2 cyc)
  exact candidate_of_degree EE (List.length_pos_of_mem (EE.all none)) (by omega) g sp lp dd no

private theorem edgeBit_ok {adj : V → V → Prop} {x y : V} : edgeBit adj x y = true ↔ adj x y :=
  @decide_eq_true_iff (adj x y) (Classical.propDecidable _)

private theorem fourIndex (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hl := i.isLt
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private def cycle4Vert (u v w x : V) (i : Fin 4) : V :=
  if i=0 then u else if i=1 then v else if i=2 then w else x

private theorem square_cycle {adj : V → V → Prop} {u v w x : V}
    (uv : u≠v) (uw : u≠w) (ux : u≠x) (vw : v≠w) (vx : v≠x) (wx : w≠x)
    (euv : adj u v) (evw : adj v w) (ewx : adj w x) (exu : adj x u) : HasCycle 4 adj := by
  refine ⟨cycle4Vert u v w x,?_,?_⟩
  · intro i j e
    rcases fourIndex i with rfl|rfl|rfl|rfl <;> rcases fourIndex j with rfl|rfl|rfl|rfl <;>
      simp [cycle4Vert] at e ⊢ <;>
      first | contradiction | exact uv e.symm | exact uw e.symm | exact ux e.symm |
        exact vw e.symm | exact vx e.symm | exact wx e.symm
  · intro i
    rcases fourIndex i with rfl|rfl|rfl|rfl
    · exact euv
    · exact evw
    · exact ewx
    · exact exu

private theorem two_neighbors_exact [DecidableEq V] (E : VertexList V) {adj : V → V → Prop}
    {x a b : V} (d : degreeCount E adj x = 2) (ab : a≠b) (ha : adj x a) (hb : adj x b) :
    ∀ z, adj x z → z=a ∨ z=b := by
  intro z ez
  by_cases za : z=a
  · exact Or.inl za
  · by_cases zb : z=b
    · exact Or.inr zb
    · have bad := (deg3_count_iff E adj x).mpr ⟨a,b,z,ab,Ne.symm za,Ne.symm zb,ha,hb,ez⟩
      omega

private theorem pick_other {adj : V → V → Prop} {u v : V} (d : Deg2 adj u) :
    ∃ x, x≠v ∧ adj u x := by
  obtain ⟨a,b,ab,ha,hb⟩ := d
  by_cases h : a=v
  · exact ⟨b,fun e => ab (h.trans e.symm),hb⟩
  · exact ⟨a,h,ha⟩

/-- If the two opposite-colour degree-two defects are adjacent, delete both
    before fusing their other neighbours. Avoidance of C4 gives the required
    nonadjacency of the latter pair. -/
theorem opposite_adjacent_defects_smaller [DecidableEq V] {bound : Nat} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (four : F 4) (E : VertexList V) (small : E.vertices.length < bound)
    {adj : V → V → Prop} {c : V → Bool} (ss : Symm adj)
    (bip : ∀ ⦃x y⦄, adj x y → c x ≠ c y) (av : Avoids adj F)
    {u v : V} (edge : adj u v) (du : degreeCount E adj u = 2) (dv : degreeCount E adj v = 2)
    (rest : ∀ x, x ≠ u → x ≠ v → 3 ≤ degreeCount E adj x) : SmallerCounterexample bound F := by
  have opp := bip edge
  have uv : u≠v := fun e => opp (congrArg c e)
  have nol (x : V) : ¬adj x x := fun e => (bip e) rfl
  obtain ⟨a,av',ea⟩ := pick_other (v := v) ((deg2_count_iff E adj u).mp (by omega))
  obtain ⟨b,bu',eb⟩ := pick_other (v := u) ((deg2_count_iff E adj v).mp (by omega))
  have au : a≠u := fun e => nol u (e ▸ ea)
  have bv : b≠v := fun e => nol v (e ▸ eb)
  have colors : c a ≠ c b := by
    have c1 := bip ea
    have c2 := bip eb
    cases h : c u <;> cases h' : c v <;> cases h'' : c a <;> cases h''' : c b <;> simp_all
  have ab : a≠b := fun e => colors (congrArg c e)
  have notAB : ¬adj a b := by
    intro e
    exact av 4 four (square_cycle uv (Ne.symm bu') (Ne.symm au) (Ne.symm bv) (Ne.symm av') (Ne.symm ab)
      edge eb (ss e) (ss ea))
  have eu := two_neighbors_exact E du (Ne.symm av') edge ea
  have ev := two_neighbors_exact E dv (Ne.symm bu') (ss edge) eb
  let EU := E.without u
  let eV : Deleted u := ⟨v,Ne.symm uv⟩
  let ER := EU.without eV
  let ar := deleteAdj (deleteAdj adj u) eV
  let base (x : Deleted eV) := x.val.val
  let cr (x : Deleted eV) := c (base x)
  have notU (x : Deleted eV) : base x ≠ u := x.val.property
  have notV (x : Deleted eV) : base x ≠ v := fun eq => x.property (Subtype.ext eq)
  let aa : Deleted eV := ⟨⟨a,au⟩,fun e => av' (congrArg Subtype.val e)⟩
  let bb : Deleted eV := ⟨⟨b,bu'⟩,fun e => bv (congrArg Subtype.val e)⟩
  have hs : ER.vertices.length < bound := by
    change (EU.without eV).vertices.length < bound
    rw [VertexList.without_length]
    have h : EU.vertices.length = E.vertices.length-1 := E.without_length u
    omega
  have losses (x : Deleted eV) :
      degreeCount E adj (base x) = degreeCount ER ar x +
        (if edgeBit adj (base x) v then 1 else 0) + (if edgeBit adj (base x) u then 1 else 0) := by
    have h1 := delete_degree_exact E adj u x.val
    have h2 := delete_degree_exact EU (deleteAdj adj u) eV x
    change degreeCount E adj (base x) = degreeCount EU (deleteAdj adj u) x.val + _ at h1
    rw [h1,h2]
    rfl
  have lossBound (x : Deleted eV) :
      (if edgeBit adj (base x) v then (1:Nat) else 0) + (if edgeBit adj (base x) u then 1 else 0) ≤ 1 := by
    cases hv : edgeBit adj (base x) v <;> cases hu : edgeBit adj (base x) u
    · decide
    · decide
    · decide
    · have p := bip (edgeBit_ok.mp hv)
      have q := bip (edgeBit_ok.mp hu)
      have eq : c u = c v := by
        cases h : c (base x) <;> cases h' : c u <;> cases h'' : c v <;> simp_all
      exact False.elim (opp eq)
  have lower (x : Deleted eV) : Deg2 ar x := by
    apply (deg2_count_iff ER ar x).mp
    have e := losses x
    have h := lossBound x
    have d := rest (base x) (notU x) (notV x)
    omega
  have other (x : Deleted eV) (xa : x≠aa) (xb : x≠bb) : Deg3 ar x := by
    have noU : ¬ adj (base x) u := by
      intro e
      rcases eu (base x) (ss e) with h | h
      · exact notV x h
      · exact xa (Subtype.ext (Subtype.ext h))
    have noV : ¬ adj (base x) v := by
      intro e
      rcases ev (base x) (ss e) with h | h
      · exact notU x h
      · exact xb (Subtype.ext (Subtype.ext h))
    apply (deg3_count_iff ER ar x).mp
    have h := losses x
    simp only [if_neg (fun e => noU (edgeBit_ok.mp e)),if_neg (fun e => noV (edgeBit_ok.mp e)),
      Nat.add_zero] at h
    rw [←h]
    exact rest (base x) (notU x) (notV x)
  have sy : Symm ar := fun {_ _} e => ss e
  have bi : ∀ ⦃x y⦄, ar x y → cr x ≠ cr y := fun {_ _} e => bip e
  have avoid' : Avoids ar F := deleted_avoids (deleted_avoids av u) eV
  exact fuse_opposite_candidate len ER hs sy bi avoid' (u:=aa) (v:=bb) colors notAB
    (lower aa) (lower bb) other

/-- The full order-free deficit-two exclusion for a strictly smaller
    non-singleton bipartite graph. F must contain 4 and only contain even
    lengths of at least 3. -/
theorem two_deficit_smaller [DecidableEq V] {bound : Nat} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (four : F 4)
    (E : VertexList V) (hs : 2 ≤ E.vertices.length) (small : E.vertices.length < bound)
    {adj : V → V → Prop} {c : V → Bool} (sy : Symm adj)
    (bip : ∀ ⦃x y⦄, adj x y → c x ≠ c y) (av : Avoids adj F)
    (deficit : DeficitAtMostTwo (degreeCount E adj)) : SmallerCounterexample bound F := by
  rcases deficit with no | one | ⟨u,v,uv,du,dv,rest⟩
  · exact candidate_of_degree E (by omega) small adj sy (fun x e => (bip e) rfl)
      (fun x => (deg3_count_iff E adj x).mp (no x)) av
  · exact one_defect_smaller len _ E adj c rfl hs small sy bip av one
  · by_cases high : 3 ≤ degreeCount E adj u
    · apply one_defect_smaller len _ E adj c rfl hs small sy bip av
      refine ⟨v,by omega,?_⟩
      intro x hv
      by_cases eq : x=u
      · simpa [eq] using high
      · exact rest x eq hv
    · by_cases high' : 3 ≤ degreeCount E adj v
      · apply one_defect_smaller len _ E adj c rfl hs small sy bip av
        refine ⟨u,by omega,?_⟩
        intro x hu
        by_cases eq : x=v
        · simpa [eq] using high'
        · exact rest x hu eq
      · by_cases same : c u = c v
        · obtain ⟨ss,lp,dd,aa⟩ := two_same_colour_repair len bip sy av same uv
            ((deg2_count_iff E adj u).mp du) ((deg2_count_iff E adj v).mp dv)
            (fun x hx hy => (deg3_count_iff E adj x).mp (rest x hx hy))
          exact candidate_of_degree E (by omega) small _ ss lp dd aa
        · by_cases edge : adj u v
          · exact opposite_adjacent_defects_smaller len four E small sy bip av edge (by omega) (by omega) rest
          · exact fuse_opposite_candidate len E small sy bip av same edge
              ((deg2_count_iff E adj u).mp du) ((deg2_count_iff E adj v).mp dv)
              (fun x hx hy => (deg3_count_iff E adj x).mp (rest x hx hy))

#print axioms opposite_adjacent_defects_smaller
#print axioms two_deficit_smaller

end Fusion
end Erdos64
