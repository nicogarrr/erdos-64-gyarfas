import Erdos64FusionPieces
import Erdos64OneVertexUnion

namespace Erdos64
namespace Fusion

variable {A B V : Type}

private theorem deg2_addEdge {adj : V → V → Prop} {u v x : V} (d : Deg2 adj x) :
    Deg2 (addEdge adj u v) x := by
  obtain ⟨a,b,ne,ha,hb⟩ := d
  exact ⟨a,b,ne,Or.inl ha,Or.inl hb⟩

private theorem deg3_addEdge {adj : V → V → Prop} {u v x : V} (d : Deg3 adj x) :
    Deg3 (addEdge adj u v) x := by
  obtain ⟨a,b,c,nab,nac,nbc,ha,hb,hc⟩ := d
  exact ⟨a,b,c,nab,nac,nbc,Or.inl ha,Or.inl hb,Or.inl hc⟩

/-- Adding the edge between the same-colour ports repairs both degrees. -/
theorem piece_after_same_color_edge {adj : V → V → Prop} {col : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) {u v w : V}
    (same : col u = col v) (du : Deg2 adj u) (dv : Deg2 adj v) (dw : Deg2 adj w)
    (others : ∀ x, x ≠ u → x ≠ v → x ≠ w → Deg3 adj x) :
    Deg2 (addEdge adj u v) w ∧ ∀ x, x ≠ w → Deg3 (addEdge adj u v) x := by
  refine ⟨deg2_addEdge dw,?_⟩
  intro x hx
  by_cases h : x = u
  · subst x
    obtain ⟨a,b,nab,ha,hb⟩ := du
    have nav : a ≠ v := fun e => (bip ha) (same.trans (congrArg col e).symm)
    have nbv : b ≠ v := fun e => (bip hb) (same.trans (congrArg col e).symm)
    exact ⟨a,b,v,nab,nav,nbv,Or.inl ha,Or.inl hb, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  · by_cases h' : x = v
    · subst x
      obtain ⟨a,b,nab,ha,hb⟩ := dv
      have nau : a ≠ u := fun e => (bip ha) (same.symm.trans (congrArg col e).symm)
      have nbu : b ≠ u := fun e => (bip hb) (same.symm.trans (congrArg col e).symm)
      exact ⟨a,b,u,nab,nau,nbu,Or.inl ha,Or.inl hb, Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · exact deg3_addEdge (others x h h' hx)

/-- Of three Boolean colours, some two coincide. The remaining port is listed
    separately in each branch of this disjunction. -/
theorem choose_same_ports (col : V → Bool) (u v w : V) :
    col u = col v ∨ col u = col w ∨ col v = col w := by
  cases (col u) <;> cases (col v) <;> cases (col w) <;> decide

abbrev GlueVertex (b0 : B) (A : Type) := Sum A {b : B // b ≠ b0}

def embedR [DecidableEq B] (a0 : A) (b0 : B) (b : B) : GlueVertex b0 A :=
  if e : b = b0 then .inl a0 else .inr ⟨b,e⟩

theorem embedR_inj [DecidableEq B] (a0 : A) (b0 : B) : Inj (embedR a0 b0) := by
  intro a b e
  by_cases ha : a = b0 <;> by_cases hb : b = b0
  · exact ha.trans hb.symm
  · simp [embedR,ha,hb] at e
  · simp [embedR,ha,hb] at e
  · simpa [embedR,ha,hb] using e

private theorem overlap [DecidableEq B] {a0 a : A} {b0 b : B}
    (h : Sum.inl a = embedR a0 b0 b) : a = a0 ∧ b = b0 := by
  by_cases hb : b=b0
  · exact ⟨by simpa [embedR,hb] using h,hb⟩
  · simp [embedR,hb] at h

def GlueAdj [DecidableEq B] (a : A → A → Prop) (b : B → B → Prop) (a0 : A) (b0 : B)
    (x y : GlueVertex b0 A) : Prop :=
  QuotAdj Sum.inl a x y ∨ QuotAdj (embedR a0 b0) b x y

theorem glue_cycles [DecidableEq B] {a : A → A → Prop} {b : B → B → Prop}
    {a0 : A} {b0 : B} (hn : 0 < n) (h : HasCycle n (GlueAdj a b a0 b0)) :
    HasCycle n a ∨ HasCycle n b :=
  one_vertex_union_cycles Sum.inl (embedR a0 b0) (fun {_ _} e => Sum.inl.inj e)
    (embedR_inj a0 b0) (.inl a0) (fun {_ _} e => congrArg Sum.inl (overlap e).1) hn h

private theorem deg3_map {A U : Type} {a : A → A → Prop} {k : U → U → Prop}
    (f : A → U) (hi : Inj f) (he : ∀ ⦃x y⦄, a x y → k (f x) (f y))
    {x : A} (d : Deg3 a x) : Deg3 k (f x) := by
  obtain ⟨i,j,l,nij,nil,njl,ei,ej,el⟩ := d
  exact ⟨f i,f j,f l,fun e => nij (hi e),fun e => nil (hi e),fun e => njl (hi e),he ei,he ej,he el⟩

/-- Gluing the two terminals restores minimum degree three. -/
theorem glue_min_deg3 [DecidableEq B] {a : A → A → Prop} {b : B → B → Prop} {a0 : A} {b0 : B}
    (noLoopB : ¬ b b0 b0) (da : Deg2 a a0) (db : Deg2 b b0)
    (ra : ∀ x, x ≠ a0 → Deg3 a x) (rb : ∀ y, y ≠ b0 → Deg3 b y) :
    ∀ x, Deg3 (GlueAdj a b a0 b0) x := by
  have heA ⦃i j : A⦄ (e : a i j) : GlueAdj a b a0 b0 (.inl i) (.inl j) := Or.inl ⟨i,j,rfl,rfl,e⟩
  have heB ⦃i j : B⦄ (e : b i j) : GlueAdj a b a0 b0 (embedR a0 b0 i) (embedR a0 b0 j) :=
    Or.inr ⟨i,j,rfl,rfl,e⟩
  intro x
  cases x with
  | inl x =>
    by_cases hx : x = a0
    · subst x
      obtain ⟨i,j,nij,ei,ej⟩ := da
      obtain ⟨l,_,_,el,_⟩ := db
      have hne : l ≠ b0 := fun e => noLoopB (e ▸ el)
      have h0 : embedR a0 b0 b0 = Sum.inl a0 := by simp [embedR]
      have eL := heB el
      rw [h0] at eL
      exact ⟨.inl i,.inl j,embedR a0 b0 l,fun e => nij (Sum.inl.inj e),
        fun e => hne (overlap e).2,fun e => hne (overlap e).2,heA ei,heA ej,eL⟩
    · exact deg3_map Sum.inl (fun {_ _} e => Sum.inl.inj e) (fun {_ _} e => heA e) (ra x hx)
  | inr y =>
    have he : embedR a0 b0 y.val = Sum.inr y := by simp [embedR,y.property]
    rw [←he]
    exact deg3_map (embedR a0 b0) (embedR_inj a0 b0) (fun {_ _} e => heB e) (rb y.val y.property)

private theorem added_loopless {adj : V → V → Prop} {col : V → Bool} {u v : V}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) (hd : u ≠ v) (x : V) : ¬ addEdge adj u v x x := by
  rintro (h|⟨e,f⟩|⟨f,e⟩)
  · exact (bip h) rfl
  · exact hd (e.symm.trans f)
  · exact hd (e.symm.trans f)

private theorem glue_loopless [DecidableEq B] {a : A → A → Prop} {b : B → B → Prop}
    {a0 : A} {b0 : B} (la : ∀ x, ¬ a x x) (lb : ∀ y, ¬ b y y) :
    ∀ z, ¬ GlueAdj a b a0 b0 z z := by
  rintro z (⟨i,j,hi,hj,e⟩ | ⟨i,j,hi,hj,e⟩)
  · have hij := Sum.inl.inj (hi.trans hj.symm)
    exact la i (hij.symm ▸ e)
  · have hij := embedR_inj a0 b0 (hi.trans hj.symm)
    exact lb i (hij.symm ▸ e)

private theorem dropIndex_bounded {n : Nat} (p x : Fin n) (ne : x ≠ p) :
    (if x.val < p.val then x.val else x.val-1) < n-1 := by
  have h1 := x.isLt
  have h2 := p.isLt
  have hv : x.val ≠ p.val := fun h => ne (Fin.ext h)
  split <;> omega

private def dropIndex (p : Fin n) (x : {x : Fin n // x ≠ p}) : Fin (n-1) :=
  ⟨if x.val.val < p.val then x.val.val else x.val.val-1, dropIndex_bounded p x.val x.property⟩

private theorem dropIndex_inj (p : Fin n) : Inj (dropIndex p) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ e
  have ex : x.val ≠ p.val := fun h => hx (Fin.ext h)
  have ey : y.val ≠ p.val := fun h => hy (Fin.ext h)
  have ha := congrArg Fin.val e
  change (if x.val < p.val then x.val else x.val-1) =
    (if y.val < p.val then y.val else y.val-1) at ha
  apply Subtype.ext
  apply Fin.ext
  change x.val = y.val
  split at ha <;> split at ha <;> omega

private theorem dropIndex_onto (p : Fin n) : ∀ i, ∃ x, dropIndex p x = i := by
  intro i
  have hi := i.isLt
  have hp := p.isLt
  by_cases h : i.val < p.val
  · let x : Fin n := ⟨i.val, by omega⟩
    have ne : x ≠ p := fun e => (Nat.ne_of_lt h) (congrArg Fin.val e)
    refine ⟨⟨x,ne⟩, Fin.ext ?_⟩
    change (if i.val<p.val then i.val else i.val-1) = i.val
    simp [h]
  · let x : Fin n := ⟨i.val+1, by omega⟩
    have ne : x ≠ p := by
      intro e
      have ep : i.val+1 = p.val := congrArg Fin.val e
      omega
    refine ⟨⟨x,ne⟩, Fin.ext ?_⟩
    change (if i.val+1<p.val then i.val+1 else (i.val+1)-1) = i.val
    have h' : ¬ (i.val+1<p.val) := by omega
    simp [h']

/-- The concrete gluing type has exactly a+b-1 vertices: a checked bijection
    to Fin (a+b-1) is exhibited by injectivity and surjectivity. -/
theorem glue_order_exact {a b : Nat} (b0 : Fin b) :
    ∃ f : GlueVertex b0 (Fin a) → Fin (a+b-1), Inj f ∧ ∀ i, ∃ x, f x = i := by
  have hp := b0.isLt
  let f : GlueVertex b0 (Fin a) → Fin (a+b-1) := fun x => match x with
    | .inl i => ⟨i.val, by have := i.isLt; omega⟩
    | .inr j => ⟨a+(dropIndex b0 j).val, by have := (dropIndex b0 j).isLt; omega⟩
  refine ⟨f,?_,?_⟩
  · intro x y e
    have ev := congrArg Fin.val e
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Fin.ext ev)
      | inr y =>
        change x.val = a+(dropIndex b0 y).val at ev
        have := x.isLt
        omega
    | inr x =>
      cases y with
      | inl y =>
        change a+(dropIndex b0 x).val = y.val at ev
        have := y.isLt
        omega
      | inr y =>
        change a+(dropIndex b0 x).val = a+(dropIndex b0 y).val at ev
        exact congrArg Sum.inr (dropIndex_inj b0 (Fin.ext (by omega)))
  · intro i
    have hi := i.isLt
    by_cases h : i.val < a
    · exact ⟨.inl ⟨i.val,h⟩, Fin.ext rfl⟩
    · let j : Fin (b-1) := ⟨i.val-a, by omega⟩
      obtain ⟨x,hx⟩ := dropIndex_onto b0 j
      refine ⟨.inr x, Fin.ext ?_⟩
      change a+(dropIndex b0 x).val = i.val
      rw [hx]
      change a+(i.val-a) = i.val
      omega

/-- Two repaired bipartite pieces glued at their third ports have minimum
    degree three and still avoid every specified even length n≥3 that both
    original pieces avoided. -/
theorem two_pieces_glued [DecidableEq B] {a : A → A → Prop} {b : B → B → Prop}
    {ac : A → Bool} {bc : B → Bool}
    (abip : ∀ ⦃x y⦄, a x y → ac x ≠ ac y) (bbip : ∀ ⦃x y⦄, b x y → bc x ≠ bc y)
    {u v w : A} {u' v' w' : B} (sameA : ac u = ac v) (sameB : bc u' = bc v')
    (uv : u ≠ v) (uv' : u' ≠ v')
    (du : Deg2 a u) (dv : Deg2 a v) (dw : Deg2 a w)
    (du' : Deg2 b u') (dv' : Deg2 b v') (dw' : Deg2 b w')
    (ra : ∀ x, x ≠ u → x ≠ v → x ≠ w → Deg3 a x)
    (rb : ∀ x, x ≠ u' → x ≠ v' → x ≠ w' → Deg3 b x)
    (h3 : 3 ≤ n) (hn : n%2 = 0) (av : ¬ HasCycle n a) (bv : ¬ HasCycle n b) :
    (∀ x, Deg3 (GlueAdj (addEdge a u v) (addEdge b u' v') w w') x) ∧
    (∀ x, ¬ GlueAdj (addEdge a u v) (addEdge b u' v') w w' x x) ∧
      ¬ HasCycle n (GlueAdj (addEdge a u v) (addEdge b u' v') w w') := by
  obtain ⟨p,q⟩ := piece_after_same_color_edge abip sameA du dv dw ra
  obtain ⟨p',q'⟩ := piece_after_same_color_edge bbip sameB du' dv' dw' rb
  refine ⟨glue_min_deg3 (added_loopless bbip uv' w') p p' q q',
    glue_loopless (added_loopless abip uv) (added_loopless bbip uv'),?_⟩
  intro h
  have hp : 0 < n := by omega
  rcases glue_cycles hp h with l | r
  · exact av (same_color_edge_evenCycle abip sameA h3 hn l)
  · exact bv (same_color_edge_evenCycle bbip sameB h3 hn r)

def Symm (a : V → V → Prop) := ∀ ⦃x y⦄, a x y → a y x

def Avoids (a : V → V → Prop) (F : Nat → Prop) := ∀ k, F k → ¬ HasCycle k a

structure ThreePorts (a : V → V → Prop) where
  u : V
  v : V
  w : V
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  du : Deg2 a u
  dv : Deg2 a v
  dw : Deg2 a w
  other : ∀ x, x ≠ u → x ≠ v → x ≠ w → Deg3 a x

private theorem added_symm {a : V → V → Prop} {u v : V} (s : Symm a) : Symm (addEdge a u v) := by
  rintro x y (h | ⟨hx,hy⟩ | ⟨hx,hy⟩)
  · exact Or.inl (s h)
  · exact Or.inr (Or.inr ⟨hy,hx⟩)
  · exact Or.inr (Or.inl ⟨hy,hx⟩)

private theorem glue_symm [DecidableEq B] {a : A → A → Prop} {b : B → B → Prop}
    {a0 : A} {b0 : B} (sa : Symm a) (sb : Symm b) : Symm (GlueAdj a b a0 b0) := by
  rintro x y (⟨i,j,hi,hj,h⟩ | ⟨i,j,hi,hj,h⟩)
  · exact Or.inl ⟨j,i,hj,hi,sa h⟩
  · exact Or.inr ⟨j,i,hj,hi,sb h⟩

private theorem repairChosen {a : V → V → Prop} {c : V → Bool} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0)
    (bip : ∀ ⦃x y⦄, a x y → c x ≠ c y) (symm : Symm a) (av : Avoids a F)
    (P : ThreePorts a) (same : c P.u = c P.v) :
    ∃ (g : V → V → Prop) (t : V),
      Symm g ∧ (∀ x, ¬ g x x) ∧ Deg2 g t ∧ (∀ x, x ≠ t → Deg3 g x) ∧ Avoids g F := by
  obtain ⟨dt,deg⟩ := piece_after_same_color_edge bip same P.du P.dv P.dw P.other
  refine ⟨addEdge a P.u P.v,P.w,added_symm symm,added_loopless bip P.uv,dt,deg,?_⟩
  intro k hk hc
  have h := len k hk
  exact av k hk (same_color_edge_evenCycle bip same h.1 h.2 hc)

private theorem repairAny {a : V → V → Prop} {c : V → Bool} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0)
    (bip : ∀ ⦃x y⦄, a x y → c x ≠ c y) (symm : Symm a) (av : Avoids a F) (P : ThreePorts a) :
    ∃ (g : V → V → Prop) (t : V),
      Symm g ∧ (∀ x, ¬ g x x) ∧ Deg2 g t ∧ (∀ x, x ≠ t → Deg3 g x) ∧ Avoids g F := by
  rcases choose_same_ports c P.u P.v P.w with eq | eq | eq
  · exact repairChosen len bip symm av P eq
  · let Q : ThreePorts a := ⟨P.u,P.w,P.v,P.uw,P.uv,Ne.symm P.vw,P.du,P.dw,P.dv,
      fun x h1 h2 h3 => P.other x h1 h3 h2⟩
    exact repairChosen len bip symm av Q eq
  · let Q : ThreePorts a := ⟨P.v,P.w,P.u,P.vw,Ne.symm P.uv,Ne.symm P.uw,P.dv,P.dw,P.du,
      fun x h1 h2 h3 => P.other x h3 h1 h2⟩
    exact repairChosen len bip symm av Q eq

/-- A finite loopless symmetric degree-at-least-three graph, avoiding F,
    with positive order strictly below the given bound. The order has an
    explicit label bijection rather than relying on an unproved count. -/
def SmallerCounterexample (bound : Nat) (F : Nat → Prop) : Prop :=
  ∃ (T : Type) (g : T → T → Prop) (m : Nat), 0 < m ∧ m < bound ∧
    (∃ f : T → Fin m, Inj f ∧ ∀ i, ∃ x, f x = i) ∧
    Symm g ∧ (∀ x, ¬ g x x) ∧ (∀ x, Deg3 g x) ∧ Avoids g F

/-- A pair of three-port bipartite pieces with strictly smaller glued order
    gives a genuine candidate for the contradiction to global minimality.
    No pattern of three port colours is required. -/
theorem smaller_of_two_three_port_pieces {a b bound : Nat} {F : Nat → Prop}
    {ga : Fin a → Fin a → Prop} {gb : Fin b → Fin b → Prop}
    {ca : Fin a → Bool} {cb : Fin b → Bool}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0)
    (asym : Symm ga) (bsym : Symm gb)
    (abip : ∀ ⦃x y⦄, ga x y → ca x ≠ ca y) (bbip : ∀ ⦃x y⦄, gb x y → cb x ≠ cb y)
    (aav : Avoids ga F) (bav : Avoids gb F)
    (pa : ThreePorts ga) (pb : ThreePorts gb) (hs : a+b-1 < bound) :
    SmallerCounterexample bound F := by
  obtain ⟨aa,x,sa,la,dta,da,fa⟩ := repairAny len abip asym aav pa
  obtain ⟨bb,y,sb,lb,dtb,db,fb⟩ := repairAny len bbip bsym bav pb
  have ha := x.isLt
  have hb := y.isLt
  refine ⟨GlueVertex y (Fin a),GlueAdj aa bb x y,a+b-1,by omega,hs,
    glue_order_exact y,glue_symm sa sb,glue_loopless la lb,glue_min_deg3 (lb y) dta dtb da db,?_⟩
  intro k hk ck
  have hp : 0 < k := by have := (len k hk).1; omega
  rcases glue_cycles hp ck with h | h
  · exact fa k hk h
  · exact fb k hk h

/-- Duplication of one such piece suffices when twice its order minus one
    is smaller than the global order. -/
theorem smaller_of_duplicate_three_port {a bound : Nat} {F : Nat → Prop}
    {g : Fin a → Fin a → Prop} {c : Fin a → Bool}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (symm : Symm g)
    (bip : ∀ ⦃x y⦄, g x y → c x ≠ c y) (av : Avoids g F)
    (p : ThreePorts g) (hs : a+a-1 < bound) : SmallerCounterexample bound F :=
  smaller_of_two_three_port_pieces len symm symm bip bip av av p p hs

/-- Under global minimality, a bipartite three-port piece with at most half
    the order is impossible if it avoids the same forbidden lengths. -/
theorem minimal_excludes_half_size_three_port {a bound : Nat} {F : Nat → Prop}
    {g : Fin a → Fin a → Prop} {c : Fin a → Bool}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (symm : Symm g)
    (bip : ∀ ⦃x y⦄, g x y → c x ≠ c y) (av : Avoids g F)
    (small : a ≤ bound/2) (minimal : ¬ SmallerCounterexample bound F) : ¬ Nonempty (ThreePorts g) := by
  rintro ⟨p⟩
  have positive := p.u.isLt
  exact minimal (smaller_of_duplicate_three_port len symm bip av p (by omega))

#print axioms minimal_excludes_half_size_three_port
#print axioms smaller_of_two_three_port_pieces
#print axioms smaller_of_duplicate_three_port
#print axioms piece_after_same_color_edge
#print axioms glue_order_exact
#print axioms glue_min_deg3
#print axioms two_pieces_glued

end Fusion
end Erdos64
