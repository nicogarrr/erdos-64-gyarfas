import Erdos64Fusion

namespace Erdos64
namespace Fusion

variable {V W : Type}

def Deg2 (adj : V → V → Prop) (x : V) : Prop :=
  ∃ a b, a ≠ b ∧ adj x a ∧ adj x b

def Deg3 (adj : V → V → Prop) (x : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj x a ∧ adj x b ∧ adj x c

private theorem mapEdge (q : V → W) {adj : V → V → Prop} {x y : V} (h : adj x y) :
    QuotAdj q adj (q x) (q y) := ⟨x,y,rfl,rfl,h⟩

private theorem eq_or_ports [DecidableEq V] {u v a b : V}
    (he : mergeMap u v a = mergeMap u v b) :
    a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  by_cases ha : a = u ∨ a = v <;> by_cases hb : b = u ∨ b = v
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inl rfl
  · simp [mergeMap,ha,hb] at he
  · simp [mergeMap,ha,hb] at he
  · exact Or.inl (by simpa [mergeMap,ha,hb] using he)

private theorem injIfSameColor [DecidableEq V] {u v a b : V} {col : V → Bool}
    (opp : col u ≠ col v) (hc : col a = col b) (he : mergeMap u v a = mergeMap u v b) : a = b := by
  rcases eq_or_ports he with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · exact False.elim (opp hc)
  · exact False.elim (opp hc.symm)

private theorem injOnNeighbors [DecidableEq V] {u v x a b : V} {col : V → Bool}
    {adj : V → V → Prop} (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b)
    (opp : col u ≠ col v) (ha : adj x a) (hb : adj x b)
    (he : mergeMap u v a = mergeMap u v b) : a = b := by
  have colEq : col a = col b := by
    have a' := bip ha
    have b' := bip hb
    cases h : col x <;> cases h' : col a <;> cases h'' : col b <;> simp_all
  exact injIfSameColor opp colEq he

theorem deg2_preserved [DecidableEq V] {u v x : V} {col : V → Bool} {adj : V → V → Prop}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) (opp : col u ≠ col v)
    (hd : Deg2 adj x) : Deg2 (QuotAdj (mergeMap u v) adj) (mergeMap u v x) := by
  obtain ⟨a,b,hne,ha,hb⟩ := hd
  exact ⟨mergeMap u v a,mergeMap u v b,fun he => hne (injOnNeighbors bip opp ha hb he),
    mapEdge _ ha,mapEdge _ hb⟩

theorem deg3_preserved [DecidableEq V] {u v x : V} {col : V → Bool} {adj : V → V → Prop}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) (opp : col u ≠ col v)
    (hd : Deg3 adj x) : Deg3 (QuotAdj (mergeMap u v) adj) (mergeMap u v x) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := hd
  exact ⟨mergeMap u v a,mergeMap u v b,mergeMap u v c,
    fun he => hab (injOnNeighbors bip opp ha hb he),
    fun he => hac (injOnNeighbors bip opp ha hc he),
    fun he => hbc (injOnNeighbors bip opp hb hc he),
    mapEdge _ ha,mapEdge _ hb,mapEdge _ hc⟩

private theorem merge_none [DecidableEq V] {u v x : V} (he : x = u ∨ x = v) :
    mergeMap u v x = none := by simp [mergeMap,he]

private theorem outside [DecidableEq V] {adj : V → V → Prop} {col : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) {u v x a : V} (px : x = u ∨ x = v)
    (uv : ¬ adj u v) (vu : ¬ adj v u) (e : adj x a) : a ≠ u ∧ a ≠ v := by
  have hl : ¬ adj a a := fun ee => (bip ee) rfl
  rcases px with rfl | rfl
  · exact ⟨fun h => hl (h ▸ e), fun h => uv (h ▸ e)⟩
  · exact ⟨fun h => vu (h ▸ e), fun h => hl (h ▸ e)⟩

private theorem distinctRoots {adj : V → V → Prop} {col : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) {u v a b : V}
    (opp : col u ≠ col v) (ha : adj u a) (hb : adj v b) : a ≠ b := by
  rintro rfl
  have ea := bip ha
  have eb := bip hb
  cases h : col u <;> cases h' : col v <;> cases h'' : col a <;> simp_all

/-- One fused vertex has three distinct neighbours if u had two and v one.
    Degree two at both ports is more than enough. -/
theorem merged_deg3 [DecidableEq V] {adj : V → V → Prop} {col : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) {u v : V}
    (opp : col u ≠ col v) (uv : ¬adj u v) (vu : ¬adj v u)
    (du : Deg2 adj u) (dv : ∃ c, adj v c) : Deg3 (QuotAdj (mergeMap u v) adj) none := by
  obtain ⟨a,b,hab,ha,hb⟩ := du
  obtain ⟨c,hc⟩ := dv
  have ao := outside bip (Or.inl rfl) uv vu ha
  have bo := outside bip (Or.inl rfl) uv vu hb
  have eq {s t : V} (so : s ≠ u ∧ s ≠ v) (e : mergeMap u v s = mergeMap u v t) : s = t := by
    rcases eq_or_ports e with h | ⟨h,_⟩ | ⟨h,_⟩
    · exact h
    · exact False.elim (so.1 h)
    · exact False.elim (so.2 h)
  exact ⟨mergeMap u v a, mergeMap u v b, mergeMap u v c,
    fun e => hab (eq ao e), fun e => distinctRoots bip opp ha hc (eq ao e),
    fun e => distinctRoots bip opp hb hc (eq bo e),
    ⟨u,a,merge_none (Or.inl rfl),rfl,ha⟩,
    ⟨u,b,merge_none (Or.inl rfl),rfl,hb⟩,
    ⟨v,c,merge_none (Or.inr rfl),rfl,hc⟩⟩

/-- After fusing the first two ports, all vertices except the remaining
    port have at least three neighbours, and that port still has at least two. -/
theorem piece_after_merge [DecidableEq V] {adj : V → V → Prop} {col : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) {u v w : V}
    (opp : col u ≠ col v) (uv : ¬adj u v) (vu : ¬adj v u)
    (du : Deg2 adj u) (dv : Deg2 adj v) (dw : Deg2 adj w)
    (other : ∀ x, x ≠ u → x ≠ v → x ≠ w → Deg3 adj x) :
    Deg2 (QuotAdj (mergeMap u v) adj) (mergeMap u v w) ∧
    ∀ x, x ≠ mergeMap u v w → Deg3 (QuotAdj (mergeMap u v) adj) x := by
  refine ⟨deg2_preserved bip opp dw, ?_⟩
  intro x hx
  cases x with
  | none =>
    obtain ⟨c,_,_,hc,_⟩ := dv
    exact merged_deg3 bip opp uv vu du ⟨c,hc⟩
  | some x =>
    have hn : ¬(x.val = u ∨ x.val = v) := fun e => e.elim x.property.1 x.property.2
    have hq : mergeMap u v x.val = some x := by simp [mergeMap,hn]
    have hne : x.val ≠ w := fun e => hx (hq.symm.trans (congrArg (mergeMap u v) e))
    rw [←hq]
    exact deg3_preserved bip opp (other x.val x.property.1 x.property.2 hne)

#print axioms piece_after_merge

end Fusion
end Erdos64
