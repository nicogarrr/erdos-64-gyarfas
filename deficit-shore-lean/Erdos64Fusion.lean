import Erdos64Subdivision

namespace Erdos64
namespace Fusion

/-- Quotient adjacency preserves the original edge, but only its endpoints'
    images are visible. Loops are not silently removed by this definition. -/
def QuotAdj (q : V → W) (adj : V → V → Prop) (x y : W) : Prop :=
  ∃ a b, q a = x ∧ q b = y ∧ adj a b

private theorem flip_of_ne : ∀ a b : Bool, a ≠ b → b = !a := by
  intro a b
  cases a <;> cases b <;> simp

private def ix (hn : 0 < n) (j : Nat) : Fin n := ⟨j % n, Nat.mod_lt j hn⟩

private theorem ix_lt (i : Fin n) (hn : 0 < n) : ix hn i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem ix_step (hn : 0 < n) (j : Nat) : ix hn (j+1) = next (ix hn j) := by
  apply Fin.ext
  exact (Nat.mod_add_mod j n 1).symm

private theorem nextInj : Inj (@next n) := by
  intro i j h
  have hv := congrArg Fin.val h
  change (i.val+1)%n = (j.val+1)%n at hv
  have calcMod (t : Fin n) : (t.val+1)%n = if t.val+1=n then 0 else t.val+1 := by
    have ht := t.isLt
    split
    · rename_i he
      rw [he, Nat.mod_self]
    · apply Nat.mod_eq_of_lt
      omega
  rw [calcMod i,calcMod j] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

private def toggles (k j : Nat) := if k < j then j-1 else j

private theorem toggles_succ (k j : Nat) :
    toggles k (j+1) = if j = k then toggles k j else toggles k j + 1 := by
  unfold toggles
  split <;> split <;> split <;> omega

private def expFlip (a : Bool) (j : Nat) := if j % 2 = 0 then a else !a

private theorem expFlip_succ (a : Bool) (j : Nat) : expFlip a (j+1) = !(expFlip a j) := by
  have hmod : (j+1)%2 = 0 ↔ j%2 ≠ 0 := by omega
  by_cases h : j%2 = 0
  · have h' : (j+1)%2 ≠ 0 := fun e => (hmod.mp e) h
    simp [expFlip,h,h']
  · have h' : (j+1)%2 = 0 := hmod.mpr h
    simp [expFlip,h,h']

/-- A closed binary sequence with exactly one untoggled step has odd length. -/
private theorem one_skip_odd (b : Nat → Bool) {n k : Nat}
    (hk : k < n) (closed : b n = b 0)
    (step : ∀ j, j < n → b (j+1) = if j=k then b j else !(b j)) : n%2 = 1 := by
  have rec : ∀ j, j ≤ n → b j = expFlip (b 0) (toggles k j) := by
    intro j
    induction j with
    | zero => simp [toggles, expFlip]
    | succ j ih =>
      intro h
      have hj : j < n := by omega
      rw [step j hj, toggles_succ, ih (by omega)]
      by_cases e : j = k <;> simp [e,expFlip_succ]
  have hh := rec n (Nat.le_refl _)
  rw [closed] at hh
  have he : (n-1)%2 = 0 := by
    apply Classical.byContradiction
    intro hne
    simp only [toggles, if_pos hk, expFlip, if_neg hne] at hh
    cases e : b 0 <;> simp [e] at hh
  omega

/-- For a quotient with only one potentially non-singleton fibre, if every
    genuine collision is between opposite colours, each simple even quotient
    cycle is the image of an original simple cycle of the same length. -/
theorem evenCycle_lifts {V W : Type} (q : V → W) (merged : W)
    (adj : V → V → Prop) (color : V → Bool)
    (bip : ∀ ⦃a b⦄, adj a b → color a ≠ color b)
    (collision : ∀ ⦃a b⦄, q a = q b → a ≠ b → q a = merged ∧ color a ≠ color b)
    {n : Nat} (hn : 0 < n) (heven : n%2 = 0)
    (p : Fin n → W) (ip : Inj p) (ep : ∀ i, QuotAdj q adj (p i) (p (next i))) :
    ∃ r : Fin n → V, Inj r ∧ (∀ i, q (r i) = p i) ∧ ∀ i, adj (r i) (r (next i)) := by
  have ex (i : Fin n) : ∃ z : V × V, q z.1 = p i ∧ q z.2 = p (next i) ∧ adj z.1 z.2 := by
    obtain ⟨a,b,ha,hb,hab⟩ := ep i
    exact ⟨(a,b),ha,hb,hab⟩
  let pair (i : Fin n) : V × V := Classical.choose (ex i)
  let L (i : Fin n) : V := (pair i).1
  let R (i : Fin n) : V := (pair i).2
  have props (i : Fin n) : q (L i) = p i ∧ q (R i) = p (next i) ∧ adj (L i) (R i) :=
    Classical.choose_spec (ex i)
  have lr (i : Fin n) : q (R i) = q (L (next i)) :=
    (props i).2.1.trans (props (next i)).1.symm
  have hUnique {i k : Fin n} (hi : R i ≠ L (next i)) (hk : R k ≠ L (next k)) : i = k := by
    have him : p (next i) = merged := (props i).2.1.symm.trans (collision (lr i) hi).1
    have hkm : p (next k) = merged := (props k).2.1.symm.trans (collision (lr k) hk).1
    exact nextInj (ip (him.trans hkm.symm))
  have hSame (i : Fin n) : R i = L (next i) := by
    apply Classical.byContradiction
    intro hi
    let b (j : Nat) : Bool := color (L (ix hn j))
    have closed : b n = b 0 := by
      have ej : ix hn n = ix hn 0 := by
        apply Fin.ext
        change n % n = 0 % n
        simp
      exact congrArg (fun j => color (L j)) ej
    have steps (j : Nat) (hj : j < n) : b (j+1) = if j = i.val then b j else !(b j) := by
      let t : Fin n := ⟨j,hj⟩
      have ht : ix hn j = t := ix_lt t hn
      have hx : ix hn (j+1) = next t := (ix_step hn j).trans (congrArg next ht)
      have ct : color (R t) = !(color (L t)) := flip_of_ne _ _ (bip (props t).2.2)
      change color (L (ix hn (j+1))) = if j = i.val then color (L (ix hn j)) else !(color (L (ix hn j)))
      rw [ht,hx]
      by_cases he : j = i.val
      · have hti : t = i := Fin.ext he
        have hd : R t ≠ L (next t) := hti.symm ▸ hi
        have cn : color (L (next t)) = !(color (R t)) :=
          flip_of_ne _ _ (collision (lr t) hd).2
        simp [he,cn,ct]
      · have hd : R t = L (next t) := by
          apply Classical.byContradiction
          intro hne
          exact he (congrArg Fin.val (hUnique hne hi))
        simpa [he,hd] using ct
    have odd := one_skip_odd b i.isLt closed steps
    omega
  refine ⟨L,?_,fun i => (props i).1,?_⟩
  · intro i j h
    exact ip ((props i).1.symm.trans ((congrArg q h).trans (props j).1))
  · intro i
    rw [← hSame i]
    exact (props i).2.2

theorem evenCycle_preserved {V W : Type} (q : V → W) (merged : W)
    (adj : V → V → Prop) (color : V → Bool)
    (bip : ∀ ⦃a b⦄, adj a b → color a ≠ color b)
    (collision : ∀ ⦃a b⦄, q a = q b → a ≠ b → q a = merged ∧ color a ≠ color b)
    {n : Nat} (hn : 0 < n) (heven : n%2 = 0) (hcycle : HasCycle n (QuotAdj q adj)) :
    HasCycle n adj := by
  obtain ⟨p,ip,ep⟩ := hcycle
  obtain ⟨r,ir,_,er⟩ := evenCycle_lifts q merged adj color bip collision hn heven p ip ep
  exact ⟨r,ir,er⟩

variable {V : Type}

/-- The vertex set formed by identifying u and v, with all other vertices
    kept distinct. The new vertex is `none`. -/
abbrev MergedVertex (u v : V) := Option {x : V // x ≠ u ∧ x ≠ v}

def mergeMap [DecidableEq V] (u v x : V) : MergedVertex u v :=
  if h : x = u ∨ x = v then none else
    some ⟨x, fun hx => h (Or.inl hx), fun hx => h (Or.inr hx)⟩

private theorem mergeCollision [DecidableEq V] {u v : V} {color : V → Bool}
    (opp : color u ≠ color v) {a b : V}
    (he : mergeMap u v a = mergeMap u v b) (hne : a ≠ b) :
    mergeMap u v a = none ∧ color a ≠ color b := by
  by_cases ha : a = u ∨ a = v <;> by_cases hb : b = u ∨ b = v
  · refine ⟨by simp [mergeMap, ha], ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hne rfl)
    · exact opp
    · exact Ne.symm opp
    · exact False.elim (hne rfl)
  · simp [mergeMap,ha,hb] at he
  · simp [mergeMap,ha,hb] at he
  · exact False.elim (hne (by simpa [mergeMap,ha,hb] using he))

/-- Identifying two opposite-colour vertices creates no new simple even cycle.
    No finiteness, degree or separator hypothesis is used. -/
theorem merge_opposite_evenCycle [DecidableEq V] {adj : V → V → Prop} {color : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → color a ≠ color b)
    {u v : V} (opp : color u ≠ color v) {n : Nat} (hn : 0 < n) (heven : n%2 = 0)
    (hcycle : HasCycle n (QuotAdj (mergeMap u v) adj)) : HasCycle n adj :=
  evenCycle_preserved (mergeMap u v) none adj color bip
    (fun {_ _} he hne => mergeCollision opp he hne) hn heven hcycle

/-- The explicit two-vertex quotient is loopless if the original graph is
    bipartite and the two identified vertices are not adjacent either way. -/
theorem merge_opposite_loopless [DecidableEq V] {adj : V → V → Prop} {color : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → color a ≠ color b)
    {u v : V} (uv : ¬ adj u v) (vu : ¬ adj v u) (x : MergedVertex u v) :
    ¬ QuotAdj (mergeMap u v) adj x x := by
  rintro ⟨a,b,ha,hb,hab⟩
  have neq : a ≠ b := fun e => (bip hab) (congrArg color e)
  have he := ha.trans hb.symm
  by_cases am : a = u ∨ a = v <;> by_cases bm : b = u ∨ b = v
  · rcases am with rfl | rfl <;> rcases bm with rfl | rfl
    · exact neq rfl
    · exact uv hab
    · exact vu hab
    · exact neq rfl
  · simp [mergeMap,am,bm] at he
  · simp [mergeMap,am,bm] at he
  · exact neq (by simpa [mergeMap,am,bm] using he)

#print axioms merge_opposite_evenCycle
#print axioms merge_opposite_loopless
#print axioms evenCycle_lifts
#print axioms evenCycle_preserved

end Fusion
end Erdos64
