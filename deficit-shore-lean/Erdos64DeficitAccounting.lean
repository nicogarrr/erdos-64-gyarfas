import Lean

namespace Erdos64
namespace Fusion

variable {V : Type}

/-- A pointwise formulation of total deficiency at most two (relative to 3).
It records no assumption about finiteness or realizability of d as degrees. -/
def DeficitAtMostTwo (d : V → Nat) : Prop :=
  (∀ x, 3 ≤ d x) ∨
  (∃ x, 1 ≤ d x ∧ ∀ z, z ≠ x → 3 ≤ d z) ∨
  (∃ x y, x ≠ y ∧ 2 ≤ d x ∧ 2 ≤ d y ∧ ∀ z, z ≠ x → z ≠ y → 3 ≤ d z)

def endpointHit [DecidableEq V] (x a : V) : Nat := if x=a then 1 else 0

/-- The numerical classification left by a three-edge cut after ruling out
    total deficit at most two on its present shore. The edge endpoints are
    listed with multiplicity; no distinctness was assumed. -/
theorem three_edge_deficit_accounting [DecidableEq V] (d : V → Nat) (p q r : V)
    (supply : ∀ x, 3 ≤ d x + endpointHit x p + endpointHit x q + endpointHit x r)
    (minDef : ¬ DeficitAtMostTwo d) :
    (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ d p = 2 ∧ d q = 2 ∧ d r = 2 ∧
      ∀ x, x ≠ p → x ≠ q → x ≠ r → 3 ≤ d x) ∨
    (∃ z, d z = 0 ∧ ∀ x, x ≠ z → 3 ≤ d x) ∨
    (∃ z w, z ≠ w ∧ d z = 1 ∧ 2 ≤ d w ∧ ∀ x, x ≠ z → x ≠ w → 3 ≤ d x) := by
  have allSame (z : V) (s : ∀ x, 3 ≤ d x + endpointHit x z + endpointHit x z + endpointHit x z) :
      ∃ z, d z = 0 ∧ ∀ x, x ≠ z → 3 ≤ d x := by
    have outside (x : V) (hx : x ≠ z) : 3 ≤ d x := by simpa [endpointHit,hx] using s x
    have zero : d z = 0 := by
      by_cases hz : d z = 0
      · exact hz
      · exact False.elim (minDef (Or.inr (Or.inl ⟨z,by omega,outside⟩)))
    exact ⟨z,zero,outside⟩
  have twoSame (z w : V) (ne : z ≠ w) (s : ∀ x, 3 ≤ d x + endpointHit x z + endpointHit x z + endpointHit x w) :
      ∃ z w, z ≠ w ∧ d z = 1 ∧ 2 ≤ d w ∧ ∀ x, x ≠ z → x ≠ w → 3 ≤ d x := by
    have zl := s z
    simp [endpointHit,ne] at zl
    have wl := s w
    simp [endpointHit,Ne.symm ne] at wl
    have outside (x : V) (hx : x ≠ z) (hw : x ≠ w) : 3 ≤ d x := by simpa [endpointHit,hx,hw] using s x
    have other : 2 ≤ d w := by omega
    have upper : ¬ 2 ≤ d z := fun hz => minDef (Or.inr (Or.inr ⟨z,w,ne,hz,other,outside⟩))
    exact ⟨z,w,ne,by omega,other,outside⟩
  by_cases h : p=q
  · subst q
    by_cases hr : p=r
    · subst r
      exact Or.inr (Or.inl (allSame p supply))
    · exact Or.inr (Or.inr (twoSame p r hr supply))
  · by_cases hr : p=r
    · subst r
      exact Or.inr (Or.inr (twoSame p q h (fun x => by
        have e := supply x
        omega)))
    · by_cases hqr : q=r
      · subst r
        exact Or.inr (Or.inr (twoSame q p (Ne.symm h) (fun x => by
          have e := supply x
          omega)))
      · have pp := supply p
        have qq := supply q
        have rr := supply r
        simp [endpointHit,h,hr,hqr,Ne.symm h,Ne.symm hr,Ne.symm hqr] at pp qq rr
        have dp : 2 ≤ d p := by omega
        have dq : 2 ≤ d q := by omega
        have dr : 2 ≤ d r := by omega
        have outside (x : V) (xp : x ≠ p) (xq : x ≠ q) (xr : x ≠ r) : 3 ≤ d x := by
          simpa [endpointHit,xp,xq,xr] using supply x
        have drop (s t u : V) (st : s ≠ t) (ds : 2 ≤ d s) (dt : 2 ≤ d t)
            (extra : ∀ x, x ≠ s → x ≠ t → x ≠ u → 3 ≤ d x) : ¬ 3 ≤ d u := by
          intro hu
          apply minDef
          refine Or.inr (Or.inr ⟨s,t,st,ds,dt,?_⟩)
          intro x hx hy
          by_cases he : x=u
          · simpa [he] using hu
          · exact extra x hx hy he
        have pmax := drop q r p hqr dq dr (fun x xq xr xp => outside x xp xq xr)
        have qmax := drop p r q hr dp dr (fun x xp xr xq => outside x xp xq xr)
        have rmax := drop p q r h dp dq outside
        exact Or.inl ⟨h,hr,hqr,by omega,by omega,by omega,outside⟩

/-- A degree-one port plus at most one degree-two port falls back to budget
    two after deleting the leaf. The caller supplies the usual fact that
    only the leaf's one neighbour can lose one incident edge. -/
theorem remove_leaf_deficit_accounting [DecidableEq V] {d : V → Nat} {z w : V}
    (zw : z ≠ w) (dw : 2 ≤ d w) (rest : ∀ x, x ≠ z → x ≠ w → 3 ≤ d x)
    (nbr : {x : V // x ≠ z}) (d' : {x : V // x ≠ z} → Nat)
    (loss : ∀ x, d x.val ≤ d' x + endpointHit x nbr) : DeficitAtMostTwo d' := by
  let w' : {x : V // x ≠ z} := ⟨w,Ne.symm zw⟩
  by_cases same : w'=nbr
  · subst nbr
    have hw := loss w'
    have hp : d w ≤ d' w'+1 := by simpa [endpointHit,w'] using hw
    refine Or.inr (Or.inl ⟨w',by omega,?_⟩)
    intro x xe
    have xw : x.val ≠ w := fun h => xe (Subtype.ext h)
    have lo : d x.val ≤ d' x := by simpa [endpointHit,xe] using loss x
    exact Nat.le_trans (rest x.val x.property xw) lo
  · have wloss : d w ≤ d' w' := by simpa [endpointHit,same,w'] using loss w'
    have nw : nbr.val ≠ w := fun e => same (Subtype.ext e.symm)
    have dl := rest nbr.val nbr.property nw
    have nl : d nbr.val ≤ d' nbr+1 := by simpa [endpointHit] using loss nbr
    refine Or.inr (Or.inr ⟨w',nbr,same,by omega,by omega,?_⟩)
    intro x xw xn
    have xw' : x.val ≠ w := fun h => xw (Subtype.ext h)
    have lo : d x.val ≤ d' x := by simpa [endpointHit,xn] using loss x
    exact Nat.le_trans (rest x.val x.property xw') lo

/-- In a genuine non-singleton shore, removing an isolated vertex leaves
    the other vertices undiminished. This is the zero-degree budget shortcut. -/
theorem remove_isolated_deficit_accounting {d : V → Nat} {z : V}
    (rest : ∀ x, x ≠ z → 3 ≤ d x) (d' : {x : V // x ≠ z} → Nat)
    (loss : ∀ x, d x.val ≤ d' x) : DeficitAtMostTwo d' :=
  Or.inl (fun x => Nat.le_trans (rest x.val x.property) (loss x))

/-- If even the one-vertex deletions allowed by a repeated endpoint have
    budget greater than two, then all three endpoints are distinct degree-2
    ports. The premises about the deletions are explicit arithmetic hooks for
    an application of a graph-specific deficit exclusion. -/
theorem saturated_three_edge_shore [DecidableEq V] (d : V → Nat) (p q r : V)
    (supply : ∀ x, 3 ≤ d x + endpointHit x p + endpointHit x q + endpointHit x r)
    (minDef : ¬ DeficitAtMostTwo d)
    (deleteZero : ∀ z, d z = 0 → ∃ d' : {x : V // x ≠ z} → Nat,
      (∀ x, d x.val ≤ d' x) ∧ ¬ DeficitAtMostTwo d')
    (deleteLeaf : ∀ z, d z = 1 → ∃ (nbr : {x : V // x ≠ z}) (d' : {x : V // x ≠ z} → Nat),
      (∀ x, d x.val ≤ d' x + endpointHit x nbr) ∧ ¬ DeficitAtMostTwo d') :
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ d p = 2 ∧ d q = 2 ∧ d r = 2 ∧
      ∀ x, x ≠ p → x ≠ q → x ≠ r → 3 ≤ d x := by
  rcases three_edge_deficit_accounting d p q r supply minDef with good | zero | leaf
  · exact good
  · obtain ⟨z,hz,rst⟩ := zero
    obtain ⟨d',loss,no⟩ := deleteZero z hz
    exact False.elim (no (remove_isolated_deficit_accounting rst d' loss))
  · obtain ⟨z,w,zw,hz,hw,rst⟩ := leaf
    obtain ⟨nbr,d',loss,no⟩ := deleteLeaf z hz
    exact False.elim (no (remove_leaf_deficit_accounting zw hw rst nbr d' loss))

/-- A non-singleton simple shore of ambient minimum degree three cannot have
    order two when exactly three incidences cross its boundary. Thus removing
    a leaf or isolated vertex in the exceptional numerical profiles leaves
    at least two vertices. -/
theorem shore_remaining_at_least_two {n : Nat} (d : Fin n → Nat) (p q r : Fin n)
    (nonsingle : 2 ≤ n) (simpleBound : ∀ x, d x ≤ n-1)
    (supply : ∀ x, 3 ≤ d x + endpointHit x p + endpointHit x q + endpointHit x r) : 2 ≤ n-1 := by
  by_cases h : n=2
  · subst n
    have sumHit (x : Fin 2) : endpointHit 0 x + endpointHit 1 x = 1 := by
      have hx := x.isLt
      have hh : x.val=0 ∨ x.val=1 := by omega
      rcases hh with h | h
      · rw [show x = 0 from Fin.ext h]
        decide
      · rw [show x = 1 from Fin.ext h]
        decide
    have hp := sumHit p
    have hq := sumHit q
    have hr := sumHit r
    have d0 := simpleBound 0
    have d1 := simpleBound 1
    have s0 := supply 0
    have s1 := supply 1
    omega
  · omega

#print axioms saturated_three_edge_shore
#print axioms shore_remaining_at_least_two
#print axioms three_edge_deficit_accounting
#print axioms remove_leaf_deficit_accounting
#print axioms remove_isolated_deficit_accounting

end Fusion
end Erdos64
