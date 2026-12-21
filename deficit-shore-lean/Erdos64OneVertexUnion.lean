import Erdos64Fusion

namespace Erdos64
namespace Fusion

private def atMod (hn : 0 < n) (j : Nat) : Fin n := ⟨j % n, Nat.mod_lt j hn⟩

private theorem atMod_lt (i : Fin n) (hn : 0 < n) : atMod hn i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem atMod_step (hn : 0 < n) (j : Nat) : atMod hn (j+1) = next (atMod hn j) :=
  Fin.ext (Nat.mod_add_mod j n 1).symm

private theorem next_injective : Inj (@next n) := by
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

private theorem no_one_change (b : Nat → Bool) {n k : Nat} (hk : k < n)
    (closed : b n = b 0)
    (step : ∀ j, j < n → b (j+1) = if j=k then !(b j) else b j) : False := by
  have state : ∀ j, j ≤ n → b j = if k<j then !(b 0) else b 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      rw [step j (by omega), ih (by omega)]
      by_cases h' : j = k
      · simp [h']
      · have hf : k < j+1 ↔ k < j := by omega
        simp [h',hf]
  have h := (state n (Nat.le_refl _))
  simp only [if_pos hk] at h
  rw [closed] at h
  cases e : b 0 <;> simp [e] at h

/-- A closed sequence of binary edge labels cannot change sides only once. -/
private theorem tagsConstant (hn : 0 < n) (tag : Fin n → Bool)
    (one : ∀ ⦃i j⦄, tag i ≠ tag (next i) → tag j ≠ tag (next j) → i = j) :
    ∀ i, tag i = tag ⟨0,hn⟩ := by
  let b (j : Nat) : Bool := tag (atMod hn j)
  have closed : b n = b 0 := by
    have h : atMod hn n = atMod hn 0 := by
      apply Fin.ext
      change n%n=0%n
      simp
    exact congrArg tag h
  have same (i : Fin n) : tag (next i) = tag i := by
    apply Classical.byContradiction
    intro hi
    apply no_one_change b i.isLt closed
    intro j hj
    let t : Fin n := ⟨j,hj⟩
    change tag (atMod hn (j+1)) = if j=i.val then !(tag (atMod hn j)) else tag (atMod hn j)
    rw [atMod_step, show atMod hn j = t from atMod_lt t hn]
    by_cases he : j=i.val
    · have hti : t=i := Fin.ext he
      subst i
      have flip : tag (next t) = !(tag t) := by
        cases h₁ : tag t <;> cases h₂ : tag (next t) <;> simp_all
      rw [if_pos (show j=t.val from rfl)]
      exact flip
    · have ht : tag (next t) = tag t := by
        apply Classical.byContradiction
        intro hne
        exact he (congrArg Fin.val (one (Ne.symm hne) (Ne.symm hi)))
      simp [he,ht]
  have all (j : Nat) : b j = b 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change tag (atMod hn (j+1)) = b 0
      rw [atMod_step, same]
      exact ih
  intro i
  simpa only [b, atMod_lt] using all i.val

/-- An injective vertex map cannot create simple cycles using only the
    images of its own edges. -/
private theorem pullCycle {V W : Type} {a : V → V → Prop} (f : V → W) (hf : Inj f)
    (p : Fin n → W) (ip : Inj p) (ep : ∀ i, QuotAdj f a (p i) (p (next i))) : HasCycle n a := by
  have hx (i : Fin n) : ∃ v, f v = p i := by
    obtain ⟨v,_,hv,_,_⟩ := ep i
    exact ⟨v,hv⟩
  let r (i : Fin n) := Classical.choose (hx i)
  have hr (i : Fin n) : f (r i) = p i := Classical.choose_spec (hx i)
  refine ⟨r, ?_, ?_⟩
  · intro i j h
    exact ip ((hr i).symm.trans ((congrArg f h).trans (hr j)))
  · intro i
    obtain ⟨v,w,hv,hw,hvw⟩ := ep i
    have h1 := hf ((hr i).trans hv.symm)
    have h2 := hf ((hr (next i)).trans hw.symm)
    rw [h1,h2]
    exact hvw

/-- Every simple cycle in a union of two pieces whose vertex images intersect
    in at most one vertex lives entirely in one piece. No colour restriction. -/
theorem one_vertex_union_cycles {A B U : Type} {a : A → A → Prop} {b : B → B → Prop}
    (f : A → U) (g : B → U) (hf : Inj f) (hg : Inj g) (apex : U)
    (inter : ∀ ⦃x y⦄, f x = g y → f x = apex)
    (hn : 0 < n)
    (hc : HasCycle n (fun x y => QuotAdj f a x y ∨ QuotAdj g b x y)) :
    HasCycle n a ∨ HasCycle n b := by
  obtain ⟨p,ip,ep⟩ := hc
  have chooseTag (i : Fin n) : ∃ t : Bool,
      (t = false → QuotAdj f a (p i) (p (next i))) ∧
      (t = true → QuotAdj g b (p i) (p (next i))) := by
    rcases ep i with l | r
    · exact ⟨false,fun _ => l,fun h => by contradiction⟩
    · exact ⟨true,fun h => by contradiction,fun _ => r⟩
  let tag (i : Fin n) : Bool := Classical.choose (chooseTag i)
  have cert (i : Fin n) :
      (tag i = false → QuotAdj f a (p i) (p (next i))) ∧
      (tag i = true → QuotAdj g b (p i) (p (next i))) := Classical.choose_spec (chooseTag i)
  have atApex (i : Fin n) (hn : tag i ≠ tag (next i)) : p (next i) = apex := by
    cases h1 : tag i <;> cases h2 : tag (next i)
    · exact False.elim (hn (h1.trans h2.symm))
    · obtain ⟨_,v,_,hv,_⟩ := (cert i).1 h1
      obtain ⟨w,_,hw,_,_⟩ := (cert (next i)).2 h2
      exact hv.symm.trans (inter (hv.trans hw.symm))
    · obtain ⟨_,w,_,hw,_⟩ := (cert i).2 h1
      obtain ⟨v,_,hv,_,_⟩ := (cert (next i)).1 h2
      exact hv.symm.trans (inter (hv.trans hw.symm))
    · exact False.elim (hn (h1.trans h2.symm))
  have noTwo ⦃i j : Fin n⦄ (hi : tag i ≠ tag (next i)) (hj : tag j ≠ tag (next j)) : i = j :=
    next_injective (ip ((atApex i hi).trans (atApex j hj).symm))
  have constant := tagsConstant hn tag (fun {_ _} hi hj => noTwo hi hj)
  cases ht : tag ⟨0,hn⟩
  · exact Or.inl (pullCycle f hf p ip (fun i => (cert i).1 ((constant i).trans ht)))
  · exact Or.inr (pullCycle g hg p ip (fun i => (cert i).2 ((constant i).trans ht)))

/-- Adjoin the two orientations of a single edge. -/
def addEdge (adj : V → V → Prop) (u v : V) (a b : V) : Prop :=
  adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)

private def evenIndex (i : Fin n) : Bool := if i.val%2 = 0 then true else false

private theorem evenIndex_next {n : Nat} (hn : n%2 = 0) (i : Fin n) :
    evenIndex (next i) = !(evenIndex i) := by
  have hib := i.isLt
  have hm : (next i).val%2 = 0 ↔ i.val%2 ≠ 0 := by
    change ((i.val+1)%n)%2 = 0 ↔ i.val%2 ≠ 0
    by_cases h : i.val+1 = n
    · rw [h,Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val+1<n)]
      omega
  by_cases h : i.val%2 = 0
  · have h' : (next i).val%2 ≠ 0 := fun e => (hm.mp e) h
    simp [evenIndex,h,h']
  · have h' : (next i).val%2 = 0 := hm.mpr h
    simp [evenIndex,h,h']

private theorem nextNextNe {n : Nat} (hn : 3 ≤ n) (i : Fin n) : next (next i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  change (((i.val+1)%n)+1)%n = i.val at hv
  rw [Nat.mod_add_mod, Nat.add_assoc] at hv
  change (i.val+2)%n = i.val at hv
  by_cases ht : i.val+2<n
  · rw [Nat.mod_eq_of_lt ht] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : i.val+2 ≥ n), Nat.mod_eq_of_lt (by omega : i.val+2-n<n)] at hv
    omega

/-- Adjoining one edge whose endpoints have the same colour in a bipartite
    graph cannot create any new simple even cycle of length at least three. -/
theorem same_color_edge_evenCycle {V : Type} {adj : V → V → Prop} {col : V → Bool}
    (bip : ∀ ⦃a b⦄, adj a b → col a ≠ col b) {u v : V} (same : col u = col v)
    {n : Nat} (h3 : 3 ≤ n) (heven : n%2 = 0) (hc : HasCycle n (addEdge adj u v)) :
    HasCycle n adj := by
  obtain ⟨p,ip,ep⟩ := hc
  let tag (i : Fin n) := Bool.xor (col (p i)) (evenIndex i)
  have normalized (i : Fin n) : tag i ≠ tag (next i) ↔ col (p i) = col (p (next i)) := by
    change (Bool.xor (col (p i)) (evenIndex i) ≠
      Bool.xor (col (p (next i))) (evenIndex (next i))) ↔ col (p i) = col (p (next i))
    rw [evenIndex_next heven]
    cases (col (p i)) <;> cases (col (p (next i))) <;> cases (evenIndex i) <;> decide
  have onlyNew (i : Fin n) (ht : tag i ≠ tag (next i)) :
      (p i = u ∧ p (next i) = v) ∨ (p i = v ∧ p (next i) = u) := by
    rcases ep i with old | new
    · exact False.elim ((bip old) ((normalized i).mp ht))
    · exact new
  have reverseImpossible {i j : Fin n} (h : p i = p (next j)) (h' : p (next i) = p j) : False := by
    have e := ip h
    have e' := ip h'
    apply nextNextNe h3 i
    exact (congrArg next e').trans e.symm
  have sole ⦃i j : Fin n⦄ (hi : tag i ≠ tag (next i)) (hj : tag j ≠ tag (next j)) : i = j := by
    rcases onlyNew i hi with ⟨hi1,hi2⟩ | ⟨hi1,hi2⟩ <;>
      rcases onlyNew j hj with ⟨hj1,hj2⟩ | ⟨hj1,hj2⟩
    · exact ip (hi1.trans hj1.symm)
    · exact False.elim (reverseImpossible (hi1.trans hj2.symm) (hi2.trans hj1.symm))
    · exact False.elim (reverseImpossible (hi1.trans hj2.symm) (hi2.trans hj1.symm))
    · exact ip (hi1.trans hj1.symm)
  have hpos : 0 < n := by omega
  have constant := tagsConstant hpos tag (fun {_ _} hi hj => sole hi hj)
  refine ⟨p,ip,?_⟩
  intro i
  have dif : col (p i) ≠ col (p (next i)) := fun he =>
    ((normalized i).mpr he) ((constant i).trans (constant (next i)).symm)
  rcases ep i with old | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact old
  · exact False.elim (dif (by rw [h,h']; exact same))
  · exact False.elim (dif (by rw [h,h']; exact same.symm))

#print axioms same_color_edge_evenCycle
#print axioms one_vertex_union_cycles

end Fusion
end Erdos64
