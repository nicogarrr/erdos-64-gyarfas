import Lean

namespace Erdos64

def Inj (f : α → β) : Prop := ∀ ⦃a b⦄, f a = f b → a = b

private theorem finCard {m n : Nat} (f : Fin m → Fin n) (hf : Inj f) : m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      let pivot := (f ⟨m, by omega⟩).val
      let g (i : Fin m) : Fin (n+1) := f ⟨i.val, by have := i.isLt; omega⟩
      have hne (i : Fin m) : (g i).val ≠ pivot := by
        intro hh
        have he := hf (Fin.ext hh)
        have hv := congrArg Fin.val he
        have hi := i.isLt
        change i.val = m at hv
        omega
      let h (i : Fin m) : Fin n := ⟨if (g i).val = n then pivot else (g i).val, by
        have hb := (g i).isLt
        have hp : pivot < n+1 := (f ⟨m, by omega⟩).isLt
        have hni := hne i
        split <;> omega⟩
      have hh : Inj h := by
        intro i j e
        have ev := congrArg Fin.val e
        change (if (g i).val = n then pivot else (g i).val) =
          (if (g j).val = n then pivot else (g j).val) at ev
        have gi : (g i).val ≠ pivot := hne i
        have gj : (g j).val ≠ pivot := hne j
        have eg : (g i).val = (g j).val := by
          split at ev <;> split at ev <;> omega
        have ef := hf (Fin.ext eg)
        exact Fin.ext (congrArg (fun x : Fin (m+1) => x.val) ef)
      have := ih h hh
      omega

private def seven (t : Fin 7) : Option (Fin 3 × Fin 2) :=
  if t.val = 0 then none else
    some (⟨(t.val-1)/2, by have := t.isLt; omega⟩,
      ⟨(t.val-1)%2, by omega⟩)

private theorem sevenInj : Inj seven := by
  intro i j e
  unfold seven at e
  split at e <;> split at e
  · apply Fin.ext; omega
  · contradiction
  · contradiction
  · have ep := Option.some.inj e
    have ea := congrArg (fun p : Fin 3 × Fin 2 => p.1.val) ep
    have eb := congrArg (fun p : Fin 3 × Fin 2 => p.2.val) ep
    change (i.val-1)/2 = (j.val-1)/2 at ea
    change (i.val-1)%2 = (j.val-1)%2 at eb
    apply Fin.ext
    omega

def HasC4 (adj : U → V → Prop) : Prop :=
  ∃ u w a b, u ≠ w ∧ a ≠ b ∧ adj u a ∧ adj w a ∧ adj u b ∧ adj w b

/-- A root and its six non-returning length-two walks force seven distinct
vertices on the root's side or a four-cycle. -/
theorem forkC4 {m n : Nat} (hm : m ≤ 6) (adj : Fin m → Fin n → Prop)
    (u : Fin m) (v : Fin 3 → Fin n) (w : Fin 3 → Fin 2 → Fin m)
    (iv : Inj v) (ev : ∀ a, adj u (v a)) (iw : ∀ a, Inj (w a))
    (ew : ∀ a b, adj (w a b) (v a)) (hroot : ∀ a b, w a b ≠ u) : HasC4 adj := by
  apply Classical.byContradiction
  intro hc
  let F : Option (Fin 3 × Fin 2) → Fin m := fun p =>
    match p with | none => u | some (a,b) => w a b
  have iF : Inj F := by
    intro p q e
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q => exact False.elim (hroot q.1 q.2 e.symm)
    | some p =>
      cases q with
      | none => exact False.elim (hroot p.1 p.2 e)
      | some q =>
        rcases p with ⟨a,i⟩
        rcases q with ⟨b,j⟩
        change w a i = w b j at e
        by_cases hab : a = b
        · subst b
          have hij := iw a e
          subst j
          rfl
        · exact False.elim (hc ⟨u, w a i, v a, v b, Ne.symm (hroot a i),
            fun hv => hab (iv hv), ev a, ew a i, ev b, e.symm ▸ ew b j⟩)
  have card := finCard (fun t => F (seven t)) (by
    intro _ _ e
    exact sevenInj (iF e))
  omega

/-- Listing each vertex's three distinct neighbors encodes the usual
simple cubic bipartite graph (parallel edges have been excluded). -/
structure CubicBipartite (m : Nat) where
  adj : Fin m → Fin m → Prop
  left : Fin m → Fin 3 → Fin m
  right : Fin m → Fin 3 → Fin m
  leftInj : ∀ u, Inj (left u)
  rightInj : ∀ v, Inj (right v)
  leftExact : ∀ u v, adj u v ↔ ∃ a, left u a = v
  rightExact : ∀ v u, adj u v ↔ ∃ a, right v a = u

private def skip (s : Fin 3) (i : Fin 2) : Fin 3 :=
  ⟨if i.val < s.val then i.val else i.val+1, by
    have := i.isLt; split <;> omega⟩

private theorem skipNot (s : Fin 3) (i : Fin 2) : skip s i ≠ s := by
  intro e
  have e' := congrArg Fin.val e
  change (if i.val < s.val then i.val else i.val+1) = s.val at e'
  split at e' <;> omega

private theorem skipInj (s : Fin 3) : Inj (skip s) := by
  intro i j e
  have e' := congrArg Fin.val e
  change (if i.val < s.val then i.val else i.val+1) =
     (if j.val < s.val then j.val else j.val+1) at e'
  apply Fin.ext
  split at e' <;> split at e' <;> omega

/-- The case m = 0 is intentionally excluded: the empty graph has no cycle. -/
theorem cubicBipartite_small_hasC4 {m : Nat} (hpos : 0 < m) (hm : m ≤ 6)
    (G : CubicBipartite m) : HasC4 G.adj := by
  let u : Fin m := ⟨0,hpos⟩
  let v := G.left u
  have ev (a : Fin 3) : G.adj u (v a) := (G.leftExact _ _).2 ⟨a,rfl⟩
  have hex (a : Fin 3) : ∃ s, G.right (v a) s = u := (G.rightExact _ _).1 (ev a)
  let s (a : Fin 3) : Fin 3 := Classical.choose (hex a)
  have hs (a : Fin 3) : G.right (v a) (s a) = u := Classical.choose_spec (hex a)
  let w (a : Fin 3) (i : Fin 2) := G.right (v a) (skip (s a) i)
  have hwi (a : Fin 3) : Inj (w a) := by
    intro i j e
    exact skipInj (s a) (G.rightInj (v a) e)
  have hwe (a : Fin 3) (i : Fin 2) : G.adj (w a i) (v a) :=
    (G.rightExact _ _).2 ⟨skip (s a) i,rfl⟩
  have hw0 (a : Fin 3) (i : Fin 2) : w a i ≠ u := fun e =>
    skipNot (s a) i (G.rightInj (v a) (e.trans (hs a).symm))
  exact forkC4 hm G.adj u v w (G.leftInj u) ev hwi hwe hw0

#print axioms forkC4
#print axioms cubicBipartite_small_hasC4

end Erdos64
