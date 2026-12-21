import Erdos64TutteCoxeter

namespace Erdos64

/-- A graph with labelled m-element fibres and a unique neighbour in the
specified fibre above each neighbouring base vertex. The labels are globally
injective. For this theorem, extra edges in the upper graph do not matter. -/
structure LocalCover {B W : Type} (base : B → B → Prop) (adj : W → W → Prop) (m : Nat) where
  label : B → Fin m → W
  labelInj : Inj (fun p : B × Fin m => label p.1 p.2)
  symmetric : ∀ ⦃x y⦄, adj x y → adj y x
  pick : ∀ ⦃x y⦄, base x y → Fin m → Fin m
  edge : ∀ ⦃x y⦄ (h : base x y) (i : Fin m), adj (label x i) (label y (pick h i))
  unique : ∀ ⦃x y⦄ (h : base x y) (i j : Fin m),
    adj (label x i) (label y j) → j = pick h i

private def LocalCover.restrict {B B' W : Type} {base : B → B → Prop}
    {base' : B' → B' → Prop} {adj : W → W → Prop} {m : Nat}
    (C : LocalCover base adj m) (f : B' → B) (hf : Inj f)
    (he : ∀ ⦃x y⦄, base' x y → base (f x) (f y)) : LocalCover base' adj m where
  label x := C.label (f x)
  labelInj := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    have h : (f x,i) = (f y,j) := C.labelInj e
    have hxy : x = y := hf (congrArg Prod.fst h)
    have hij : i = j := congrArg Prod.snd h
    cases hxy; cases hij; rfl
  symmetric := C.symmetric
  pick {_ _} h i := C.pick (he h) i
  edge {_ _} h i := C.edge (he h) i
  unique {_ _} h i j e := C.unique (he h) i j e

private structure Perm (m : Nat) where
  go : Fin m → Fin m
  back : Fin m → Fin m
  gb : ∀ i, go (back i) = i
  bg : ∀ i, back (go i) = i

private theorem Perm.inj (P : Perm m) : Inj P.go := by
  intro i j h
  exact (P.bg i).symm.trans ((congrArg P.back h).trans (P.bg j))

private def Perm.thenP (P Q : Perm m) : Perm m where
  go := Q.go ∘ P.go
  back := P.back ∘ Q.back
  gb i := (congrArg Q.go (P.gb (Q.back i))).trans (Q.gb i)
  bg i := (congrArg P.back (Q.bg (P.go i))).trans (P.bg i)

private def edgePerm {B W : Type} {base : B → B → Prop} {adj : W → W → Prop}
    (C : LocalCover base adj m) {x y : B} (h : base x y) (h' : base y x) : Perm m where
  go := C.pick h
  back := C.pick h'
  gb j := (C.unique h (C.pick h' j) j (C.symmetric (C.edge h' j))).symm
  bg i := (C.unique h' (C.pick h i) i (C.symmetric (C.edge h i))).symm

open SubVertex

private abbrev TB := SubVertex Unit Unit (Fin 3)
private abbrev TA : TB → TB → Prop := SubAdj (fun _ => ()) (fun _ => ())
private abbrev TL {W : Type} (adj : W → W → Prop) (m : Nat) := LocalCover TA adj m

private theorem swapTA {x y : TB} : TA x y → TA y x := Or.symm

private theorem t0 (a : Fin 3) : TA (left ()) (mid a 0) :=
  Or.inl ⟨a, Or.inl ⟨rfl,rfl⟩⟩
private theorem t1 (a : Fin 3) : TA (mid a 0) (mid a 1) :=
  Or.inl ⟨a, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
private theorem t2 (a : Fin 3) : TA (mid a 1) (mid a 2) :=
  Or.inl ⟨a, Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
private theorem t3 (a : Fin 3) : TA (mid a 2) (right ()) :=
  Or.inl ⟨a, Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩

private def p0 (C : TL adj m) (a : Fin 3) : Perm m := edgePerm C (t0 a) (swapTA (t0 a))
private def p1 (C : TL adj m) (a : Fin 3) : Perm m := edgePerm C (t1 a) (swapTA (t1 a))
private def p2 (C : TL adj m) (a : Fin 3) : Perm m := edgePerm C (t2 a) (swapTA (t2 a))
private def p3 (C : TL adj m) (a : Fin 3) : Perm m := edgePerm C (t3 a) (swapTA (t3 a))

private def whole (C : TL adj m) (a : Fin 3) : Perm m := (((p0 C a).thenP (p1 C a)).thenP (p2 C a)).thenP (p3 C a)
private def initial (C : TL adj m) (a k : Fin 3) : Perm m :=
  if k = 0 then p0 C a
  else if k = 1 then (p0 C a).thenP (p1 C a)
  else ((p0 C a).thenP (p1 C a)).thenP (p2 C a)

private abbrev TV m := SubVertex (Fin m) (Fin m) (Fin m × Fin 3)

private def erase : TV m → TB
  | left _ => left ()
  | right _ => right ()
  | mid e k => mid e.2 k

private def sheet (C : TL adj m) : TV m → Fin m
  | left i => i
  | right i => i
  | mid e k => (initial C e.2 k).go e.1

private def embedded {W : Type} {adj : W → W → Prop} (C : TL adj m) (x : TV m) : W := C.label (erase x) (sheet C x)

private theorem embeddedInj (C : TL adj m) : Inj (embedded C) := by
  intro x y h
  have he : (erase x,sheet C x) = (erase y,sheet C y) := C.labelInj h
  have hb : erase x = erase y := congrArg Prod.fst he
  have hs : sheet C x = sheet C y := congrArg Prod.snd he
  cases x <;> cases y <;> simp [erase] at hb
  · exact congrArg left hs
  · exact congrArg right hs
  · rename_i e k e' k'
    rcases e with ⟨i,a⟩
    rcases e' with ⟨j,b⟩
    have hab : a = b := hb.1
    have hkk : k = k' := hb.2
    subst b; subst k'
    exact congrArg (fun z => mid (z,a) k) ((initial C a k).inj hs)

private def core (C : TL adj m) : CubicMulti m (Fin m × Fin 3) :=
  thetaCore (fun a => (whole C a).go) (fun a => (whole C a).back)
    (fun a => (whole C a).gb) (fun a => (whole C a).bg)

private theorem embeddedForward (C : TL adj m) {x y : TV m}
    (h : Forward (core C).l (core C).r x y) : adj (embedded C x) (embedded C y) := by
  obtain ⟨⟨i,a⟩, h⟩ := h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact C.edge (t0 a) i
  · exact C.edge (t1 a) ((p0 C a).go i)
  · exact C.edge (t2 a) (((p0 C a).thenP (p1 C a)).go i)
  · exact C.edge (t3 a) ((((p0 C a).thenP (p1 C a)).thenP (p2 C a)).go i)

private theorem thetaLift {W : Type} {adj : W → W → Prop} (C : TL adj m)
    (hpos : 0 < m) (hm : m ≤ 6) : HasCycle 8 adj ∨ HasCycle 16 adj := by
  have he {x y : TV m} (h : SubAdj (core C).l (core C).r x y) :
      adj (embedded C x) (embedded C y) :=
    h.elim (embeddedForward C) (fun h' => C.symmetric (embeddedForward C h'))
  exact (cubicMulti_small_subdivision (core C) hpos hm).imp
    (cycleTransfer (embedded C) (embeddedInj C) (fun {_ _} h => he h))
    (cycleTransfer (embedded C) (embeddedInj C) (fun {_ _} h => he h))

/-- Every locally bijective, uniformly m-sheeted cover of the duad-syntheme
    Tutte–Coxeter graph contains a simple cycle of length 8 or 16, for 1 ≤ m ≤ 6.
    `LocalCover` spells out the labelled fibres and the local lifting property. -/
theorem tutte_coxeter_cover_small {W : Type} {adj : W → W → Prop}
    (C : LocalCover TutteCoxeter.Adj adj m) (hpos : 0 < m) (hm : m ≤ 6) :
    HasCycle 8 adj ∨ HasCycle 16 adj :=
  thetaLift (C.restrict TutteCoxeter.thetaBase TutteCoxeter.explicitThetaInj
    (fun {_ _} h => TutteCoxeter.explicitThetaEdges h)) hpos hm

#print axioms edgePerm
#print axioms embeddedInj
#print axioms embeddedForward
#print axioms tutte_coxeter_cover_small

end Erdos64
