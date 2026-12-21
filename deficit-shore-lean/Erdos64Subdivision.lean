import Erdos64Small

namespace Erdos64

inductive SubVertex (L R E : Type) where
  | left : L → SubVertex L R E
  | right : R → SubVertex L R E
  | mid : E → Fin 3 → SubVertex L R E
  deriving DecidableEq

open SubVertex

def Forward (l : E → L) (r : E → R) (x y : SubVertex L R E) : Prop :=
  ∃ e, (x = left (l e) ∧ y = mid e 0) ∨
       (x = mid e 0 ∧ y = mid e 1) ∨
       (x = mid e 1 ∧ y = mid e 2) ∨
       (x = mid e 2 ∧ y = right (r e))

def SubAdj (l : E → L) (r : E → R) (x y : SubVertex L R E) : Prop :=
  Forward l r x y ∨ Forward l r y x

def next (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasCycle (n : Nat) (adj : V → V → Prop) : Prop :=
  ∃ p : Fin n → V, Inj p ∧ ∀ i, adj (p i) (p (next i))

theorem cycleTransfer {n : Nat} {adj : U → U → Prop} {adj' : V → V → Prop}
    (f : U → V) (hi : Inj f) (he : ∀ ⦃x y⦄, adj x y → adj' (f x) (f y))
    (h : HasCycle n adj) : HasCycle n adj' := by
  obtain ⟨p, ip, ep⟩ := h
  refine ⟨fun i => f (p i), ?_, fun i => he (ep i)⟩
  intro i j e
  exact ip (hi e)

def subMap (a : L' → L) (b : R' → R) (c : E' → E) : SubVertex L' R' E' → SubVertex L R E
  | left x => left (a x)
  | right x => right (b x)
  | mid x i => mid (c x) i

private theorem subMapInj (a : L' → L) (b : R' → R) (c : E' → E)
    (ia : Inj a) (ib : Inj b) (ic : Inj c) : Inj (subMap a b c) := by
  intro x y e
  cases x <;> cases y <;> simp [subMap] at e
  · cases ia e; rfl
  · cases ib e; rfl
  · rcases e with ⟨h, h'⟩
    cases ic h; cases h'; rfl

private theorem subMapForward {l' : E' → L'} {r' : E' → R'} {l : E → L} {r : E → R}
    (a : L' → L) (b : R' → R) (c : E' → E)
    (hl : ∀ e, a (l' e) = l (c e)) (hr : ∀ e, b (r' e) = r (c e))
    {x y : SubVertex L' R' E'} (h : Forward l' r' x y) :
    Forward l r (subMap a b c x) (subMap a b c y) := by
  rcases h with ⟨e, h⟩
  refine ⟨c e, ?_⟩
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Or.inl ⟨congrArg left (hl e), rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, congrArg right (hr e)⟩))

theorem subCycleTransfer {l' : E' → L'} {r' : E' → R'} {l : E → L} {r : E → R}
    (a : L' → L) (b : R' → R) (c : E' → E)
    (ia : Inj a) (ib : Inj b) (ic : Inj c)
    (hl : ∀ e, a (l' e) = l (c e)) (hr : ∀ e, b (r' e) = r (c e))
    (h : HasCycle n (SubAdj l' r')) : HasCycle n (SubAdj l r) := by
  apply cycleTransfer (subMap a b c) (subMapInj a b c ia ib ic) _ h
  intro x y hadj
  exact hadj.imp (subMapForward a b c hl hr) (subMapForward a b c hl hr)

private def l8 (_ : Fin 2) : Fin 1 := 0
private def r8 (_ : Fin 2) : Fin 1 := 0
private def p8 (i : Fin 8) : SubVertex (Fin 1) (Fin 1) (Fin 2) :=
  match i.val with
  | 0 => left 0 | 1 => mid 0 0 | 2 => mid 0 1 | 3 => mid 0 2
  | 4 => right 0 | 5 => mid 1 2 | 6 => mid 1 1 | _ => mid 1 0

private def l16 (e : Fin 4) : Fin 2 := if e = 0 ∨ e = 1 then 0 else 1
private def r16 (e : Fin 4) : Fin 2 := if e = 0 ∨ e = 3 then 0 else 1
private def p16 (i : Fin 16) : SubVertex (Fin 2) (Fin 2) (Fin 4) :=
  match i.val with
  | 0 => left 0 | 1 => mid 0 0 | 2 => mid 0 1 | 3 => mid 0 2
  | 4 => right 0 | 5 => mid 3 2 | 6 => mid 3 1 | 7 => mid 3 0
  | 8 => left 1 | 9 => mid 2 0 | 10 => mid 2 1 | 11 => mid 2 2
  | 12 => right 1 | 13 => mid 1 2 | 14 => mid 1 1 | _ => mid 1 0

private instance existsFinDec (p : Fin n → Prop) [∀ i, Decidable (p i)] :
    Decidable (∃ i, p i) := decidable_of_iff (¬ ∀ i, ¬ p i) Classical.not_forall_not

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem base8 : HasCycle 8 (SubAdj l8 r8) := by
  refine ⟨p8, ?_, ?_⟩
  · change ∀ i j, p8 i = p8 j → i = j
    decide
  · unfold SubAdj Forward
    decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem base16 : HasCycle 16 (SubAdj l16 r16) := by
  refine ⟨p16, ?_, ?_⟩
  · change ∀ i j, p16 i = p16 j → i = j
    decide
  · unfold SubAdj Forward
    decide

private def two (a b : V) (i : Fin 2) : V := if i = 0 then a else b
private def four (a b c d : V) (i : Fin 4) : V :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private theorem cases2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  have := i.isLt
  have h : i.val = 0 ∨ i.val = 1 := by omega
  exact h.imp Fin.ext Fin.ext

private theorem cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem twoInj (h : a ≠ b) : Inj (two a b) := by
  intro i j e
  rcases cases2 i with rfl | rfl <;> rcases cases2 j with rfl | rfl <;>
    simp [two] at e ⊢ <;> first | contradiction | exact h e.symm

private theorem fourInj (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Inj (four a b c d) := by
  intro i j e
  rcases cases4 i with rfl | rfl | rfl | rfl <;>
    rcases cases4 j with rfl | rfl | rfl | rfl <;>
    simp [four] at e ⊢ <;>
    first
    | contradiction
    | exact hab e.symm
    | exact hac e.symm
    | exact had e.symm
    | exact hbc e.symm
    | exact hbd e.symm
    | exact hcd e.symm

/-- Distinct parallel edges become a simple cycle of length 8. -/
theorem parallel_subdivision_hasC8 {l : E → L} {r : E → R} {e f : E}
    (hef : e ≠ f) (hl : l e = l f) (hr : r e = r f) : HasCycle 8 (SubAdj l r) := by
  refine subCycleTransfer (fun _ => l e) (fun _ => r e) (two e f)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun {_ _} _ => Subsingleton.elim _ _)
    (twoInj hef) ?_ ?_ base8
  · intro i
    rcases cases2 i with rfl | rfl <;> simp [l8, two, hl]
  · intro i
    rcases cases2 i with rfl | rfl <;> simp [r8, two, hr]

/-- Four distinct edges around two distinct vertices on each side become
    a simple cycle of length 16. -/
theorem square_subdivision_hasC16 {l : E → L} {r : E → R}
    {u v : L} {x y : R} (huv : u ≠ v) (hxy : x ≠ y)
    {a b c d : E}
    (la : l a = u) (ra : r a = x) (lb : l b = u) (rb : r b = y)
    (lc : l c = v) (rc : r c = y) (ld : l d = v) (rd : r d = x) :
    HasCycle 16 (SubAdj l r) := by
  have hab : a ≠ b := fun h => hxy ((ra.symm.trans (congrArg r h)).trans rb)
  have hac : a ≠ c := fun h => huv ((la.symm.trans (congrArg l h)).trans lc)
  have had : a ≠ d := fun h => huv ((la.symm.trans (congrArg l h)).trans ld)
  have hbc : b ≠ c := fun h => huv ((lb.symm.trans (congrArg l h)).trans lc)
  have hbd : b ≠ d := fun h => huv ((lb.symm.trans (congrArg l h)).trans ld)
  have hcd : c ≠ d := fun h => hxy (((rc.symm.trans (congrArg r h)).trans rd).symm)
  refine subCycleTransfer (two u v) (two x y) (four a b c d) (twoInj huv) (twoInj hxy)
    (fourInj hab hac had hbc hbd hcd) ?_ ?_ base16
  · intro i
    rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [l16, two, four, la, lb, lc, ld]
  · intro i
    rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [r16, two, four, ra, rb, rc, rd]

/-- Edges are distinct objects before parallel edges are ruled out. Each
incidence list contains exactly the three edges touching the vertex. -/
structure CubicMulti (m : Nat) (E : Type) where
  l : E → Fin m
  r : E → Fin m
  li : Fin m → Fin 3 → E
  ri : Fin m → Fin 3 → E
  liInj : ∀ u, Inj (li u)
  riInj : ∀ v, Inj (ri v)
  lExact : ∀ u e, l e = u ↔ ∃ a, li u a = e
  rExact : ∀ v e, r e = v ↔ ∃ a, ri v a = e

private theorem underlyingSquare {m : Nat} {E : Type} (G : CubicMulti m E)
    (noPar : ∀ ⦃e f : E⦄, G.l e = G.l f → G.r e = G.r f → e = f)
    (hpos : 0 < m) (hm : m ≤ 6) :
    HasC4 (fun u v => ∃ e, G.l e = u ∧ G.r e = v) := by
  have hl (u : Fin m) (a : Fin 3) : G.l (G.li u a) = u := (G.lExact _ _).2 ⟨a,rfl⟩
  have hr (v : Fin m) (a : Fin 3) : G.r (G.ri v a) = v := (G.rExact _ _).2 ⟨a,rfl⟩
  let S : CubicBipartite m := {
    adj := fun u v => ∃ e, G.l e = u ∧ G.r e = v
    left := fun u a => G.r (G.li u a)
    right := fun v a => G.l (G.ri v a)
    leftInj := by
      intro u a b e
      exact G.liInj u (noPar ((hl u a).trans (hl u b).symm) e)
    rightInj := by
      intro v a b e
      exact G.riInj v (noPar e ((hr v a).trans (hr v b).symm))
    leftExact := by
      intro u v
      constructor
      · rintro ⟨e,he,hv⟩
        obtain ⟨a, rfl⟩ := (G.lExact _ _).1 he
        exact ⟨a,hv⟩
      · rintro ⟨a,ha⟩
        exact ⟨G.li u a, hl u a, ha⟩
    rightExact := by
      intro v u
      constructor
      · rintro ⟨e,hu,he⟩
        obtain ⟨a, rfl⟩ := (G.rExact _ _).1 he
        exact ⟨a,hu⟩
      · rintro ⟨a,ha⟩
        exact ⟨G.ri v a, ha, hr v a⟩ }
  exact cubicBipartite_small_hasC4 hpos hm S

/-- No external catalogue: the length-four subdivision contains a simple
    cycle of length 8 or 16 when each side has between 1 and 6 vertices. -/
theorem cubicMulti_small_subdivision {m : Nat} {E : Type} (G : CubicMulti m E)
    (hpos : 0 < m) (hm : m ≤ 6) :
    HasCycle 8 (SubAdj G.l G.r) ∨ HasCycle 16 (SubAdj G.l G.r) := by
  by_cases h : ∃ e f : E, e ≠ f ∧ G.l e = G.l f ∧ G.r e = G.r f
  · obtain ⟨e,f,hef,hl,hr⟩ := h
    exact Or.inl (parallel_subdivision_hasC8 hef hl hr)
  · have noPar ⦃e f : E⦄ (hl : G.l e = G.l f) (hr : G.r e = G.r f) : e = f :=
      Classical.byContradiction (fun hne => h ⟨e,f,hne,hl,hr⟩)
    obtain ⟨u,v,x,y,huv,hxy,⟨a,la,ra⟩,⟨d,ld,rd⟩,⟨b,lb,rb⟩,⟨c,lc,rc⟩⟩ :=
      underlyingSquare G noPar hpos hm
    exact Or.inr (square_subdivision_hasC16 huv hxy la ra lb rb lc rc ld rd)

/-- Normal form for the lift of a theta's three length-four paths: each
    port gives a bijection from the left sheet labels to the right ones. -/
def thetaCore {m : Nat} (sigma tau : Fin 3 → Fin m → Fin m)
    (st : ∀ a v, sigma a (tau a v) = v)
    (ts : ∀ a u, tau a (sigma a u) = u) : CubicMulti m (Fin m × Fin 3) where
  l e := e.1
  r e := sigma e.2 e.1
  li u a := (u,a)
  ri v a := (tau a v,a)
  liInj _ := by intro a b e; exact congrArg Prod.snd e
  riInj _ := by intro a b e; exact congrArg Prod.snd e
  lExact u e := by
    rcases e with ⟨v,a⟩
    change v = u ↔ ∃ b, (u,b) = (v,a)
    constructor
    · intro h; subst v; exact ⟨a,rfl⟩
    · rintro ⟨_,h⟩; exact (congrArg Prod.fst h).symm
  rExact v e := by
    rcases e with ⟨u,a⟩
    change sigma a u = v ↔ ∃ b, (tau b v,b) = (u,a)
    constructor
    · intro h; exact ⟨a, congrArg (fun z => (z,a)) ((congrArg (tau a) h).symm.trans (ts a u))⟩
    · rintro ⟨b,h⟩
      have hab : b = a := congrArg Prod.snd h
      subst b
      have hu : tau a v = u := congrArg Prod.fst h
      exact (congrArg (sigma a) hu).symm.trans (st a v)

/-- The small theta result in its explicit three-bijection normal form,
    and in any ambient graph containing that subdivided graph injectively. -/
theorem theta_small_hasC8_or_C16 {m : Nat} {W : Type}
    (hpos : 0 < m) (hm : m ≤ 6)
    (sigma tau : Fin 3 → Fin m → Fin m)
    (st : ∀ a v, sigma a (tau a v) = v)
    (ts : ∀ a u, tau a (sigma a u) = u)
    (adj : W → W → Prop)
    (f : SubVertex (Fin m) (Fin m) (Fin m × Fin 3) → W) (hf : Inj f)
    (he : ∀ ⦃x y⦄, SubAdj (thetaCore sigma tau st ts).l (thetaCore sigma tau st ts).r x y →
      adj (f x) (f y)) : HasCycle 8 adj ∨ HasCycle 16 adj :=
  (cubicMulti_small_subdivision (thetaCore sigma tau st ts) hpos hm).imp
    (cycleTransfer f hf he) (cycleTransfer f hf he)

#print axioms cubicMulti_small_subdivision
#print axioms theta_small_hasC8_or_C16
#print axioms parallel_subdivision_hasC8
#print axioms square_subdivision_hasC16

end Erdos64
