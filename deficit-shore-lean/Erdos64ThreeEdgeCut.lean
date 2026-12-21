import Erdos64ThreePortGlue

namespace Erdos64
namespace Fusion

variable {V A B : Type}

/-- The relation induced on an indexed set of vertices. -/
def Induced (adj : V → V → Prop) (f : A → V) (x y : A) : Prop := adj (f x) (f y)

private theorem induced_symm {adj : V → V → Prop} (s : Symm adj) (f : A → V) : Symm (Induced adj f) := by
  intro x y e
  exact s e

private theorem induced_avoids {adj : V → V → Prop} {F : Nat → Prop} (av : Avoids adj F)
    (f : A → V) (fi : Inj f) : Avoids (Induced adj f) F := by
  intro k hk cyc
  exact av k hk (cycleTransfer f fi (fun {_ _} e => e) cyc)

private theorem restrict_deg2 {adj : V → V → Prop} (f : A → V) (g : B → V)
    (cover : ∀ z, (∃ a, f a = z) ∨ (∃ b, g b = z))
    (outer : ∀ ⦃y z⦄, adj (f x) (g y) → adj (f x) (g z) → y = z)
    (degree : Deg3 adj (f x)) : Deg2 (Induced adj f) x := by
  obtain ⟨i,j,k,nij,nik,njk,ei,ej,ek⟩ := degree
  rcases cover i with ⟨iL,rfl⟩|⟨iR,rfl⟩ <;>
    rcases cover j with ⟨jL,rfl⟩|⟨jR,rfl⟩ <;>
    rcases cover k with ⟨kL,rfl⟩|⟨kR,rfl⟩
  all_goals first
  | exact ⟨iL,jL,fun e => nij (congrArg f e),ei,ej⟩
  | exact ⟨iL,kL,fun e => nik (congrArg f e),ei,ek⟩
  | exact ⟨jL,kL,fun e => njk (congrArg f e),ej,ek⟩
  | exact False.elim (nij (congrArg g (outer ei ej)))
  | exact False.elim (nik (congrArg g (outer ei ek)))
  | exact False.elim (njk (congrArg g (outer ej ek)))

private theorem restrict_deg3 {adj : V → V → Prop} (f : A → V) (g : B → V)
    (cover : ∀ z, (∃ a, f a = z) ∨ (∃ b, g b = z))
    (outer : ∀ y, ¬ adj (f x) (g y)) (degree : Deg3 adj (f x)) : Deg3 (Induced adj f) x := by
  have inSide (v : V) (e : adj (f x) v) : ∃ i, f i = v := by
    rcases cover v with s | ⟨i,rfl⟩
    · exact s
    · exact False.elim (outer i e)
  obtain ⟨i,j,k,nij,nik,njk,ei,ej,ek⟩ := degree
  obtain ⟨i,rfl⟩ := inSide i ei
  obtain ⟨j,rfl⟩ := inSide j ej
  obtain ⟨k,rfl⟩ := inSide k ek
  exact ⟨i,j,k,fun e => nij (congrArg f e),fun e => nik (congrArg f e),
    fun e => njk (congrArg f e),ei,ej,ek⟩

/-- The only edges across the cut are the three indicated, and on each side
    their endpoints are distinct. The lists of sides cover the graph. The
    disjointness field records that this is genuinely a partition of vertices. -/
structure ThreeEdgeCut (adj : V → V → Prop) (f : Fin a → V) (g : Fin b → V) where
  left : Fin 3 → Fin a
  right : Fin 3 → Fin b
  leftInj : Inj left
  rightInj : Inj right
  cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z)
  disjoint : ∀ x y, f x ≠ g y
  exactCross : ∀ x y, adj (f x) (g y) ↔ ∃ i, left i = x ∧ right i = y

private theorem nonports (s : Fin 3 → A) {x : A}
    (h0 : x ≠ s 0) (h1 : x ≠ s 1) (h2 : x ≠ s 2) (i : Fin 3) : s i ≠ x := by
  have hi := i.isLt
  have hd : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hd with he | he | he
  · rw [show i = 0 from Fin.ext he]
    exact Ne.symm h0
  · rw [show i = 1 from Fin.ext he]
    exact Ne.symm h1
  · rw [show i = 2 from Fin.ext he]
    exact Ne.symm h2

private theorem pair01 : (0 : Fin 3) ≠ 1 := by decide
private theorem pair02 : (0 : Fin 3) ≠ 2 := by decide
private theorem pair12 : (1 : Fin 3) ≠ 2 := by decide

/-- Extract port degree bounds directly. The three listed endpoints must be
    different on the side being extracted, but the opposite endpoints may
    repeat. Only coverage by the crossing-edge list is needed for the bounds. -/
def extract_three_ports_left {adj : V → V → Prop} {f : Fin a → V} {g : Fin b → V}
    (lport : Fin 3 → Fin a) (rport : Fin 3 → Fin b) (li : Inj lport)
    (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (cross : ∀ x y, adj (f x) (g y) → ∃ i, lport i = x ∧ rport i = y)
    (degree : ∀ z, Deg3 adj z) : ThreePorts (Induced adj f) where
  u := lport 0
  v := lport 1
  w := lport 2
  uv h := pair01 (li h)
  uw h := pair02 (li h)
  vw h := pair12 (li h)
  du := make _
  dv := make _
  dw := make _
  other x h0 h1 h2 := restrict_deg3 f g cover (by
    intro y hy
    obtain ⟨i,hi,_⟩ := cross x y hy
    exact nonports lport h0 h1 h2 i hi) (degree (f x))
where
  make (x : Fin a) : Deg2 (Induced adj f) x :=
    restrict_deg2 f g cover (by
      intro y z hy hz
      obtain ⟨i,hi,yi⟩ := cross x y hy
      obtain ⟨j,hj,zj⟩ := cross x z hz
      have hij := li (hi.trans hj.symm)
      exact yi.symm.trans ((congrArg rport hij).trans zj)) (degree (f x))

/-- Extract the port bounds from an exact matched three-edge cut. -/
def ThreeEdgeCut.leftPorts {adj : V → V → Prop} {f : Fin a → V} {g : Fin b → V}
    (C : ThreeEdgeCut adj f g) (degree : ∀ z, Deg3 adj z) : ThreePorts (Induced adj f) :=
  extract_three_ports_left C.left C.right C.leftInj C.cover
    (fun x y => (C.exactCross x y).mp) degree

/-- Reverse the roles of the two sides of an undirected cut. -/
def ThreeEdgeCut.reverse {adj : V → V → Prop} {f : Fin a → V} {g : Fin b → V}
    (C : ThreeEdgeCut adj f g) (symm : Symm adj) : ThreeEdgeCut adj g f where
  left := C.right
  right := C.left
  leftInj := C.rightInj
  rightInj := C.leftInj
  cover z := Or.symm (C.cover z)
  disjoint x y := Ne.symm (C.disjoint y x)
  exactCross x y := by
    constructor
    · intro e
      obtain ⟨i,hx,hy⟩ := (C.exactCross y x).mp (symm e)
      exact ⟨i,hy,hx⟩
    · rintro ⟨i,hx,hy⟩
      exact symm ((C.exactCross y x).mpr ⟨i,hy,hx⟩)

private theorem finCardCut {m n : Nat} (f : Fin m → Fin n) (hf : Inj f) : m ≤ n := by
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

private def sumAt {a b : Nat} (i : Fin (a+b)) : Sum (Fin a) (Fin b) :=
  if hi : i.val < a then .inl ⟨i.val,hi⟩ else
    .inr ⟨i.val-a, by have := i.isLt; omega⟩

private def sumIndex {a b : Nat} (s : Sum (Fin a) (Fin b)) : Fin (a+b) :=
  match s with
  | .inl i => ⟨i.val, by have := i.isLt; omega⟩
  | .inr j => ⟨a+j.val, by have := j.isLt; omega⟩

private theorem sumAtIndex {a b : Nat} (s : Sum (Fin a) (Fin b)) : sumAt (sumIndex s) = s := by
  cases s with
  | inl i =>
    simp [sumAt, sumIndex, i.isLt]
  | inr j =>
    have h : ¬a+j.val<a := by omega
    simp [sumAt, sumIndex, h]
    apply Fin.ext
    change a+j.val-a=j.val
    omega

private theorem sumIndexAt {a b : Nat} (i : Fin (a+b)) : sumIndex (sumAt i) = i := by
  apply Fin.ext
  unfold sumAt
  split
  · rfl
  · change a+(i.val-a)=i.val
    omega

/-- The sum of the two side sizes is the ambient order. This follows from the
    input cover, disjointness and two injective label maps. -/
theorem ThreeEdgeCut.sizes {n a b : Nat} {adj : Fin n → Fin n → Prop}
    {f : Fin a → Fin n} {g : Fin b → Fin n} (C : ThreeEdgeCut adj f g)
    (fi : Inj f) (gi : Inj g) : a+b=n := by
  let label : Sum (Fin a) (Fin b) → Fin n := fun s => match s with
    | .inl x => f x
    | .inr y => g y
  have injLabel : Inj label := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (fi h)
      | inr y => exact False.elim (C.disjoint x y h)
    | inr x =>
      cases y with
      | inl y => exact False.elim (C.disjoint y x h.symm)
      | inr y => exact congrArg Sum.inr (gi h)
  let H (i : Fin (a+b)) := label (sumAt i)
  have injH : Inj H := by
    intro x y e
    have es := injLabel e
    exact (sumIndexAt x).symm.trans ((congrArg sumIndex es).trans (sumIndexAt y))
  have ontoH (z : Fin n) : ∃ i, H i = z := by
    rcases C.cover z with ⟨x,hx⟩|⟨y,hy⟩
    · refine ⟨sumIndex (.inl x),?_⟩
      change label (sumAt (sumIndex (.inl x))) = z
      rw [sumAtIndex]
      exact hx
    · refine ⟨sumIndex (.inr y),?_⟩
      change label (sumAt (sumIndex (.inr y))) = z
      rw [sumAtIndex]
      exact hy
  let K (z : Fin n) := Classical.choose (ontoH z)
  have inv (z : Fin n) : H (K z) = z := Classical.choose_spec (ontoH z)
  have injK : Inj K := by
    intro x y e
    exact (inv x).symm.trans ((congrArg H e).trans (inv y))
  exact Nat.le_antisymm (finCardCut H injH) (finCardCut K injK)

/-- A matched three-edge separation of two bipartite sides yields an actual
    smaller counterexample. Both colours refer to induced sides, independently. -/
theorem three_edge_cut_smaller {n a b : Nat} {adj : Fin n → Fin n → Prop} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (symm : Symm adj) (degree : ∀ z, Deg3 adj z)
    (av : Avoids adj F) {f : Fin a → Fin n} {g : Fin b → Fin n} (fi : Inj f) (gi : Inj g)
    (C : ThreeEdgeCut adj f g) {cl : Fin a → Bool} {cr : Fin b → Bool}
    (bl : ∀ ⦃x y⦄, Induced adj f x y → cl x ≠ cl y)
    (br : ∀ ⦃x y⦄, Induced adj g x y → cr x ≠ cr y) : SmallerCounterexample n F := by
  have pos := (C.left 0).isLt
  have sizes := C.sizes fi gi
  exact smaller_of_two_three_port_pieces len (induced_symm symm f) (induced_symm symm g)
    bl br (induced_avoids av f fi) (induced_avoids av g gi)
    (C.leftPorts degree) ((C.reverse symm).leftPorts degree) (by omega)

/-- A bipartite side of order at most half also gives a smaller counterexample
    by duplication, without any colouring premise on the other side. -/
theorem three_edge_cut_small_side_smaller {n a b : Nat} {adj : Fin n → Fin n → Prop} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (symm : Symm adj) (degree : ∀ z, Deg3 adj z)
    (av : Avoids adj F) {f : Fin a → Fin n} {g : Fin b → Fin n} (fi : Inj f)
    (C : ThreeEdgeCut adj f g) {cl : Fin a → Bool}
    (bl : ∀ ⦃x y⦄, Induced adj f x y → cl x ≠ cl y)
    (size : a ≤ n/2) : SmallerCounterexample n F := by
  have pos := (C.left 0).isLt
  exact smaller_of_duplicate_three_port len (induced_symm symm f) bl (induced_avoids av f fi)
    (C.leftPorts degree) (by omega)

/-- One-sided strengthening: for the bipartite smaller side, three distinct
    endpoints on that side suffice; the opposite endpoints may repeat. -/
theorem three_edge_cut_distinct_small_side_smaller {n a b : Nat} {adj : Fin n → Fin n → Prop} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (symm : Symm adj) (degree : ∀ z, Deg3 adj z)
    (av : Avoids adj F) {f : Fin a → Fin n} {g : Fin b → Fin n} (fi : Inj f)
    (lport : Fin 3 → Fin a) (rport : Fin 3 → Fin b) (li : Inj lport)
    (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (cross : ∀ x y, adj (f x) (g y) → ∃ i, lport i = x ∧ rport i = y)
    {cl : Fin a → Bool} (bl : ∀ ⦃x y⦄, Induced adj f x y → cl x ≠ cl y)
    (size : a ≤ n/2) : SmallerCounterexample n F := by
  have pos := (lport 0).isLt
  exact smaller_of_duplicate_three_port len (induced_symm symm f) bl (induced_avoids av f fi)
    (extract_three_ports_left lport rport li cover cross degree) (by omega)

/-- Restatement of the two-sided result in the form used in a global minimum. -/
theorem minimal_excludes_bipartite_three_edge_cut {n a b : Nat} {adj : Fin n → Fin n → Prop} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (symm : Symm adj) (degree : ∀ z, Deg3 adj z)
    (av : Avoids adj F) (minimal : ¬ SmallerCounterexample n F)
    {f : Fin a → Fin n} {g : Fin b → Fin n} (fi : Inj f) (gi : Inj g)
    (C : ThreeEdgeCut adj f g) {cl : Fin a → Bool} {cr : Fin b → Bool}
    (bl : ∀ ⦃x y⦄, Induced adj f x y → cl x ≠ cl y)
    (br : ∀ ⦃x y⦄, Induced adj g x y → cr x ≠ cr y) : False :=
  minimal (three_edge_cut_smaller len symm degree av fi gi C bl br)

#print axioms extract_three_ports_left
#print axioms three_edge_cut_distinct_small_side_smaller
#print axioms minimal_excludes_bipartite_three_edge_cut
#print axioms ThreeEdgeCut.sizes
#print axioms ThreeEdgeCut.leftPorts
#print axioms three_edge_cut_smaller
#print axioms three_edge_cut_small_side_smaller

end Fusion
end Erdos64
