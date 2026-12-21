import Erdos64Subdivision

namespace Erdos64
namespace TutteCoxeter

open SubVertex

/-- Unordered two-element subsets of six points, stored increasingly. -/
structure Duad where
  a : Fin 6
  b : Fin 6
  increasing : a < b
  deriving DecidableEq

def disjoint (x y : Duad) : Prop :=
  x.a ≠ y.a ∧ x.a ≠ y.b ∧ x.b ≠ y.a ∧ x.b ≠ y.b

/-- Three pairwise disjoint pairs on six points, in canonical order. -/
structure Syntheme where
  x : Duad
  y : Duad
  z : Duad
  xy : x.a < y.a
  yz : y.a < z.a
  dxy : disjoint x y
  dxz : disjoint x z
  dyz : disjoint y z
  deriving DecidableEq

abbrev Vertex := Sum Duad Syntheme

def touches (p : Duad) (s : Syntheme) : Prop := p = s.x ∨ p = s.y ∨ p = s.z

def Adj : Vertex → Vertex → Prop
  | .inl p, .inr s => touches p s
  | .inr s, .inl p => touches p s
  | _, _ => False

instance adjDecidable (x y : Vertex) : Decidable (Adj x y) := by
  cases x <;> cases y <;> unfold Adj touches <;> infer_instance

theorem adjSymm {x y : Vertex} (h : Adj x y) : Adj y x := by
  cases x <;> cases y <;> exact h

private instance decDisjoint (x y : Duad) : Decidable (disjoint x y) := by
  unfold disjoint
  infer_instance

private def d12 : Duad := ⟨0,1,by decide⟩
private def d13 : Duad := ⟨0,2,by decide⟩
private def d24 : Duad := ⟨1,3,by decide⟩
private def d25 : Duad := ⟨1,4,by decide⟩
private def d26 : Duad := ⟨1,5,by decide⟩
private def d34 : Duad := ⟨2,3,by decide⟩
private def d35 : Duad := ⟨2,4,by decide⟩
private def d36 : Duad := ⟨2,5,by decide⟩
private def d45 : Duad := ⟨3,4,by decide⟩
private def d46 : Duad := ⟨3,5,by decide⟩
private def d56 : Duad := ⟨4,5,by decide⟩

private def s123645 : Syntheme := ⟨d12,d36,d45,by decide,by decide,by decide,by decide,by decide⟩
private def s132645 : Syntheme := ⟨d13,d26,d45,by decide,by decide,by decide,by decide,by decide⟩
private def s123546 : Syntheme := ⟨d12,d35,d46,by decide,by decide,by decide,by decide,by decide⟩
private def s132546 : Syntheme := ⟨d13,d25,d46,by decide,by decide,by decide,by decide,by decide⟩
private def s123456 : Syntheme := ⟨d12,d34,d56,by decide,by decide,by decide,by decide,by decide⟩
private def s132456 : Syntheme := ⟨d13,d24,d56,by decide,by decide,by decide,by decide,by decide⟩

def thetaNode (e k : Fin 3) : Vertex :=
  if e = 0 then if k = 0 then .inr s123645 else if k = 1 then .inl d45 else .inr s132645
  else if e = 1 then if k = 0 then .inr s123546 else if k = 1 then .inl d46 else .inr s132546
  else if k = 0 then .inr s123456 else if k = 1 then .inl d56 else .inr s132456

def thetaBase : SubVertex Unit Unit (Fin 3) → Vertex
  | left _ => .inl d12
  | right _ => .inl d13
  | mid e k => thetaNode e k

/-- 12 and 13 are joined by length-four paths through duads 45, 46 and 56.
The embedding is injective across all eleven vertices. -/
theorem explicitThetaInj : Inj thetaBase := by
  have hL : ∀ e k : Fin 3, thetaBase (.left ()) ≠ thetaNode e k := by decide
  have hR : ∀ e k : Fin 3, thetaBase (.right ()) ≠ thetaNode e k := by decide
  have hLR : thetaBase (.left ()) ≠ thetaBase (.right ()) := by decide
  have hM : ∀ e i f j : Fin 3, thetaNode e i = thetaNode f j → e = f ∧ i = j := by decide
  intro x y h
  cases x with
  | left u =>
    cases u
    cases y with
    | left v => cases v; rfl
    | right v => cases v; exact False.elim (hLR h)
    | mid e k => exact False.elim (hL e k h)
  | right u =>
    cases u
    cases y with
    | left v => cases v; exact False.elim (hLR h.symm)
    | right v => cases v; rfl
    | mid e k => exact False.elim (hR e k h)
  | mid e k =>
    cases y with
    | left v => cases v; exact False.elim (hL e k h.symm)
    | right v => cases v; exact False.elim (hR e k h.symm)
    | mid f j => obtain ⟨rfl,rfl⟩ := hM e k f j h; rfl

private theorem step0 : ∀ e, Adj (thetaBase (.left ())) (thetaNode e 0) := by decide
private theorem step1 : ∀ e, Adj (thetaNode e 0) (thetaNode e 1) := by decide
private theorem step2 : ∀ e, Adj (thetaNode e 1) (thetaNode e 2) := by decide
private theorem step3 : ∀ e, Adj (thetaNode e 2) (thetaBase (.right ())) := by decide

theorem explicitThetaEdges {x y : SubVertex Unit Unit (Fin 3)}
    (h : SubAdj (fun _ => ()) (fun _ => ()) x y) : Adj (thetaBase x) (thetaBase y) := by
  have hF {x y : SubVertex Unit Unit (Fin 3)}
      (h : Forward (fun _ => ()) (fun _ => ()) x y) : Adj (thetaBase x) (thetaBase y) := by
    obtain ⟨e, h⟩ := h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact step0 e
    · exact step1 e
    · exact step2 e
    · exact step3 e
  exact h.elim hF (fun h => adjSymm (hF h))

#print axioms explicitThetaInj
#print axioms explicitThetaEdges

end TutteCoxeter
end Erdos64
