import Erdos64DeficitShore

namespace Erdos64.Fusion

/-- Independent audit corollary: a three-slot cover by potential cross pairs
    is already an exact cover by three actual cross edges under the audited hypotheses. -/
theorem audit_cut_exact {n a b : Nat} {F : Nat → Prop}
    (len : ∀ k, F k → 3 ≤ k ∧ k%2 = 0) (four : F 4) {adj : Fin n → Fin n → Prop}
    (degree : ∀ z, Deg3 adj z) (sy : Symm adj) (av : Avoids adj F) (minimal : ¬ SmallerCounterexample n F)
    (f : Fin a → Fin n) (g : Fin b → Fin n) (fi : Inj f) (gi : Inj g)
    (disj : ∀ i j, f i ≠ g j) (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (lport : Fin 3 → Fin a) (rport : Fin 3 → Fin b)
    (cross : ∀ x y, adj (f x) (g y) → ∃ i, lport i = x ∧ rport i = y)
    (nonsingle : 2 ≤ a) {c : Fin a → Bool}
    (bip : ∀ ⦃x y⦄, Induced adj f x y → c x ≠ c y) :
    Inj lport ∧ (∀ x y, adj (f x) (g y) ↔ ∃ i, lport i = x ∧ rport i = y) := by
  obtain ⟨ne01,ne02,ne12,d0,d1,d2,_⟩ := minimal_bipartite_shore_three_distinct_ports
    len four degree sy av minimal f g fi gi disj cover lport rport cross nonsingle bip
  have three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    have h := i.isLt
    have h' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases h' with he | he | he
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (Or.inl (Fin.ext he))
    · exact Or.inr (Or.inr (Fin.ext he))
  have li : Inj lport := by
    intro i j h
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl
    all_goals first | rfl | exact False.elim (ne01 h) | exact False.elim (ne02 h) |
      exact False.elim (ne12 h) | exact False.elim (ne01 h.symm) |
      exact False.elim (ne02 h.symm) | exact False.elim (ne12 h.symm)
  refine ⟨li, fun x y => ⟨cross x y,?_⟩⟩
  rintro ⟨i,rfl,rfl⟩
  have exists_cross : ∃ j, adj (f (lport i)) (g j) := by
    apply Classical.byContradiction
    intro hn
    have only_left (w : Fin n) (e : adj (f (lport i)) w) : ∃ j, f j = w := by
      rcases cover w with h | ⟨j,rfl⟩
      · exact h
      · exact False.elim (hn ⟨j,e⟩)
    obtain ⟨u,v,w,nuv,nuw,nvw,eu,ev,ew⟩ := degree (f (lport i))
    obtain ⟨u',rfl⟩ := only_left u eu
    obtain ⟨v',rfl⟩ := only_left v ev
    obtain ⟨w',rfl⟩ := only_left w ew
    have d : Deg3 (Induced adj f) (lport i) :=
      ⟨u',v',w',fun e => nuv (congrArg f e),fun e => nuw (congrArg f e),fun e => nvw (congrArg f e),eu,ev,ew⟩
    have h3 := (deg3_count_iff (VertexList.ofFin a) _ _).mpr d
    rcases three i with rfl | rfl | rfl
    · rw [d0] at h3; omega
    · rw [d1] at h3; omega
    · rw [d2] at h3; omega
  obtain ⟨j,ej⟩ := exists_cross
  obtain ⟨h,hl,hr⟩ := cross (lport i) j ej
  have hh := li hl
  subst h
  simpa only [hr] using ej

#print axioms audit_cut_exact
end Erdos64.Fusion
