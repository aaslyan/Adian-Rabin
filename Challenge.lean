module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

/-!
# The Adian–Rabin and Novikov–Boone theorems: advertised statements

**Finite presentations.** `FinPres` is a finite group presentation: a number of generators
`numGens` and a list of relators, each a word over `Fin numGens × Bool` (a generator and an
exponent sign, `true` for `+1`). `F.Group` is Mathlib's `PresentedGroup` on these relators, and
`F.mkWord w` is the image of the word `w` in it.

**Computability over presentations.** `ComputablePred` needs a `Primcodable FinPres` instance.
It is the obvious one: a presentation is encoded as its raw form
`(numGens, relators with generator indices as naturals)` (`toRaw`), the valid raw forms (every
index `< numGens`, `validRaw`) form a primitive recursive subtype of
`ℕ × List (List (ℕ × Bool))`, and `equivValidRaw` identifies `FinPres` with that subtype.

**Markov properties.** A group property `P` (`GroupProp`) is a Markov property of finitely
presented groups if it is invariant under isomorphism, some finitely presented group has it,
and some finitely presented group embeds in no finitely presented group that has it.

The definitions below are copied verbatim from `Adian/Statement.lean` (a source comparison).
Comparator checks the eleven theorems below against the development.

* `novikov_boone` — some finite presentation has an undecidable word problem.
* `adian_rabin` — no Markov property of finitely presented groups is decidable from a finite
  presentation.
* `undecidable_*` — the classical instances: being trivial, finite, abelian, torsion-free,
  free, cyclic, solvable, nilpotent, or having a decidable word problem is undecidable.
-/

namespace Adian

section Words

variable {α β : Type*}

/-- Map generator indices in a raw word. -/
def mapWord (f : α → β) (w : List (α × Bool)) : List (β × Bool) :=
  w.map fun p => (f p.1, p.2)

end Words


/-- A concrete finite group presentation: `numGens` generators indexed by `Fin numGens` and
a finite list of relators (each a word in generators and their inverses). -/
structure FinPres where
  /-- Number of generators. -/
  numGens : ℕ
  /-- Finite list of defining relators. -/
  relators : List (List (Fin numGens × Bool))
  deriving DecidableEq

namespace FinPres

/-- The finite set of defining relators in `FreeGroup (Fin P.numGens)`. -/
def relSet (P : FinPres) : Set (FreeGroup (Fin P.numGens)) :=
  FreeGroup.mk '' {r | r ∈ P.relators}

/-- The group presented by `P`. -/
abbrev Group (P : FinPres) : Type :=
  PresentedGroup P.relSet

/-- The canonical generator image in `P.Group`. -/
def ofGen {P : FinPres} (i : Fin P.numGens) : P.Group :=
  PresentedGroup.of i

/-- Evaluate a raw word in `P.Group`. -/
def mkWord {P : FinPres} (w : List (Fin P.numGens × Bool)) : P.Group :=
  PresentedGroup.mk P.relSet (FreeGroup.mk w)


/-! ### Primcodable structure on `FinPres` -/

/-- Raw encoding of a finite presentation as `(numGens, relators)` with natural-number indices. -/
def toRaw (P : FinPres) : ℕ × List (List (ℕ × Bool)) :=
  (P.numGens, P.relators.map (mapWord Fin.val))

/-- Validity predicate for a raw presentation: all generator indices are `< numGens`. -/
def validRaw (p : ℕ × List (List (ℕ × Bool))) : Bool :=
  p.2.all fun r => r.all fun l => decide (l.1 < p.1)

theorem validRaw_iff {p : ℕ × List (List (ℕ × Bool))} :
    validRaw p = true ↔ ∀ r ∈ p.2, ∀ l ∈ r, l.1 < p.1 := by
  simp [validRaw, List.all_eq_true]

theorem validRaw_toRaw (P : FinPres) : validRaw P.toRaw = true := by
  rw [validRaw_iff]
  intro r hr l hl
  obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.mp hl
  exact i.isLt

/-- Construct a `FinPres` from a validated raw presentation. -/
def ofValidRaw (p : { p : ℕ × List (List (ℕ × Bool)) // validRaw p = true }) : FinPres where
  numGens := p.1.1
  relators :=
    p.1.2.attach.map fun ⟨r, hr⟩ =>
      r.attach.map fun ⟨⟨k, b⟩, hl⟩ =>
        (⟨k, validRaw_iff.mp p.2 r hr (k, b) hl⟩, b)

/-- Equivalence between `FinPres` and the subtype of valid raw presentations. -/
def equivValidRaw : FinPres ≃ { p : ℕ × List (List (ℕ × Bool)) // validRaw p = true } where
  toFun P := ⟨P.toRaw, validRaw_toRaw P⟩
  invFun := ofValidRaw
  left_inv P := by
    rcases P with ⟨n, rs⟩
    simp only [ofValidRaw, toRaw]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map]
      apply List.ext_getElem
      · simp [mapWord]
      · intro j hj1 hj2
        simp [mapWord]
  right_inv p := by
    rcases p with ⟨⟨n, rs⟩, hp⟩
    ext1
    simp only [ofValidRaw, toRaw]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map]
      apply List.ext_getElem
      · simp [mapWord]
      · intro j hj1 hj2
        simp [mapWord]

theorem primrec_validRaw : Primrec validRaw := by
  have hinner : Primrec₂ (fun (n : ℕ) (r : List (ℕ × Bool)) =>
      r.all fun l => decide (l.1 < n)) := by
    have h := Primrec.list_foldr (α := ℕ × List (ℕ × Bool)) (β := ℕ × Bool) (σ := Bool)
      Primrec.snd (Primrec.const true)
      (Primrec.to₂ (Primrec.and.comp
        (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))
    refine h.of_eq fun q => ?_
    rcases q with ⟨n, r⟩
    induction r with
    | nil => rfl
    | cons l r ih =>
      simp [List.all_cons, ih]
  have houter := Primrec.list_foldr (α := ℕ × List (List (ℕ × Bool))) (β := List (ℕ × Bool))
    (σ := Bool) Primrec.snd (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp
      (hinner.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))
  refine houter.of_eq fun q => ?_
  rcases q with ⟨n, rs⟩
  simp only [validRaw]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [List.all_cons, ih]

theorem primrecPred_validRaw : PrimrecPred (fun p => validRaw p = true) :=
  Primrec.eq.comp primrec_validRaw (Primrec.const true)

@[instance_reducible]
def validRawPrimcodable :
    Primcodable { p : ℕ × List (List (ℕ × Bool)) // validRaw p = true } :=
  Primcodable.subtype primrecPred_validRaw

instance : Primcodable FinPres :=
  letI := validRawPrimcodable
  Primcodable.ofEquiv { p : ℕ × List (List (ℕ × Bool)) // validRaw p = true } equivValidRaw

end FinPres

/-- A property of groups (living in `Type`). -/
abbrev GroupProp : Type 1 := ∀ (G : Type) [Group G], Prop

/-- A group property is abstract if it is invariant under group isomorphism. -/
def GroupProp.IsAbstract (P : GroupProp) : Prop :=
  ∀ {G H : Type} [Group G] [Group H], (G ≃* H) → (P G ↔ P H)

/-- A **Markov property** of finitely presented groups:
1. It is invariant under group isomorphism (`abstract`).
2. Some finitely presented group satisfies `P` (`exists_pos`).
3. Some finitely presented group `Π₂.Group` cannot embed into any finitely presented group
   satisfying `P` (`exists_neg`). -/
structure IsMarkovProperty (P : GroupProp) : Prop where
  abstract : P.IsAbstract
  exists_pos : ∃ F₁ : FinPres, P F₁.Group
  exists_neg : ∃ F₂ : FinPres,
    ∀ (G : Type) [Group G], Group.IsFinitelyPresented G →
      (∃ f : F₂.Group →* G, Function.Injective f) → ¬ P G

/-- Abstract property of having a decidable word problem (for a finitely presented group). -/
def HasDecidableWordProblem (G : Type) [Group G] : Prop :=
  ∃ F : FinPres, Nonempty (G ≃* F.Group) ∧
    ComputablePred (fun w : List (Fin F.numGens × Bool) => F.mkWord w = 1)

/-- **Novikov–Boone theorem.** Some finite presentation has an undecidable word problem:
no computable procedure decides, for a word `w`, whether `w = 1` in the presented group. -/
theorem novikov_boone :
    ∃ P : FinPres,
      ¬ ComputablePred (fun w : List (Fin P.numGens × Bool) => P.mkWord w = 1) := by
  sorry

/-- **Adian–Rabin theorem.** No Markov property of finitely presented groups is decidable:
there is no computable procedure that decides, from a finite presentation `F`, whether
`F.Group` has the property. -/
theorem adian_rabin (P : GroupProp) (hP : IsMarkovProperty P) :
    ¬ ComputablePred (fun F : FinPres => P F.Group) := by
  sorry

/-- Triviality of a finitely presented group is undecidable. -/
theorem undecidable_trivial :
    ¬ ComputablePred (fun F : FinPres => Subsingleton F.Group) := by
  sorry

/-- Finiteness of a finitely presented group is undecidable. -/
theorem undecidable_finite :
    ¬ ComputablePred (fun F : FinPres => Finite F.Group) := by
  sorry

/-- Commutativity of a finitely presented group is undecidable. -/
theorem undecidable_abelian :
    ¬ ComputablePred (fun F : FinPres => ∀ x y : F.Group, x * y = y * x) := by
  sorry

/-- Torsion-freeness of a finitely presented group is undecidable. -/
theorem undecidable_torsionFree :
    ¬ ComputablePred (fun F : FinPres => ∀ g : F.Group, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1) := by
  sorry

/-- Freeness of a finitely presented group is undecidable. -/
theorem undecidable_free :
    ¬ ComputablePred (fun F : FinPres => ∃ ι : Type, Nonempty (F.Group ≃* FreeGroup ι)) := by
  sorry

/-- Cyclicity of a finitely presented group is undecidable. -/
theorem undecidable_cyclic :
    ¬ ComputablePred (fun F : FinPres => IsCyclic F.Group) := by
  sorry

/-- Solvability of a finitely presented group is undecidable. -/
theorem undecidable_solvable :
    ¬ ComputablePred (fun F : FinPres => Group.IsSolvable F.Group) := by
  sorry

/-- Nilpotency of a finitely presented group is undecidable. -/
theorem undecidable_nilpotent :
    ¬ ComputablePred (fun F : FinPres => Group.IsNilpotent F.Group) := by
  sorry

/-- Having a decidable word problem is undecidable: no computable procedure decides, from a
finite presentation `F`, whether the word problem of `F` is decidable. -/
theorem undecidable_decidableWordProblem :
    ¬ ComputablePred (fun F : FinPres =>
      ComputablePred (fun w : List (Fin F.numGens × Bool) => F.mkWord w = 1)) := by
  sorry

end Adian
