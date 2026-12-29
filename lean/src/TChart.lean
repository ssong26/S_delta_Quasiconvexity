import TCount
import Mathlib.MeasureTheory.Constructions.Polish.Basic
open Set MeasureTheory
noncomputable section
namespace Morrey
abbrev Mark := Tor × Plane
def mark (p q : Plane) : Mark := (proj p,p-q)
def opposite (m : Mark) : Mark := (m.1-proj m.2,-m.2)
def direction (m : Mark) : Mark := (m.1,‖m.2‖⁻¹ • m.2)
theorem markReverse (p q : Plane) : opposite (mark p q) = mark q p := by
  unfold opposite mark
  simp only [neg_sub]
  congr 1
  change proj (p-(p-q)) = proj q
  rw [sub_sub_cancel]
theorem markSame (p q p' q' : Plane) :
    mark p q = mark p' q' ↔ ∃ n : Z, p = p'+shift n ∧ q = q'+shift n := by
  constructor
  · intro h
    have e : proj p = proj p' := congrArg Prod.fst h
    have l : p-q = p'-q' := congrArg Prod.snd h
    obtain ⟨n,d⟩ := (show p-p' ∈ range shift from QuotientAddGroup.eq_iff_sub_mem.mp e)
    refine ⟨n,?_,?_⟩
    · rw [d];abel
    · rw [d,show p = (p'-q')+q from (sub_eq_iff_eq_add.mp l)];abel
  · rintro ⟨n,rfl,rfl⟩
    rw [mark,mark,projShift,add_sub_add_right_eq_sub]

def firstChart (S : ℕ → Set ℝ) (L : ℕ → ℝ → Mark) (i : ℕ) :=
  S i \ L i ⁻¹' (⋃ j < i, L j '' S j)
def activeEnds (S : ℕ → Set ℝ) : Set EndIndex := {z | z.2.1 ∈ S z.1}
def bothEnds (L : ℕ → ℝ → Mark) (z : EndIndex) :=
  if z.2.2 then opposite (L z.1 z.2.1) else L z.1 z.2.1

variable {S : ℕ → Set ℝ} {L : ℕ → ℝ → Mark}
theorem firstMeas
    (m : ∀ i, MeasurableSet (S i)) (l : ∀ i, Measurable (L i))
    (h : ∀ i, InjOn (L i) (S i)) (i : ℕ) : MeasurableSet (firstChart S L i) :=
  (m i).diff ((MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (m j).image_of_measurable_injOn (l j) (h j)).preimage (l i))

theorem firstCovers (S : ℕ → Set ℝ) (L : ℕ → ℝ → Mark) :
    (⋃ i, L i '' firstChart S L i) = ⋃ i, L i '' S i := by
  classical
  apply subset_antisymm (iUnion_mono fun _ => image_mono sdiff_subset)
  intro z m
  have a := mem_iUnion.mp m
  obtain ⟨x,hx,e⟩ := Nat.find_spec a
  refine mem_iUnion.mpr ⟨Nat.find a,x,⟨hx,?_⟩,e⟩
  intro t
  obtain ⟨j,l,h⟩ := mem_iUnion₂.mp (show L (Nat.find a) x ∈ ⋃ j < Nat.find a, L j '' S j from t)
  exact Nat.find_min a l (e ▸ h)

theorem firstUnique (h : ∀ i, InjOn (L i) (S i)) {i j : ℕ} {x y : ℝ}
    (a : x ∈ firstChart S L i) (b : y ∈ firstChart S L j)
    (e : L i x = L j y) : i = j ∧ x = y := by
  rcases lt_trichotomy i j with t|rfl|t
  · exact (b.2 (mem_iUnion₂.mpr ⟨i,t,x,a.1,e⟩)).elim
  · exact ⟨rfl,h _ a.1 b.1 e⟩
  · exact (a.2 (mem_iUnion₂.mpr ⟨j,t,y,b.1,e.symm⟩)).elim

theorem uniqueEnd (h : ∀ i, InjOn (L i) (S i))
    (orient : ∀ i x, x ∈ S i → ∀ j y, y ∈ S j → L i x ≠ opposite (L j y)) :
    InjOn (bothEnds L) (activeEnds (firstChart S L)) := by
  have inj : Function.Injective opposite := by
    rintro ⟨a,b⟩ ⟨d,e⟩ l
    simp only [opposite,Prod.mk.injEq,neg_inj] at l
    obtain ⟨w,rfl⟩ := l
    rw [sub_left_inj] at w
    rw [w]
  rintro ⟨i,x,b⟩ a ⟨j,y,d⟩ m e
  change x ∈ firstChart S L i at a
  change y ∈ firstChart S L j at m
  cases b <;> cases d <;> simp only [bothEnds,Bool.false_eq_true,ite_false,ite_true] at e
  · obtain ⟨rfl,rfl⟩ := firstUnique h a m e
    rfl
  · exact (orient i x a.1 j y m.1 e).elim
  · exact (orient j y m.1 i x a.1 e.symm).elim
  · obtain ⟨rfl,rfl⟩ := firstUnique h a m (inj e)
    rfl
#print axioms markReverse
#print axioms markSame
#print axioms firstMeas
#print axioms firstCovers
#print axioms firstUnique
#print axioms uniqueEnd

