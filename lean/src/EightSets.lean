import LLocal
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

def drop8 (u : Plane → Plane) (c ε β : ℝ) (K : Set Plane) :=
  (released u K c ε \ farZone u c β) ∩ cell
def pairs8 (u : Plane → Plane) (c ε β : ℝ) (K : Set Plane) :=
  {z : Plane × Plane | z.1 ∈ drop8 u c ε β K ∧ z.2 ∈ K ∧
    slack u c z.1 z.2 < ε*dist z.1 z.2}
def gap8 (u : Plane → Plane) (c : ℝ) (p : Plane) := c-X (jacobian u p)
def high8 (u : Plane → Plane) (c ε β γ : ℝ) (K : Set Plane) :=
  {p | ∃ q, (p,q) ∈ pairs8 u c ε β K ∧ γ ≤ tilt u c p q}
def thin8 (u : Plane → Plane) (c ε C₀ : ℝ) :=
  {p | gap8 u c p ≤ C₀*Real.sqrt ε}
def dy8 (i : ℕ) := (1/2:ℝ)^i
def bin8 (i : ℕ) := Ioc (dy8 (i+1)) (dy8 i)
def low8 (α : Plane → ℝ) (lam : ℝ) := {s | α s ≤ lam}
def tang8 (u : Plane → Plane) (c ε β γ Λ : ℝ) (K : Set Plane)
    (α : Plane → ℝ) (nearest : Plane → Plane) :=
  {p | ∃ q, (p,q) ∈ pairs8 u c ε β K ∧ tilt u c p q < γ ∧
    ∃ i, tilt u c p q ∈ bin8 i ∧ α (nearest p) ≤ Λ*Real.sqrt (dy8 i)}
def class8 (u : Plane → Plane) (c ε β γ C₀ Λ : ℝ) (K : Set Plane)
    (α : Plane → ℝ) (nearest : Plane → Plane) (i j : ℕ) :=
  {z ∈ pairs8 u c ε β K | z.1 ∉ thin8 u c ε C₀ ∧
    tilt u c z.1 z.2 < γ ∧ tilt u c z.1 z.2 ∈ bin8 i ∧
    gap8 u c z.1 ∈ bin8 j ∧ Λ*Real.sqrt (dy8 i) < α (nearest z.1)}
def hits8 (P : ℕ → ℕ → Set (Plane × Plane)) (π : Plane → Plane)
    (side : Plane → Bool) (o : Bool) (s : Plane) :=
  {ij : ℕ × ℕ | ∃ z ∈ P ij.1 ij.2, π z.1 = s ∧ side z.1 = o}
def mass8 (P : ℕ → ℕ → Set (Plane × Plane)) (π : Plane → Plane)
    (side : Plane → Bool) (o : Bool) (s : Plane) :=
  ∑' ij : hits8 P π side o s, dy8 ij.val.2 / dy8 ij.val.1
def bad8 (u : Plane → Plane) (c ε : ℝ) (A T : Set Plane) (π : Plane → Plane) (α : Plane → ℝ) (lam : ℝ) :=
  (A ∪ T ∪ π ⁻¹' low8 α lam) ∪ {p | gap8 u c p ≤ 4*ε}





