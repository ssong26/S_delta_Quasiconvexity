import JChain
open Set MeasureTheory
noncomputable section
namespace Morrey
variable {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}

theorem rayFlip (p q : Plane) : rayDir p q = -rayDir q p := by
  unfold rayDir
  rw [dist_comm,← smul_neg,neg_sub]

theorem endChart (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K)
    {i : ℕ} {w : ℝ} (m : w ∈ lineS u K c i) (j : Bool) :
    let z : EndIndex := (i,w,j)
    let l := lineAt (codeAt i) w
    let t := axis u K c i w
    let b := imageAxis u K c i w
    let r := radial u K c z
    ‖t‖ = 1 ∧ (endPair u K c z).1 = l + r • t ∧
      u (endPair u K c z).1 = v l + (c*r) • b := by
  intro z l t b r
  let p := (endsAt u K c i w).1
  let q := (endsAt u K c i w).2
  obtain ⟨a,d⟩ := chartBounds m
  have h : pair w 0 ∈ stripBase u K c i := ⟨m,a,d⟩
  obtain ⟨o,g,_,_⟩ := rawInfo h
  have ml : l ∈ segment ℝ p q := mem_segment_iff_wbtw.mpr
    (dist_add_dist_eq_iff.mp (endsClean m.1.1.1).1.1.2.2.2.2.2)
  refine ⟨rayUnit o.2.2.1.symm,?_⟩
  cases j
  · change p = l + (-dist l p) • rayDir q p ∧
      u p = v l + (c * -dist l p) • rayDir (u q) (u p)
    obtain ⟨f,k⟩ := chordFormula hv hc eq o ml
    rw [eq o.1] at f
    change v l = u p + (c * dist l p) • rayDir (u q) (u p) at f
    change l = p + dist l p • rayDir q p at k
    rw [neg_smul,mul_neg,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg]
    exact ⟨(eq_sub_iff_add_eq.mpr k.symm),eq_sub_iff_add_eq.mpr f.symm⟩
  · change q = l + dist l q • rayDir q p ∧
      u q = v l + (c * dist l q) • rayDir (u q) (u p)
    obtain ⟨f,k⟩ := chordFormula hv hc eq g (segment_symm ℝ p q ▸ ml : l ∈ segment ℝ q p)
    rw [eq g.1] at f
    change v l = u q + (c * dist l q) • rayDir (u p) (u q) at f
    change l = q + dist l q • rayDir p q at k
    rw [rayFlip p q,smul_neg,← sub_eq_add_neg] at k
    rw [rayFlip (u p) (u q),smul_neg,← sub_eq_add_neg] at f
    exact ⟨(eq_sub_iff_add_eq.mp k).symm,(eq_sub_iff_add_eq.mp f).symm⟩

theorem tileAxes (hp : AffPer A u) (z : EndIndex) :
    let p := (tilePair u K c z).1
    let q := (tilePair u K c z).2
    let t := axis u K c z.1 z.2.1
    let b := imageAxis u K c z.1 z.2.1
    (rayDir p q = t ∧ rayDir (u p) (u q) = b) ∨
    (rayDir p q = -t ∧ rayDir (u p) (u q) = -b) := by
  intro p q t b
  let a := endPair u K c z
  let n := fun i => ⌊a.1 i⌋
  have h : p + shift n = a.1 := sub_add_cancel _ _
  have k : q + shift n = a.2 := by
    change p - (a.1-a.2) + shift n = a.2
    rw [sub_add_eq_add_sub,h];abel
  have r (x y x' y' : Plane) (e : x-y = x'-y') : rayDir x y = rayDir x' y' := by
    simp only [rayDir,dist_eq_norm,e]
  have f : p-q = a.1-a.2 := by rw [← h,← k];abel
  have g : u p-u q = u a.1-u a.2 := by rw [← h,← k,hp,hp];abel
  rw [r _ _ _ _ f,r _ _ _ _ g]
  by_cases m : z.2.2 = true
  · left; simp [a,endPair,m,t,b,axis,imageAxis]
  · right; simp only [a,endPair,m,t,b,axis,imageAxis]
    exact ⟨rayFlip _ _,rayFlip _ _⟩
#print axioms rayFlip
#print axioms endChart
#print axioms tileAxes

