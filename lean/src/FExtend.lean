import FChart
import Mathlib.Analysis.InnerProductSpace.Convex
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {K : Set Plane} {c : ℝ}
theorem alongOrder {p q y : Plane} (n : p ≠ q) (e : rayDir p y = rayDir p q)
    (l : dist p q ≤ dist p y) (N : Plane →ₗ[ℝ] ℝ) (h : N q ≤ N p) : N y ≤ N q := by
  have a : q-y = (dist p y - dist p q) • rayDir p q := by
    rw [sub_smul,rayScale,← e,rayScale];abel
  have g := congrArg N a
  rw [map_sub,map_smul,rayDir,map_smul,map_sub,smul_eq_mul,smul_eq_mul] at g
  exact sub_nonneg.mp (g.symm ▸ mul_nonneg (sub_nonneg.mpr l)
    (mul_nonneg (inv_nonneg.mpr (dist_pos.mpr n).le) (sub_nonneg.mpr h)) :
      0 ≤ N q-N y)

theorem hitOuter {a : CrossCode} {w : ℝ} {p q : Plane}
    (m : (w,p,q) ∈ winner (rawHit u K c a)) :
    outerPair u K c p q ∧ outerPair u K c q p := by
  obtain ⟨mp,mq,s,b,d,t⟩ := m.1
  change (a.2.1 : ℝ) + margin a ≤ p a.1 at b
  change q a.1 ≤ (a.2.1 : ℝ) - margin a at d
  change dist p (lineAt a w) + dist (lineAt a w) q = dist p q at t
  have g : 0 < margin a := by unfold margin;positivity
  have l : q a.1 < p a.1 := by linarith
  have n : p ≠ q := by intro r;rw [r] at l;exact l.false
  refine ⟨⟨mp,mq,n,s,?_⟩,⟨mq,mp,n.symm,?_,?_⟩⟩
  · intro y my sy e
    by_contra! h
    have f := rayBeyond n e h.le
    have r : y a.1 ≤ q a.1 := alongOrder n e h.le (lineN a) l.le
    have i : (w,p,y) ∈ rawHit u K c a :=
      ⟨mp,my,sy,b,r.trans d,by
        change dist p (lineAt a w) + dist (lineAt a w) y = dist p y
        linarith [dist_triangle p (lineAt a w) y,dist_triangle (lineAt a w) q y]⟩
    have j : q = y := congrArg (fun z : Hit => z.2.2) (winnerTop m i rfl h.le)
    exact h.ne (by rw [j])
  · change slack u c p q = 0 at s
    simpa only [slack,dist_comm] using s
  · intro y my sy e
    by_contra! h
    have f := rayBeyond n.symm e h.le
    have r : p a.1 ≤ y a.1 := by
      have r' := alongOrder n.symm e h.le (-(lineN a)) (neg_le_neg l.le)
      exact neg_le_neg_iff.mp r'
    rw [dist_comm q p,dist_comm q y] at h f
    rw [dist_comm p y] at f
    have i : (w,y,q) ∈ rawHit u K c a :=
      ⟨my,mq,show slack u c y q = 0 by simpa only [slack,dist_comm] using sy,b.trans r,d,by
        change dist y (lineAt a w) + dist (lineAt a w) q = dist y q
        linarith [dist_triangle y (lineAt a w) q,dist_triangle y p (lineAt a w)]⟩
    have j : p = y := congrArg (fun z : Hit => z.2.1) (winnerTop m i rfl h.le)
    exact h.ne (by rw [j])

theorem hitLine {a : CrossCode} {w : ℝ} {p q : Plane}
    (m : (w,p,q) ∈ rawHit u K c a) :
    lineN a (lineAt a w) = a.2.1 ∧ lineN a (p-q) ≠ 0 ∧
    ∃ r : ℝ, lineAt a w = p + r • (p-q) := by
  obtain ⟨_,_,_,b,d,t⟩ := m
  have g : 0 < margin a := by unfold margin;positivity
  refine ⟨(lineProps a).2.2 w,?_,?_⟩
  · change p a.1 - q a.1 ≠ 0
    change (a.2.1 : ℝ) + margin a ≤ p a.1 at b
    change q a.1 ≤ (a.2.1 : ℝ) - margin a at d
    linarith
  · have i : lineAt a w ∈ segment ℝ p q := mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp t)
    obtain ⟨r,s,_,_,l,h⟩ := i
    refine ⟨-s,?_⟩
    rw [← h,show r = 1-s by linarith,sub_smul,one_smul,neg_smul,smul_sub]
    abel
#print axioms alongOrder
#print axioms hitOuter
#print axioms hitLine

