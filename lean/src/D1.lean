import B
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Morrey

theorem weightedInner {ι : Type} [Fintype ι] (w : ι → ℝ) (u v : ι → Plane)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hz : ∑ i, w i • u i = 0)
    {b : ℝ} (h : ∀ i j, ⟪v i,v j⟫ + b ≤ ⟪u i,u j⟫) : b ≤ 0 := by
  let z := ∑ i, w i • v i
  have a (i : ι) : ⟪v i,z⟫ + b ≤ 0 := by
    have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (h i j) (hw j))
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul] at t
    have e : ⟪u i,∑ j, w j • u j⟫ = 0 := by rw [hz,inner_zero_right]
    simp only [inner_sum,real_inner_smul_right] at e
    unfold z
    simp only [inner_sum,real_inner_smul_right]
    exact t.trans_eq e
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (a i) (hw i))
  simp only [mul_add,mul_zero,Finset.sum_const_zero,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul] at t
  have e : ⟪∑ i, w i • v i,z⟫ = ‖z‖^2 := real_inner_self_eq_norm_sq z
  simp only [sum_inner,real_inner_smul_left] at e
  nlinarith

theorem activeBound {ι : Type} (X Y : ι → Plane) (x y : Plane) (b : ℝ)
    (hl : ∀ i j, dist (Y i) (Y j) ≤ dist (X i) (X j))
    (hy : (0 : Plane) ∈ convexHull ℝ ((fun i => Y i-y) ''
      {i | dist y (Y i)^2 - dist x (X i)^2 = b})) : b ≤ 0 := by
  obtain ⟨κ,inst,w,u,hw,hs,hu,hz⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose k hk he using hu
  refine weightedInner w u (fun i => X (k i)-x) hw hs hz (b := b) ?_
  intro i j
  rw [← he i,← he j]
  have a (l : κ) : ‖Y (k l)-y‖^2 - ‖X (k l)-x‖^2 = b := by
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm,dist_comm (X _)]
    exact hk l
  have t : ‖(Y (k i)-y)-(Y (k j)-y)‖^2 ≤ ‖(X (k i)-x)-(X (k j)-x)‖^2 := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hl _ _) 2
  rw [norm_sub_sq_real,norm_sub_sq_real (X (k i)-x) (X (k j)-x)] at t
  linarith [a i,a j]
theorem finitePoint {ι : Type} [Fintype ι] (X Y : ι → Plane) (x : Plane)
    (hl : ∀ i j, dist (Y i) (Y j) ≤ dist (X i) (X j)) :
    ∃ y : Plane, ∀ i, dist y (Y i) ≤ dist x (X i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0,fun i => isEmptyElim i⟩
  | inr h =>
    let i₀ := Classical.choice h
    let f := fun i (y : Plane) => dist y (Y i)^2 - dist x (X i)^2
    let m := fun y => Finset.univ.sup' Finset.univ_nonempty (fun i => f i y)
    have cm : Continuous m := Continuous.finset_sup'_apply (f := f) _ (fun i _ => by unfold f;fun_prop)
    have le (i y) : f i y ≤ m y := Finset.le_sup' (fun i => f i y) (Finset.mem_univ i)
    have bd : Bornology.IsBounded {y | m y ≤ m 0} := by
      apply (Metric.isBounded_closedBall (x := Y i₀) (r := |m 0| + dist x (X i₀)^2 + 1)).subset
      intro y hy
      have t := (le i₀ y).trans (show m y ≤ m 0 from hy)
      unfold f at t
      rw [Metric.mem_closedBall]
      nlinarith [le_abs_self (m 0),sq_nonneg (dist y (Y i₀)-1)]
    obtain ⟨y,hy⟩ := cm.exists_forall_le_of_isBounded 0 bd
    let s := (fun i => Y i-y) '' {i | f i y = m y}
    have hs : s.Nonempty := by
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => f i y)
      exact ⟨_,i,hi.symm,rfl⟩
    have hz : (0 : Plane) ∈ convexHull ℝ s := by
      by_contra hn
      have c := convex_convexHull ℝ s
      have ne := hs.mono (subset_convexHull ℝ s)
      obtain ⟨z,hz,hm⟩ := exists_norm_eq_iInf_of_complete_convex ne
        (((Set.toFinite {i | f i y = m y}).image (fun i => Y i-y)).isCompact_convexHull ℝ).isClosed.isComplete c 0
      have zp : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => hn (e ▸ hz))
      have decrease (i : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, f i (y+t • z) < m y := by
        rcases (le i y).eq_or_lt with hi|hi
        · have mem : Y i-y ∈ convexHull ℝ s := subset_convexHull ℝ s ⟨i,hi,rfl⟩
          have dot := (norm_eq_iInf_iff_real_inner_le_zero c hz).mp hm _ mem
          rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at dot
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
          have tp : 0 < t := ht
          have tl : t < 1 := ht'
          rw [← hi]
          unfold f
          rw [dist_comm y,dist_comm (y+_),dist_eq_norm,dist_eq_norm,← sub_sub, norm_sub_sq_real,
            real_inner_smul_right,real_inner_comm z (Y i-y),dist_eq_norm (Y i) y,norm_smul,Real.norm_of_nonneg tp.le,mul_pow]
          nlinarith [mul_pos (show 0 < 2*t-t^2 by nlinarith) (sq_pos_of_pos zp),
            mul_le_mul_of_nonneg_left (show ‖z‖^2 ≤ ⟪z,Y i-y⟫ by linarith) tp.le]
        · have hc : Continuous (fun t : ℝ => f i (y+t • z)) := by unfold f;fun_prop
          exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hi))
      obtain ⟨t,ht⟩ := (Filter.eventually_all.mpr decrease).exists
      exact (not_lt.mpr (hy (y+t • z))) ((Finset.sup'_lt_iff _).mpr (fun i _ => ht i))
    have hm := activeBound X Y x y (m y) hl hz
    refine ⟨y,fun i => ?_⟩
    have h := (le i y).trans hm
    unfold f at h
    nlinarith [show 0 ≤ dist x (X i) from dist_nonneg]

#print axioms weightedInner
#print axioms activeBound
#print axioms finitePoint

