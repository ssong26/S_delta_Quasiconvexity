import GLevel
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
variable {u : Plane → Plane} {A : Mat}

/-- levels away from three countable families of points are good -/
theorem goodOff (hs : ContDiff ℝ ∞ u) (hp : AffPer A u) {c : ℝ} (hc : 1 < c)
    (h0 : ∀ p, X (jacobian u p) = c → |Y (jacobian u p)| < X (jacobian u p))
    (h1 : ∀ p, X (jacobian u p) = c → fderiv ℝ F[u] p ≠ 0)
    (h2 : ∀ p, X (jacobian u p) = c → ¬critTau u p) : goodLevel u c := by
  have s1 : ContDiff ℝ 1 u := hs.of_le (by simp)
  have J := jacSmooth s1
  have cX : Continuous F[u] := Xc.comp J
  have cY : Continuous (fun p => |Y (jacobian u p)|) := (Yc.comp J).abs
  have red (p : Plane) : ∃ q ∈ cell, ∃ n : Z, p = q+shift n := by
    refine ⟨inTile p,fun i => ⟨((tileUnique p).1 i).1,((tileUnique p).1 i).2.le⟩,_,(sub_add_cancel _ _).symm⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨r,hr,q⟩ := bandUniform cX (c := c) (Q := fun U r => ∀ p ∈ U, r ≤ X (jacobian u p)-Y (jacobian u p) ∧ r ≤ X (jacobian u p)+Y (jacobian u p))
      (fun U V s r a b q p m => ⟨b.trans (q p (a m)).1,b.trans (q p (a m)).2⟩)
      (fun U V r a b p m => m.elim (a p) (b p)) (fun r p m => m.elim) (by
        intro p _ e
        have g := abs_lt.mp (h0 p e)
        let m := min (X (jacobian u p)-Y (jacobian u p)) (X (jacobian u p)+Y (jacobian u p))
        have hm : 0 < m := lt_min (by linarith) (by linarith)
        have y := Yc.comp J
        have ev1 : ∀ᶠ x in 𝓝 p, m/2 < X (jacobian u x)-Y (jacobian u x) :=
          (cX.sub y).continuousAt.eventually (lt_mem_nhds ((half_lt_self hm).trans_le (min_le_left _ _)))
        have ev2 : ∀ᶠ x in 𝓝 p, m/2 < X (jacobian u x)+Y (jacobian u x) :=
          (cX.add y).continuousAt.eventually (lt_mem_nhds ((half_lt_self hm).trans_le (min_le_right _ _)))
        exact ⟨_,ev1.and ev2,m/2,by positivity,fun x k => ⟨k.1.1.le,k.1.2.le⟩⟩)
    refine ⟨r,hr,r,hr,fun p m => ?_⟩
    obtain ⟨x,mx,n,rfl⟩ := red p
    rw [jacPeriodic s1 hp] at m ⊢
    have := q x ⟨mx,m⟩
    have : |Y (jacobian u x)| ≤ X (jacobian u x)-r := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  · obtain ⟨r,hr,q⟩ := bandUniform cX (c := c) (Q := fun U r => ∀ p ∈ U, r ≤ ‖fderiv ℝ F[u] p‖)
      (fun U V s r a b q p m => b.trans (q p (a m)))
      (fun U V r a b p m => m.elim (a p) (b p)) (fun r p m => m.elim) (by
        intro p _ e
        have g := norm_pos_iff.mpr (h1 p e)
        have co := (ContDiffAt.continuousAt_fderiv (levelSmoothTwo hs (h0 p e)) (by simp)).norm
        exact ⟨_,co.eventually (lt_mem_nhds (half_lt_self g)),_,half_pos g,fun x k => k.1.le⟩)
    refine ⟨r,hr,r,hr,fun p m => ?_⟩
    obtain ⟨x,mx,n,rfl⟩ := red p
    rw [jacPeriodic s1 hp] at m
    rw [levelPer s1 hp]
    exact q x ⟨mx,m⟩
  · obtain ⟨r,hr,C,hC,q⟩ := bandUniform cX (c := c) (Q := fun U r => ∃ C > (0:ℝ), ∀ a L : ℝ, 0 < L →
        μH[1] (U ∩ lowSet u a L) ≤ ENNReal.ofReal (C*L))
      (fun U V s r a b ⟨C,hC,q⟩ => ⟨C,hC,fun x L hL => (measure_mono (inter_subset_inter_left _ a)).trans (q x L hL)⟩)
      (fun U V r ⟨C,hC,q⟩ ⟨C',hC',q'⟩ => ⟨C+C',by positivity,fun x L hL => by
        rw [union_inter_distrib_right,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (measure_union_le _ _).trans (add_le_add (q x L hL) (q' x L hL))⟩)
      (fun r => ⟨1,one_pos,fun a L hL => by rw [empty_inter,measure_empty];exact bot_le⟩) (by
        intro p _ e
        obtain ⟨U,hU,C,hC,q⟩ := lowLocal hs (h0 p e) (h1 p e) (h2 p e)
        exact ⟨U,hU,1,one_pos,C,hC,fun a L hL => (measure_mono (inter_subset_inter_left _ inter_subset_left)).trans (q a L hL)⟩)
    refine ⟨C,hC,1,by simp,r,hr,fun a ha L hL => ?_⟩
    rw [Real.rpow_one]
    refine (measure_mono ?_).trans (q a L hL)
    rintro x ⟨mx,e,w⟩
    exact ⟨⟨fun i => ⟨(mx i).1,(mx i).2.le⟩,by rw [mem_ofPred_eq,e];exact ha⟩,e,w⟩
#print axioms goodOff
