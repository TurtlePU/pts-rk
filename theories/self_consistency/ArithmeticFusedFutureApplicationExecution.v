(** Collect all five application IHs in one bounded package. The four-step
    collection is a finite metalevel induction over the literal premises;
    it assumes no application closure or generated-body typing provider. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticArgumentPruning
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderInputs
 ArithmeticFusedFutureApplicationInputs ArithmeticFusedFutureApplicationChildren ArithmeticFusedFutureApplicationBundle
 ArithmeticFusedFutureBinderExecution ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureTypedBinder
 ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureGuardedOutputs ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedEnvironmentWidth.
Module ArithmeticFusedFutureApplicationExecution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs.
Local Abbreviation pmap:=ArithmeticFusedFutureBinderInputs.pmap.
Local Abbreviation kinds:=ArithmeticFusedFutureApplicationBundle.kind.
Local Abbreviation number:=ArithmeticFusedFutureApplicationBundle.number.
Local Abbreviation price s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation rn:=rename_term.
Local Abbreviation point:=ArithmeticFusedFutureGuardedResult.point.
Definition world s v (p:nat->term) Y H0 i:=match i with Range=>ArithmeticFusedFutureApplicationBundle.child (local s v) (p 0) Y H0|_=>local s v end.
Definition point_at s v p Y H0 i u V:=point (world s v p Y H0 i) (worlds s v) (subject p i) (annotation p i) u V.
Definition value s v p H0 u V i:=ArithmeticFusedFutureApplicationBundle.output (local s v) (worlds s v) p H0 u V i.
Definition result s v p:=ArithmeticFusedFutureApplicationBundle.result (local s v) (worlds s v) p (price s) (ArithmeticFusedFutureTypedBinder.next_storage s v).
Lemma world_ren s v p Y H0 i f:ArithmeticFusedFutureWorldEnvironment.ren f (world s v p Y H0 i)=
 world (move_setup f s) (move_frame f v) (pmap f p) (rn f Y) (rn f H0) i.
Proof. destruct i;cbn [world];first [apply local_ren|rewrite ArithmeticFusedFutureApplicationBundle.child_ren,local_ren;reflexivity]. Qed.
Lemma value_ren s v p H0 u V i f:rename_formula f (value s v p H0 u V i)=
 value (move_setup f s) (move_frame f v) (pmap f p) (rn f H0) (pmap f u) (pmap f V) i.
Proof. unfold value;rewrite ArithmeticFusedFutureApplicationBundle.output_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren;reflexivity. Qed.
Lemma result_ren s v p f:rename_formula f (result s v p)=result (move_setup f s) (move_frame f v) (pmap f p).
Proof. unfold result;rewrite ArithmeticFusedFutureApplicationBundle.result_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,
 ArithmeticFusedEnvironmentWidth.limit_ren,ArithmeticFusedFutureTypedBinder.next_storage_ren;reflexivity. Qed.
Record selected G s v w Z p H0 q (u V:nat->term) n:=Selected {
 inputs:context G s v w Z p;
 fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q));
 joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v (p 0) (u 0) q);
 shifted:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 0) (u 0) q H0);
 tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s));
 shift_bound:derives G (Le H0 (ArithmeticFusedFutureTypedBinder.next_storage s v));
 bounds:forall i,i<n->derives G (And (Le (u i) (price s)) (Le (V i) (price s)));
 outputs:forall i,i<n->derives G (value s v p H0 u V (kinds i)) }.
Arguments inputs {G s v w Z p H0 q u V n} _.
Arguments fresh {G s v w Z p H0 q u V n} _.
Arguments joint {G s v w Z p H0 q u V n} _.
Arguments shifted {G s v w Z p H0 q u V n} _.
Arguments tables {G s v w Z p H0 q u V n} _ _ _.
Arguments shift_bound {G s v w Z p H0 q u V n} _.
Arguments bounds {G s v w Z p H0 q u V n} _ _ _.
Arguments outputs {G s v w Z p H0 q u V n} _ _ _.
Definition transport G J f s v w Z p H0 q u V n (move:forall X,derives G X->derives J (rename_formula f X))
 (M:selected G s v w Z p H0 q u V n):
 selected J (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (pmap f p) (rn f H0) (pmap f q) (pmap f u) (pmap f V) n.
Proof.
 constructor.
 - exact (ArithmeticFusedFutureApplicationInputs.transport G J f s v w Z p move (inputs M)).
 - pose proof (move _ (fresh M)) as h;rewrite conditions_rename,ArithmeticFusedFutureTypedBinder.worker_ren in h;exact h.
 - pose proof (move _ (joint M)) as h;rewrite ArithmeticFusedFutureTypedBinder.joint_ren in h;exact h.
 - pose proof (move _ (shifted M)) as h;rewrite (ArithmeticFusedFutureTypedBinder.shifted_ren_for true) in h;exact h.
 - intros i hi;pose proof (move _ (tables M i hi)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureFamilyContext.reserve_ren in h;exact h.
 - pose proof (move _ (shift_bound M)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureTypedBinder.next_storage_ren in h;exact h.
 - intros i hi;pose proof (move _ (bounds M i hi)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
 - intros i hi;pose proof (move _ (outputs M i hi)) as h;rewrite value_ren in h;exact h.
Defined.
Definition computed G s v w Z p H0 q u V n (M:selected G s v w Z p H0 q u V n) i:
 derives G (ArithmeticFusedFutureGuardedResult.result (world s v p (u 0) H0 i) (worlds s v) (price s) (subject p i) (annotation p i)).
Proof.
 destruct i;first [exact (ArithmeticFusedFutureApplicationChildren.local_result G s v w Z p (inputs M) Domain ltac:(discriminate))|
 exact (ArithmeticFusedFutureApplicationChildren.range_result G s v w Z p (inputs M) (u 0) H0 q (fresh M) (joint M) (shifted M) (tables M))|
 exact (ArithmeticFusedFutureApplicationChildren.local_result G s v w Z p (inputs M) Function ltac:(discriminate))|
 exact (ArithmeticFusedFutureApplicationChildren.local_result G s v w Z p (inputs M) Argument ltac:(discriminate))|
 exact (ArithmeticFusedFutureApplicationChildren.local_result G s v w Z p (inputs M) Classifier ltac:(discriminate))].
Defined.
Definition put (u:nat->term) n x i:=if Nat.eq_dec i n then x else u i.
Lemma put_same u n x:put u n x n=x.
Proof. unfold put;destruct (Nat.eq_dec n n);congruence. Qed.
Lemma put_other u n x i:i<>n->put u n x i=u i.
Proof. intro h;unfold put;destruct (Nat.eq_dec i n);congruence. Qed.
Definition extend G s v w Z p H0 q u V n x y (lo:1<=n) (hi:n<5)
 (M:selected G s v w Z p H0 q u V n)
 (bx:derives G (Le x (price s))) (by0:derives G (Le y (price s)))
 (raw:derives G (point_at s v p (u 0) H0 (kinds n) x y)):
 selected G s v w Z p H0 q (put u n x) (put V n y) (S n).
Proof.
 constructor.
 - exact (inputs M).
 - exact (fresh M).
 - rewrite put_other by lia;exact (joint M).
 - rewrite put_other by lia;exact (shifted M).
 - exact (tables M).
 - exact (shift_bound M).
 - intros i ib;destruct (Nat.eq_dec i n) as [->|ne].
   + rewrite !put_same;apply and_intro;assumption.
   + rewrite !put_other by exact ne;exact (bounds M i ltac:(lia)).
 - intros i ib;unfold value,ArithmeticFusedFutureApplicationBundle.output.
   rewrite (ArithmeticFusedFutureApplicationBundle.number_kind i ltac:(lia)),(put_other u n x 0 ltac:(lia)).
   destruct (Nat.eq_dec i n) as [->|ne].
   + rewrite !put_same;exact raw.
   + rewrite !put_other by exact ne.
     pose proof (outputs M i ltac:(lia)) as old;unfold value,ArithmeticFusedFutureApplicationBundle.output in old.
     rewrite (ArithmeticFusedFutureApplicationBundle.number_kind i ltac:(lia)) in old;exact old.
Defined.
Definition finish G s v w Z p H0 q u V (M:selected G s v w Z p H0 q u V 5):derives G (result s v p).
Proof.
 eapply (ArithmeticFusedFutureApplicationBundle.introduce G (local s v) (worlds s v) p (price s)
  (ArithmeticFusedFutureTypedBinder.next_storage s v) H0 u V (shift_bound M) (bounds M)).
 apply and_intro;[exact (ArithmeticFusedFutureApplicationChildren.high_shift G s v w Z p (inputs M) (u 0) H0 q (fresh M) (shifted M))|].
 apply and_intro;[exact (outputs M 0 ltac:(lia))|apply and_intro;[exact (outputs M 1 ltac:(lia))|]].
 apply and_intro;[exact (outputs M 2 ltac:(lia))|apply and_intro;[exact (outputs M 3 ltac:(lia))|exact (outputs M 4 ltac:(lia))]].
Defined.
Definition collect fuel:forall G s v w Z p H0 q u V n,1<=n->n+fuel=5->
 selected G s v w Z p H0 q u V n->derives G (result s v p).
Proof.
 induction fuel as [|fuel ih];intros G s v w Z p H0 q u V n lo count M.
 - assert (n=5) by lia;subst n;exact (finish G s v w Z p H0 q u V M).
 - eapply ArithmeticFusedFutureGuardedOutputs.open_result;[exact (computed G s v w Z p H0 q u V n M (kinds n))|].
   intros J f move x y bx by0 raw.
   rewrite result_ren.
   rewrite world_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,subject_ren,annotation_ren in raw.
   rewrite ArithmeticFusedEnvironmentWidth.limit_ren in bx,by0.
   eapply (ih J _ _ _ _ _ _ _ _ _ (S n) ltac:(lia) ltac:(lia)).
   exact (extend J _ _ _ _ _ _ _ _ _ n x y lo ltac:(lia)
    (transport G J f s v w Z p H0 q u V n move M) bx by0 raw).
Defined.
Definition after_domain G s v w Z p (M:context G s v w Z p) Y V
 (by0:derives G (Le Y (price s))) (bv:derives G (Le V (price s)))
 (dom:derives G (ArithmeticFusedFutureBinderExecution.point s v (p 0) (unary TSort (p 5)) Y V)):
 derives G (result s v p).
Proof.
 eapply (ArithmeticFusedFutureTypedBinder.open_step_for true);[exact (ArithmeticFusedFutureApplicationChildren.allocate G s v w Z p M Y V dom)|].
 intros J f move q H0 tq bh fresh0 joint0 shift0.
 rewrite result_ren.
 eapply (collect 4 J _ _ _ _ _ H0 q (fun _=>rn f Y) (fun _=>rn f V) 1 ltac:(lia) eq_refl);constructor.
 - exact (ArithmeticFusedFutureApplicationInputs.transport G J f s v w Z p move M).
 - exact fresh0.
 - exact joint0.
 - exact shift0.
 - intros i hi;pose proof (tq i hi) as h;rewrite ArithmeticFusedFutureFamilyContext.reserve_ren in h;exact h.
 - rewrite ArithmeticFusedFutureTypedBinder.next_storage_ren in bh;exact bh.
 - intros i hi;apply and_intro;[pose proof (move _ by0) as h|pose proof (move _ bv) as h];
   cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
 - intros [|i] hi;[|lia].
   pose proof (move _ dom) as h;rewrite ArithmeticFusedFutureBinderExecution.point_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
Defined.
Definition execute G s v w Z p (M:context G s v w Z p):derives G (result s v p).
Proof.
 eapply ArithmeticFusedFutureGuardedOutputs.open_result;
 [exact (ArithmeticFusedFutureApplicationChildren.local_result G s v w Z p M Domain ltac:(discriminate))|].
 intros J f move Y V by0 bv raw.
 rewrite result_ren.
 rewrite local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,subject_ren,annotation_ren in raw.
 rewrite ArithmeticFusedEnvironmentWidth.limit_ren in by0,bv.
 exact (after_domain J _ _ _ _ _ (ArithmeticFusedFutureApplicationInputs.transport G J f s v w Z p move M) Y V by0 bv raw).
Defined.
End ArithmeticFusedFutureApplicationExecution.
Print Assumptions ArithmeticFusedFutureApplicationExecution.computed.
Print Assumptions ArithmeticFusedFutureApplicationExecution.execute.
