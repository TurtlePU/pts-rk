(** Name the four same-context subject/classifier pairs in a common window.
    Every result is selected by the actual strict original typing row. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow ArithmeticFusedFutureApplicationInputs ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationWindow ArithmeticFusedOuterApplicationChildren
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedOuterBinderInputs ArithmeticFusedEnvironmentWidth ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterApplicationSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Local Abbreviation rn:=rename_term. Local Abbreviation map0:=ArithmeticFusedOuterApplicationChildren.map.
Local Abbreviation move0:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation stride:=ArithmeticFusedPrepaidBudgetScale.stride.
Local Abbreviation tm:=ArithmeticFusedOuterApplicationChildren.tm. Local Abbreviation ty:=ArithmeticFusedOuterApplicationChildren.ty.
Record request:=Request {observer:parameters; physical:setup; caller:frame; width0:term; cash:term; box:term; debit:term; row:term;
 previous:term; last:term; grade:term; assignment:nat->term; horizon:term; insertion0:term}.
Definition move f X:=Request (rename_parameters f (observer X)) (move_setup f (physical X)) (move_frame f (caller X))
 (rn f (width0 X)) (rn f (cash X)) (rn f (box X)) (rn f (debit X)) (rn f (row X)) (rn f (previous X))
 (rn f (last X)) (rn f (grade X)) (map0 f (assignment X)) (rn f (horizon X)) (rn f (insertion0 X)).
Definition current X:=ArithmeticFusedFutureWindow.narrow (caller X) (horizon X) (insertion0 X).
Definition bound0 X:=ArithmeticFusedEnvironmentWidth.limit (bound (physical X)).
Definition actual G X:=ArithmeticFusedOuterApplicationFamily.scene G (observer X) (physical X) (caller X) (width0 X) (cash X)
 (box X) (debit X) (row X) (previous X) (last X) (grade X) (assignment X).
Record ready G X:=Ready {scene:actual G X;
 span:derives G (Le (horizon X) (Add (stride (observer X)) (remaining (caller X))));
 frame0:ArithmeticFusedFutureFamilyContext.ready G (physical X) (current X) (width0 X) (box X)}.
Arguments scene {G X} _. Arguments span {G X} _. Arguments frame0 {G X} _.
Definition carry G J f X (mv:move0 G J f) (a:ready G X):ready J (move f X).
Proof.
 constructor;[exact (ArithmeticFusedOuterApplicationFamily.carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv (scene a))|
 exact (mv _ (span a))|exact (ArithmeticFusedFutureFamilyContext.transport _ _ _ _ _ _ _ mv (frame0 a))].
Defined.
Definition kind i:=match i with 0=>Domain|1=>Function|2=>Argument|_=>Classifier end.
Definition point X i u V:=ArithmeticFusedOuterBinderInputs.point (observer X) (physical X) (current X) (Succ (grade X))
 (tm (assignment X) (kind i)) (ty (assignment X) (kind i)) u V.
Definition item X i u V:=And (Le u (bound0 X)) (And (Le V (bound0 X)) (point X i u V)).
Lemma bound_ren X f:rn f (bound0 X)=bound0 (move f X).
Proof. unfold bound0;rewrite ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Lemma child_type_ren p i f:rn f (ty p i)=ty (map0 f p) i.
Proof. destruct i;cbn [ty];try reflexivity;first [apply ArithmeticArgumentPruning.unary_rename|apply ArithmeticBinaryConstructors.binary_rename]. Qed.
Lemma point_ren X i u V f:rename_formula f (point X i u V)=point (move f X) i (rn f u) (rn f V).
Proof. unfold point;rewrite ArithmeticFusedOuterBinderInputs.point_ren,child_type_ren;reflexivity. Qed.
Lemma item_ren X i u V f:rename_formula f (item X i u V)=item (move f X) i (rn f u) (rn f V).
Proof. unfold item;cbn [rename_formula];rewrite !bound_ren,point_ren;reflexivity. Qed.
Record partial G X n (u V:nat->term):=Partial {prepared:ready G X;
 values:forall i,i<n->derives G (item X i (u i) (V i))}.
Arguments prepared {G X n u V} _. Arguments values {G X n u V} _ _ _.
Definition save G J f X n u V (mv:move0 G J f) (h:partial G X n u V):partial J (move f X) n (map0 f u) (map0 f V).
Proof. constructor;[exact (carry _ _ _ _ mv (prepared h))|intros i hi;pose proof (mv _ (values h i hi)) as value;rewrite item_ren in value;exact value]. Defined.
Definition put (u:nat->term) (n:nat) (t:term) i:=if Nat.eq_dec i n then t else u i.
Definition add G X n u V x y (h:partial G X n u V) (selected:derives G (item X n x y)):
 partial G X (S n) (put u n x) (put V n y).
Proof.
 constructor;[exact (prepared h)|];intros i hi;unfold put;destruct (Nat.eq_dec i n) as [->|ne].
 - exact selected.
 - apply (values h);lia.
Defined.
Definition collect (goal:request->formula) (ren:forall X f,rename_formula f (goal X)=goal (move f X))
 (complete:forall G X u V,partial G X 4 u V->derives G (goal X)):
 forall fuel G X n u V,n+fuel=4->partial G X n u V->derives G (goal X).
Proof.
 induction fuel as [|fuel step];intros G X n u V count h.
 - replace n with 4 in h by lia;exact (complete _ _ _ _ h).
 - pose (r:=prepared h).
   assert (same:kind n<>Range) by (destruct n as [|[|[|n]]];discriminate).
   pose (child0:=ArithmeticFusedOuterApplicationWindow.local _ _ _ _ _ _ _ _ _ _ _ _ _ (scene r) (horizon X) (insertion0 X) (kind n) same (span r) (frame0 r)).
   eapply ArithmeticFusedOuterBinderInputs.open_result;[exact child0|].
   intros J f mv x y bx by0 pt. rewrite ren.
   eapply (step J (move f X) (S n));[lia|].
   eapply add;[exact (save _ _ _ _ _ _ _ mv h)|].
   apply and_intro;[exact bx|apply and_intro;[exact by0|]].
   unfold point;rewrite child_type_ren in pt;exact pt.
Defined.
Definition select (goal:request->formula) (ren:forall X f,rename_formula f (goal X)=goal (move f X))
 (complete:forall G X u V,partial G X 4 u V->derives G (goal X)) G X (r:ready G X):derives G (goal X).
Proof.
 eapply (collect goal ren complete 4 G X 0 (fun _=>Zero) (fun _=>Zero));[reflexivity|].
 constructor;[exact r|intros i hi;lia].
Defined.
End ArithmeticFusedOuterApplicationSelection.
Print Assumptions ArithmeticFusedOuterApplicationSelection.select.
