(** Retained edges carry a generous head envelope at the current binder
    grade. The guard, insertion, and terminal observation are still the
    original ones. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticFiniteSetActions ArithmeticFiniteComprehension
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedScopedPaths ArithmeticFusedInsertionPaths
 ArithmeticFusedBinderAllowance ArithmeticFusedGradedLookup ArithmeticFusedPathClosure
 ArithmeticFusedFutureGuardedFrame ArithmeticBoundedDigits ArithmeticCallBounds ArithmeticDigitSubstitution.
Module ArithmeticFusedGradedPaths.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFormulaActions.ArithmeticFormulaActions.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module A:=ArithmeticFusedBinderAllowance.ArithmeticFusedBinderAllowance.
Module C:=ArithmeticFusedPathClosure.ArithmeticFusedPathClosure.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation box:=ArithmeticFusedInsertionPaths.box.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.

Definition possible P seed g n D t A0 d I k Y y B:=And
 (H.possible P n D t A0 d I k Y y B) (A.head seed g (Add n d) Y).
Definition rule P seed g U a n D t A0 d I k Y y B:=Imp (Le (Add a d) (W.reach P))
 (Imp (possible P seed g n D t A0 d I k Y y B)
  (Imp (member U (node a n D t A0)) (member U (node (Add a d) (Add n d) Y y B)))).
Definition closed P seed g U:=alls 11 (box P)
 (rule (W.up0 11 P) (up 11 seed) (up 11 g) (up 11 U) (Var 10) (Var 9) (Var 8)
   (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition closure P seed g:=closed (W.ren S P) (shift_term seed) (shift_term g) (Var 0).
Definition path P seed g x y:=C.path (limit P) (closure P seed g) x y.

Lemma possible_ren P seed g n D t A0 d I k Y y B f:rename_formula f (possible P seed g n D t A0 d I k Y y B)=
 possible (W.ren f P) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f t) (rn f A0)
   (rn f d) (rn f I) (rn f k) (rn f Y) (rn f y) (rn f B).
Proof. unfold possible;cbn [rename_formula];rewrite H.possible_ren,A.head_ren;reflexivity. Qed.
Lemma possible_sub P seed g n D t A0 d I k Y y B f:subst_formula f (possible P seed g n D t A0 d I k Y y B)=
 possible (W.sub f P) (sb f seed) (sb f g) (sb f n) (sb f D) (sb f t) (sb f A0)
   (sb f d) (sb f I) (sb f k) (sb f Y) (sb f y) (sb f B).
Proof. unfold possible;cbn [subst_formula];rewrite H.possible_sub,A.head_sub;reflexivity. Qed.
Lemma rule_ren P seed g U a n D t A0 d I k Y y B f:rename_formula f (rule P seed g U a n D t A0 d I k Y y B)=
 rule (W.ren f P) (rn f seed) (rn f g) (rn f U) (rn f a) (rn f n) (rn f D) (rn f t) (rn f A0)
   (rn f d) (rn f I) (rn f k) (rn f Y) (rn f y) (rn f B).
Proof. unfold rule;cbn [rename_formula];rewrite possible_ren,!ArithmeticFiniteSetActions.member_rename,!H.node_ren;reflexivity. Qed.
Lemma rule_sub P seed g U a n D t A0 d I k Y y B f:subst_formula f (rule P seed g U a n D t A0 d I k Y y B)=
 rule (W.sub f P) (sb f seed) (sb f g) (sb f U) (sb f a) (sb f n) (sb f D) (sb f t) (sb f A0)
   (sb f d) (sb f I) (sb f k) (sb f Y) (sb f y) (sb f B).
Proof. unfold rule;cbn [subst_formula];rewrite possible_sub,!ArithmeticFiniteSetActions.member_subst,!H.node_sub;reflexivity. Qed.
Lemma closed_ren P seed g U f:rename_formula f (closed P seed g U)=
 closed (W.ren f P) (rn f seed) (rn f g) (rn f U).
Proof. unfold closed;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,rule_ren,W.ren_up,H.box_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma closed_sub P seed g U f:subst_formula f (closed P seed g U)=
 closed (W.sub f P) (sb f seed) (sb f g) (sb f U).
Proof. unfold closed;rewrite ArithmeticUniversalBlocks.block_subst,rule_sub,W.sub_up,H.box_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma closure_ren P seed g f:rename_formula (lift_rename f) (closure P seed g)=
 closure (W.ren f P) (rn f seed) (rn f g).
Proof. unfold closure;rewrite closed_ren,!ArithmeticFormulaActions.rename_shift;
 rewrite (W.ren_up 1 P f : W.ren (lift_rename f) (W.ren S P)=W.ren S (W.ren f P));reflexivity. Qed.
Lemma closure_inst P seed g U:inst U (closure P seed g)=closed P seed g U.
Proof. unfold inst,closure;rewrite closed_sub,ArithmeticFusedFutureGuardedFrame.parameters_inst,!ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma closure_sub P seed g f:subst_formula (lift_subst f) (closure P seed g)=
 closure (W.sub f P) (sb f seed) (sb f g).
Proof. unfold closure;rewrite closed_sub,!ArithmeticDigitSubstitution.lift_shift;
 rewrite (W.sub_up 1 P f : W.sub (lift_subst f) (W.ren S P)=W.ren S (W.sub f P));reflexivity. Qed.
Lemma path_ren P seed g x y f:rename_formula f (path P seed g x y)=path (W.ren f P) (rn f seed) (rn f g) (rn f x) (rn f y).
Proof. unfold path;rewrite C.path_ren,H.limit_ren,closure_ren;reflexivity. Qed.
Lemma path_sub P seed g x y f:subst_formula f (path P seed g x y)=path (W.sub f P) (sb f seed) (sb f g) (sb f x) (sb f y).
Proof. unfold path;rewrite C.path_sub,H.limit_sub,closure_sub;reflexivity. Qed.
Lemma closed_bounded P seed g U:bounded (closed P seed g U).
Proof.
 unfold closed,rule,possible;apply alls_bounded,bounded_imp;[constructor|].
 apply bounded_imp;[apply bounded_and;[apply H.possible_bounded|constructor]|apply bounded_imp;apply ArithmeticBoundedDigits.digit_bounded].
Qed.
Lemma path_bounded P seed g x y:bounded (path P seed g x y).
Proof. apply C.path_bounded,closed_bounded. Qed.

Definition apply_rule G P seed g U a n D t A0 d I k Y y B
 (c:derives G (closed P seed g U)) (charge:derives G (Le (Add a d) (W.reach P)))
 (w:derives G (possible P seed g n D t A0 d I k Y y B))
 (m:derives G (member U (node a n D t A0))) : derives G (member U (node (Add a d) (Add n d) Y y B)).
Proof.
 pose (f:=H.args a n D t A0 d I k Y y B).
 pose proof (ArithmeticUniversalBlocks.assigned 11 G _ _ f
    (H.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ charge (and_left _ _ _ w)) c) as take.
 rewrite rule_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in take.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ take charge) w) m).
Defined.
Definition edge G P seed g a n D t A0 d I k Y y B
 (charge:derives G (Le (Add a d) (W.reach P))) (w:derives G (possible P seed g n D t A0 d I k Y y B)) :
 derives G (path P seed g (node a n D t A0) (node (Add a d) (Add n d) Y y B)).
Proof.
 pose proof (H.edge G P a n D t A0 d I k Y y B charge (and_left _ _ _ w)) as p.
 eapply C.edge;[exact (and_left _ _ _ p)|exact (and_left _ _ _ (and_right _ _ _ p))|].
 intros J f mv U hi c m. rewrite closure_ren,closure_inst in c.
 pose proof (mv _ w) as ww;rewrite possible_ren in ww.
 rewrite !H.node_ren in m |- *.
 eapply apply_rule;[exact c|exact (mv _ charge)|exact ww|exact m].
Defined.
Definition from_ordinary_closed G P seed g U (h:derives G (H.closed P U)) :
 derives G (closed P seed g U).
Proof.
 pose proof (push 11 (box P) G _ h) as hh;unfold raise in hh;rewrite H.closed_ren in hh.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply (H.apply_rule _ (W.up0 11 P) (up 11 U) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)
   (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
   [apply under,under,under;exact hh|apply under,under,here|eapply and_left;apply under,here|apply here].
Defined.
Lemma scoped_inst P U:inst U (C.scoped P)=H.closed P U.
Proof.
 change (inst U (H.closed (W.ren S P) (Var 0))=H.closed P U).
 unfold inst;rewrite H.closed_sub,ArithmeticFusedFutureGuardedFrame.parameters_inst;reflexivity.
Qed.
Definition forget G P seed g x y (p:derives G (path P seed g x y)) : derives G (H.path P x y).
Proof.
 rewrite <-C.scoped_path;eapply C.weaken;[exact p|].
 intros J f mv U fit h.
 unfold C.scoped in h;rewrite H.closed_ren in h.
 rewrite (W.ren_up 1 P f : W.ren (lift_rename f) (W.up0 1 P)=W.up0 1 (W.ren f P)) in h.
 change (derives J (inst U (C.scoped (W.ren f P)))) in h.
 rewrite scoped_inst in h;rewrite closure_ren,closure_inst.
 exact (from_ordinary_closed J (W.ren f P) (rn f seed) (rn f g) U h).
Defined.

Definition post P seed g x a n D t A0:=Imp (path P seed g x (node a n D t A0)) (W.all P n D t A0).
Definition validity P seed g x:=alls 5 (limit P) (post (W.up0 5 P) (up 5 seed) (up 5 g) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma post_sub P seed g x a n D t A0 f:subst_formula f (post P seed g x a n D t A0)=
 post (W.sub f P) (sb f seed) (sb f g) (sb f x) (sb f a) (sb f n) (sb f D) (sb f t) (sb f A0).
Proof. unfold post;cbn [subst_formula];rewrite path_sub,H.node_sub,W.all_sub;reflexivity. Qed.
Lemma post_ren P seed g x a n D t A0 f:rename_formula f (post P seed g x a n D t A0)=
 post (W.ren f P) (rn f seed) (rn f g) (rn f x) (rn f a) (rn f n) (rn f D) (rn f t) (rn f A0).
Proof. unfold post;cbn [rename_formula];rewrite path_ren,H.node_ren,W.all_ren;reflexivity. Qed.
Lemma validity_ren P seed g x f:rename_formula f (validity P seed g x)=
 validity (W.ren f P) (rn f seed) (rn f g) (rn f x).
Proof. unfold validity;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,post_ren,H.limit_ren,
 W.ren_up,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma validity_sub P seed g x f:subst_formula f (validity P seed g x)=
 validity (W.sub f P) (sb f seed) (sb f g) (sb f x).
Proof. unfold validity;rewrite ArithmeticUniversalBlocks.block_subst,post_sub,H.limit_sub,
 W.sub_up,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma validity_bounded P seed g x:bounded (validity P seed g x).
Proof. apply alls_bounded,bounded_imp;[apply path_bounded|apply W.all_bounded]. Qed.
Definition observe G P seed g x a n D t A0 (good:derives G (validity P seed g x))
 (h:derives G (path P seed g x (node a n D t A0))) : derives G (W.all P n D t A0).
Proof.
 pose (f:=fun i=>match i with 0=>A0|1=>t|2=>D|3=>n|_=>a end).
 assert (fits:forall i,i<5->derives G (Le (f i) (limit P))).
 { intros [|[|[|[|[|i]]]]] hi;try lia;unfold f.
   all: eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ h))];
   first [exact (ArithmeticCallBounds.field 0 [a;n;D;t;A0] G)|exact (ArithmeticCallBounds.field 1 [a;n;D;t;A0] G)
     |exact (ArithmeticCallBounds.field 2 [a;n;D;t;A0] G)|exact (ArithmeticCallBounds.field 3 [a;n;D;t;A0] G)
     |exact (ArithmeticCallBounds.field 4 [a;n;D;t;A0] G)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ f fits good) as sel.
 rewrite post_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in sel;exact (imp_elim _ _ _ sel h).
Defined.
Definition restrict G P seed g x (good:derives G (H.validity P x)) : derives G (validity P seed g x).
Proof.
 pose proof (push 5 (limit P) G _ good) as prior;unfold raise in prior;rewrite H.validity_ren in prior.
 apply introduce,imp_intro;eapply H.observe;[apply under;exact prior|apply forget with (seed:=up 5 seed) (g:=up 5 g);apply here].
Defined.
Definition transport G P seed g x y (good:derives G (validity P seed g x)) (prefix:derives G (path P seed g x y)) :
 derives G (validity P seed g y).
Proof.
 pose proof (push 5 (limit P) G _ good) as prior;unfold raise in prior;rewrite validity_ren in prior.
 pose proof (push 5 (limit P) G _ prefix) as pp;unfold raise in pp;rewrite path_ren in pp.
 apply introduce,imp_intro;eapply observe;[apply under;exact prior|eapply C.compose;[apply under;exact pp|apply here]].
Defined.
End ArithmeticFusedGradedPaths.
Print Assumptions ArithmeticFusedGradedPaths.edge.
Print Assumptions ArithmeticFusedGradedPaths.forget.
Print Assumptions ArithmeticFusedGradedPaths.observe.
Print Assumptions ArithmeticFusedGradedPaths.restrict.
