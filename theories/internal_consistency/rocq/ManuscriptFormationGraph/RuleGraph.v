(** Replay any of the sixteen original rules from its instantiated guards
    and actual measured children. The finite template fixes the registers;
    the witness can be used again at the next smaller height allowance. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredGraft GraftBudget.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticCheckerRules ArithmeticGroundClauseConstruction
 ArithmeticBoundedClauseSyntax ArithmeticCallTowerHeights ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Inductive instruction:=empty|extend|sort|variable|product|abstraction|application|conversion|
 reflexivity_rule|symmetry|transitivity_rule|beta|product_eq|lambda_eq|application_eq|conversion_eq.
Definition rank k:=match k with empty=>0|extend=>1|sort=>2|variable=>3|product=>4|abstraction=>5|
 application=>6|conversion=>7|reflexivity_rule=>8|symmetry=>9|transitivity_rule=>10|beta=>11|
 product_eq=>12|lambda_eq=>13|application_eq=>14|conversion_eq=>15 end.
Definition cl k:=nth(rank k)ArithmeticCheckerRules.rules tree_node.
Definition shape k:layout(cl k).
Proof.
 destruct k.
 all: lazymatch goal with |- layout ?a =>
   let t:=eval cbv beta iota zeta delta [cl rank nth ArithmeticCheckerRules.rules] in a in
   let h:=eval cbv beta iota zeta delta [ArithmeticHornProofs.head t make] in (ArithmeticHornProofs.head t) in
   lazymatch h with invoke Rule[?r;?j;codes ?js]=>exact(Layout t r j js eq_refl) end end.
Defined.
Local Abbreviation st:=subst_term.
Definition key k (v:env):=st v(rule_code(shape k)).
Definition label k (v:env):=st v(judgment(shape k)).
Definition kids k (v:env):=map(st v)(subgoals(shape k)).
Definition guard Q R k v:=ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R(Succ Q))
 (map(st v)(ArithmeticHornProofs.premises(cl k))).
Definition tests k v:=subst_formula v (ArithmeticClauseInvariant.tests(cl k)).
Definition digit k v ps:=MeasuredGraft.digit(label k v)(key k v)ps.
Local Abbreviation call k v:=(invoke Rule[key k v;label k v;codes(kids k v)]).
Local Abbreviation run k v:=(ArithmeticLocalAssignments.assign(ArithmeticClauseFormula.local_count(cl k))v).
Lemma local_sub t:forall k v,ArithmeticClauseFormula.term_bound t<=k->
 st(ArithmeticLocalAssignments.assign k v)t=st v t.
Proof. induction t as [i| |t ih|x hx y hy|x hx y hy|x hx];intros k v b;cbn[subst_term ArithmeticClauseFormula.term_bound]in *.
 - apply ArithmeticLocalAssignments.assign_before;lia.
 - reflexivity.
 - f_equal;auto.
 - f_equal;[apply hx|apply hy];lia.
 - f_equal;[apply hx|apply hy];lia.
 - f_equal;auto.
Qed.
Lemma list_sub v xs:st v(codes xs)=codes(map(st v)xs).
Proof. induction xs;[reflexivity|cbn[codes map];rewrite ArithmeticCallSyntax.pair_subst,IHxs;reflexivity]. Qed.
Lemma head_sub k v:st v(ArithmeticHornProofs.head(cl k))=call k v.
Proof. rewrite(head_agreement (shape k)),ArithmeticCallSyntax.invoke_subst;cbn[map];rewrite list_sub;reflexivity. Qed.
Lemma head k v:st(run k v)(ArithmeticHornProofs.head(cl k))=call k v.
Proof. rewrite local_sub by apply ArithmeticBoundedClauseSyntax.head_bound;apply head_sub. Qed.
Lemma guard_at k v Q R:guard Q R k(run k v)=guard Q R k v.
Proof. unfold guard;f_equal;apply map_ext_in;intros t m;apply local_sub.
 pose proof(ArithmeticBoundedClauseSyntax.premise_bounds(cl k))as all;now apply Forall_forall with(x:=t)in all. Qed.
Lemma tests_at k v:tests k(run k v)=tests k v.
Proof. destruct k;try reflexivity. Qed.
Lemma list_height xs:ArithmeticTermTowerBounds.height(codes xs)=fold_right ArithmeticCallTowerHeights.pair_height 26
 (map ArithmeticTermTowerBounds.height xs).
Proof. induction xs;[reflexivity|cbn[codes fold_right map];rewrite ArithmeticCallTowerHeights.pair_height_exact,IHxs;reflexivity]. Qed.
Lemma head_height k:ArithmeticTermTowerBounds.height(ArithmeticHornProofs.head(cl k))<=256.
Proof.
 rewrite(head_agreement (shape k)),ArithmeticCallTowerHeights.call_height;destruct k;
 cbn[shape rank rule_code judgment subgoals fold_right map];
 unfold tj,ej,cj,binary,unary in *;
 repeat first[rewrite ArithmeticCallTowerHeights.pair_height_exact|rewrite list_height|progress cbn[fold_right map]];
 vm_compute;lia.
Qed.
Theorem rule G Q R b k v (raw:derives G(model Q R(Succ Q)))(small:Workspace.small G v b)
 (fee:derives G(Le(Workspace.price b)Q))(rows:derives G(guard Q R k v))(checks:derives G(tests k v)):
 derives G(fact R(Succ Q)Rule[key k v;label k v;codes(kids k v)]).
Proof.
 eapply(ArithmeticGroundClauseConstruction.original_instance G (cl k)(65+rank k) Q R v).
 - destruct k;reflexivity.
 - exact raw.
 - intro i;intros _;eapply transitive;[exact(small i)|].
   exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)fee).
 - rewrite head;apply eq_reflexivity.
 - change(derives G(tests k(run k v)));rewrite tests_at;exact checks.
 - change(derives G(guard Q R k(run k v)));rewrite guard_at;exact rows.
 - rewrite <-head_sub;eapply transitive;[exact(Workspace.pay _ _ _ _ (head_height k)small)|exact fee].
Qed.
Theorem construct G b Q R V H k v h ps
 (raw:derives G(model Q R(Succ Q)))(dim:derives G(Depth.model V H))(small:Workspace.small G v b)
 (fee:derives G(Le(Workspace.price b)Q))(space:derives G(GraftBudget.room(Workspace.price b)Q h))
 (depth_space:derives G(Le(Workspace.price Q)V))(hfit:derives G(Le(Succ h)Q))
 (rows:derives G(guard Q R k v))(checks:derives G(tests k v))
 (len:length ps=length(kids k v))
 (cost:ArithmeticCallEnvelope.field_envelopes G(GraftBudget.budget(Workspace.price b)h)ps)
 (trees:MeasuredGraft.written G Q R ps(kids k v))
 (depths:forall i p,nth_error ps i=Some p->derives G(DepthView.below V H p(Succ h))):
 derives G(MeasuredGraft.result Q R V H(Workspace.price b)(Succ h)(label k v)(key k v)ps).
Proof.
 pose(r:=rule _ _ _ _ _ _ raw small fee rows checks).
 assert(bound:derives G(Le(call k v)(Workspace.price b))).
 { rewrite <-head_sub;exact(Workspace.pay _ _ _ _ (head_height k)small). }
 eapply(MeasuredGraft.node _ _ _ _ _ _ _ _ _ _ _ raw dim space depth_space hfit);
 [rewrite len;unfold kids;rewrite length_map;destruct k;cbn;lia| | | |exact r|exact cost|exact trees|exact depths].
 all:eapply transitive;[|exact bound];
 first[exact(ArithmeticCallBounds.call_field G Rule [key k v;label k v;codes(kids k v)] 0)|
 exact(ArithmeticCallBounds.call_field G Rule [key k v;label k v;codes(kids k v)] 1)|
 exact(ArithmeticCallBounds.call_field G Rule [key k v;label k v;codes(kids k v)] 2)].
Qed.
Print Assumptions construct.
